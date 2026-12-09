import LongTails.Proofs.BatchedOrderPlan
import LongTails.Proofs.BatchedOrderTournament
import Mathlib.Data.List.GetD

open OracleTemplate Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.BatchedOrderFrame

open LongTails.Algorithms.BatchedOrderFrame LongTails.Algorithms.BatchedOrderTournament
open QueryPlan BatchedOrderPlan

lemma ofFn_getD {U : Type*} {s : ℕ} (f : Fin s → U) (i : Fin s) (x : U) :
    (List.ofFn f).getD i.val x = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

lemma matrix_valid {Q : Type} (valid : Q → Bool → Prop) (s : ℕ) (probe : Fin s → Fin s → Q)
    (wins : Fin s → Fin s → Bool) (h : Follows valid (matrixPlan s probe) wins) :
    (∀ i, wins i i = false) ∧ ∀ i j, i ≠ j → valid (probe i j) (wins i j) := by
  obtain ⟨rows, hrows, rfl⟩ := (follows_map _ _).mp h
  obtain ⟨f, rfl, hf⟩ := follows_traverse _ _ _ hrows
  refine ⟨by simp, ?_⟩
  intro i j hij
  obtain ⟨bits, he, hb⟩ := follows_traverse _ _ _ (hf i)
  simp only [hij, ↓reduceIte, ofFn_getD, he]
  exact single_ask _ _ _ (hb j)

lemma fit_accuracy {d s : ℕ} [NeZero s] (V : Fin s → ComparisonOrth.Pt d) (a : Fin s → ℝ)
    {κ e : ℝ} {t : ComparisonOrth.Pt d} (ht : ‖t‖ ≤ 2 * κ)
    (he : ∀ i, |⟪t,V i⟫ - a i| ≤ e) : ∀ i, |⟪fit V a κ, V i⟫ - a i| ≤ e := by
  classical
  have hcont : Continuous (scores V a) := Continuous.finset_sup'_apply Finset.univ_nonempty
    (fun i _ => by fun_prop)
  have hmem : t ∈ Metric.closedBall 0 (2 * κ) := by simpa using ht
  have hmin := (isCompact_closedBall (0 : ComparisonOrth.Pt d) (2*κ)).exists_isMinOn ⟨t,hmem⟩ hcont.continuousOn
  have hr : IsMinOn (scores V a) (Metric.closedBall 0 (2*κ)) (fit V a κ) := by
    simp only [fit, dite_eq_left hmin]
    exact hmin.choose_spec.2
  have hle := isMinOn_iff.mp hr t hmem
  intro i
  exact (le_sup' _ (mem_univ i)).trans (hle.trans (sup'_le _ _ (fun j _ => he j)))

lemma ratio_valid {Q : Type} (valid : Q → Bool → Prop) (probe : ℝ → Q)
    (k : ℕ) {α β e r : ℝ} (hβ : 0 < β) (he : 0 ≤ e) (hr : |α / β| ≤ 2)
    (hint : ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ b, valid (probe t) b →
      if b then -e ≤ α - t * β else α - t * β ≤ e)
    (h : Follows valid (ratioPlan probe k) r) :
    |r - α / β| ≤ e / β + 2 / (2:ℝ)^k := by
  let step : (ℝ × ℝ) → QueryPlan Q Bool (ℝ × ℝ) 1 := fun I =>
    let u := (I.1 + I.2) / 2
    .ask (probe u) (fun b : Bool => .done (if b then (u,I.2) else (I.1,u)))
  have hrec (n : ℕ) (I J : ℝ × ℝ) (hI : -2 ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ 2)
      (hbr : I.1 - e / β ≤ α / β ∧ α / β ≤ I.2 + e / β)
      (hJ : Follows valid (ComparisonOrth.iteratePlan 1 n step I) J) :
      J.1 - e / β ≤ α / β ∧ α / β ≤ J.2 + e / β ∧
        J.2 - J.1 = (I.2 - I.1) / (2:ℝ)^n := by
    induction n generalizing I J with
    | zero =>
      cases hJ
      simpa using hbr
    | succ n ih =>
      obtain ⟨K, hK, hrest⟩ := (follows_bind _ _).mp hJ
      let m := (I.1 + I.2) / 2
      have hm : I.1 ≤ m ∧ m ≤ I.2 := by dsimp [m]; constructor <;> linarith [hI.2.1]
      have hdom : m ∈ Set.Icc (-2 : ℝ) 2 := ⟨hI.1.trans hm.1, hm.2.trans hI.2.2⟩
      cases hK with
      | @ask _ _ _ b _ hb hd =>
        cases hd
        have hc := hint m hdom b hb
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc
          change Follows valid (ComparisonOrth.iteratePlan 1 n step (I.1,m)) J at hrest
          have hbr' : α / β ≤ m + e / β := by
            apply (div_le_iff₀ hβ).mpr
            rw [add_mul, div_mul_cancel₀ _ hβ.ne']
            linarith
          obtain ⟨hl, hu, hw⟩ := ih (I.1,m) J ⟨hI.1, hm.1, hdom.2⟩ ⟨hbr.1,hbr'⟩ hrest
          refine ⟨hl,hu,hw.trans ?_⟩
          dsimp [m]; rw [pow_succ]; ring
        · simp only [↓reduceIte] at hc
          change Follows valid (ComparisonOrth.iteratePlan 1 n step (m,I.2)) J at hrest
          have hbr' : m - e / β ≤ α / β := by
            apply (le_div_iff₀ hβ).mpr
            rw [sub_mul, div_mul_cancel₀ _ hβ.ne']
            linarith
          obtain ⟨hl,hu,hw⟩ := ih (m,I.2) J ⟨hdom.1,hm.2,hI.2.2⟩ ⟨hbr',hbr.2⟩ hrest
          refine ⟨hl,hu,hw.trans ?_⟩
          dsimp [m]; rw [pow_succ]; ring
  obtain ⟨J, hJ, rfl⟩ := (follows_map _ _).mp h
  have hnon : 0 ≤ e / β := div_nonneg he hβ.le
  have hbr := abs_le.mp hr
  obtain ⟨hl, hu, hw⟩ := hrec k (-2,2) J (by norm_num)
    ⟨by dsimp; linarith [hbr.1], by dsimp; linarith [hbr.2]⟩ hJ
  change J.2 - J.1 = (2 - -2) / (2 : ℝ)^k at hw
  have hw' : 2 / (2 : ℝ)^k = (J.2 - J.1) / 2 := by rw [hw]; ring
  rw [hw']
  rw [abs_le]
  constructor <;> linarith

lemma direction_accuracy {Q : Type} {d s : ℕ} [NeZero s] (valid : Q → Bool → Prop)
    (V : Fin s → ComparisonOrth.Pt d) (probe : ComparisonOrth.Pt d → Q)
    (g : ComparisonOrth.Pt d) (k : ℕ) {κ e : ℝ} (hκ : 0 < κ) (he : 0 ≤ e)
    (hV : ∀ i, ‖V i‖ ≤ 1) (hsym : ∀ i, ∃ j, V j = -V i)
    (hnorm : ∀ x, ∃ i, ‖x‖ ≤ κ * ⟪x,V i⟫)
    (hlarge : 4*κ*e < ‖g‖)
    (hint : ∀ v, ‖v‖ ≤ 3 → ∀ b, valid (probe v) b → if b then -e ≤ ⟪g,v⟫ else ⟪g,v⟫ ≤ e)
    (r : ComparisonOrth.Pt d) (h : Follows valid (directionPlan V probe κ k) r) :
    ∃ β : ℝ, 0 < β ∧ ‖g - β • r‖ ≤ 2 * κ * (e + 2 * ‖g‖ / (2 : ℝ)^k) := by
  classical
  obtain ⟨wins, hw, hr⟩ := (follows_bind _ _).mp h
  let j := winner wins
  let α := fun i => ⟪g,V i⟫
  let β := α j
  have hmat := matrix_valid valid s _ wins hw
  have hcmp (i l : Fin s) (hil : i ≠ l) :
      if wins i l then -e ≤ α i - α l else α i - α l ≤ e := by
    have hd : ‖V i - V l‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith [hV i,hV l])
    simpa [α,inner_sub_right] using hint _ hd _ (hmat.2 i l hil)
  have hmax (i : Fin s) : α i ≤ β + 2*e := by
    have hw' := BatchedOrderTournament.winner_bound wins (fun t => -α t) he hmat.1 (fun u v huv => by
      have huv' : u ≠ v := fun h' => by subst v; linarith
      have h1 := hcmp u v huv'
      have h2 := hcmp v u (Ne.symm huv')
      cases huvbit : wins u v <;> cases hvubit : wins v u <;>
        simp_all only [Bool.false_eq_true, ↓reduceIte, and_self, false_and, true_and, and_true] <;> linarith) i
    change -β ≤ -α i + 2*e at hw'
    linarith
  obtain ⟨i, hi⟩ := hnorm g
  change ‖g‖ ≤ κ * α i at hi
  have hnormg : ‖g‖ ≤ 2*κ*β := by nlinarith [mul_le_mul_of_nonneg_left (hmax i) hκ.le]
  have hβ : 0 < β := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hκ.le hn, mul_nonneg hκ.le he]
  have heβ : 2*e ≤ β := by nlinarith [mul_le_mul_of_nonneg_left (hmax i) hκ.le]
  have habs (l : Fin s) : |α l / β| ≤ 2 := by
    obtain ⟨l',hl'⟩ := hsym l
    have heq : α l' = -α l := by simp [α, hl', inner_neg_right]
    rw [abs_div, abs_of_pos hβ, div_le_iff₀ hβ, abs_le]
    constructor <;> linarith [hmax l,hmax l']
  have hβg : β ≤ ‖g‖ := (real_inner_le_norm _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left (hV j) (norm_nonneg g)])
  obtain ⟨ratios, hrats, rfl⟩ := (follows_map _ _).mp hr
  obtain ⟨a,rfl,ha⟩ := follows_traverse _ _ _ hrats
  simp only [ofFn_getD]
  let E := e/β + 2/(2:ℝ)^k
  have hrat (l : Fin s) : |a l - α l / β| ≤ E := by
    apply ratio_valid valid (fun t => probe (V l - t • V j)) k hβ he (habs l) _ (ha l)
    intro t ht b hb
    have hlen : ‖V l - t • V j‖ ≤ 3 := by
      apply (norm_sub_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs]
      have hat : |t| ≤ 2 := abs_le.mpr ht
      linarith [hV l, mul_le_mul_of_nonneg_left (hV j) (abs_nonneg t)]
    simpa [α, β,inner_sub_right,real_inner_smul_right] using hint _ hlen b hb
  have ht : ‖β⁻¹ • g‖ ≤ 2*κ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hβ), ← div_eq_inv_mul, div_le_iff₀ hβ]
    exact hnormg
  have hfit := fit_accuracy V a ht (fun l => by
    rw [real_inner_smul_left, ← div_eq_inv_mul, abs_sub_comm]
    exact hrat l)
  obtain ⟨l,hl⟩ := hnorm (g - β • fit V a κ)
  rw [inner_sub_left, real_inner_smul_left] at hl
  have hrat' := (abs_le.mp (hrat l)).1
  have hfit' := (abs_le.mp (hfit l)).1
  have hp : α l / β - ⟪fit V a κ,V l⟫ ≤ 2*E := by linarith
  have hmult := mul_le_mul_of_nonneg_right hp hβ.le
  rw [sub_mul, div_mul_cancel₀ _ hβ.ne'] at hmult
  have hE : E * β ≤ e + 2*‖g‖/(2:ℝ)^k := by
    dsimp [E]
    rw [add_mul, div_mul_cancel₀ _ hβ.ne']
    have := mul_le_mul_of_nonneg_left hβg (show 0 ≤ 2/(2:ℝ)^k by positivity)
    exact add_le_add_right (this.trans_eq (by ring)) e
  refine ⟨β,hβ,?_⟩
  calc
    _ ≤ κ * (α l - β * ⟪fit V a κ,V l⟫) := hl
    _ ≤ κ * (2 * (e + 2 * ‖g‖ / (2 : ℝ)^k)) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
    _ = _ := by ring

end LongTails.Proofs.BatchedOrderFrame
