import LongTails.Proofs.RandomLogisticGrid

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.RandomLogisticGrid
open LongTails.Proofs.MeanLogistic
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RandomLogistic

noncomputable section

variable {p : Params} {T : ℕ}

def active (x : Rows p) (v : Point p) := Finset.univ.filter fun i => ⟪v, x i⟫ < 0

def hard (x : Rows p) (v : Point p) := v + ∑ i ∈ active x v, x i

lemma drop (I : Instance p) (u : Point p) (hs : ∀ i, p.γ/2 ≤ ⟪u, I.val i⟫)
    (gp : 0 < p.γ) (rp : 0 < p.R) (v : Point p) (ha : (active I.val v).Nonempty) :
    let z := (4*(p.n:ℝ)*p.R^2/p.γ) • u
    ‖hard I.val v - z‖^2 + (p.n:ℝ)*p.R^2 ≤ ‖v-z‖^2 := by
  intro z
  let S := active I.val v
  let D := ∑ i ∈ S, I.val i
  have cn : (S.card : ℝ) ≤ p.n := by exact_mod_cast (show S.card ≤ (p.n:ℕ) by
    simpa using Finset.card_le_univ S)
  have cp : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ha
  have dn : ‖D‖ ≤ S.card * p.R := by
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (s := S) (fun i _ => row_bound I i)
  have ds : ‖D‖^2 ≤ S.card * ((p.n:ℝ)*p.R^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) dn 2).trans
    rw [mul_pow, sq (S.card : ℝ), mul_assoc]
    gcongr
  have ip : ⟪v-z,D⟫ ≤ S.card * (-(2*(p.n:ℝ)*p.R^2)) := by
    unfold D
    rw [inner_sum]
    apply le_trans (b := ∑ _i ∈ S, -(2*(p.n:ℝ)*p.R^2)) _ (by simp)
    apply Finset.sum_le_sum
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    rw [inner_sub_left, show z = (4*(p.n:ℝ)*p.R^2/p.γ) • u from rfl, real_inner_smul_left]
    have hq := mul_le_mul_of_nonneg_left (hs i)
      (by positivity : 0 ≤ 4*(p.n:ℝ)*p.R^2/p.γ)
    have eq : 4*(p.n:ℝ)*p.R^2/p.γ * (p.γ/2) = 2*(p.n:ℝ)*p.R^2 := by field_simp; ring
    linarith only [h, hq, eq]
  change ‖v + D - z‖^2 + _ ≤ _
  rw [add_sub_right_comm, norm_add_sq_real]
  linarith only [ds, ip, le_mul_of_one_le_left (by positivity : 0 ≤ (p.n:ℝ)*p.R^2)
    (show 1 ≤ 3*(S.card:ℝ) by linarith)]

lemma hard_hit (I : Instance p) (gp : 0 < p.γ) (gr : p.γ ≤ p.R)
    (w : Point p) (hw : ‖w‖ ≤ p.R) (time : 32*(p.R/p.γ)^2*(p.n:ℝ) ≤ T) :
    ∃ k ≤ T, active I.val ((hard I.val)^[k] w) = ∅ := by
  obtain ⟨u, hu, hs⟩ := sep I gp
  let z := (4*(p.n:ℝ)*p.R^2/p.γ) • u
  have rp := gp.trans_le gr
  have np : (1:ℝ) ≤ p.n := by exact_mod_cast p.n.pos
  have nz : (0:ℝ) < p.n := by linarith
  by_contra! bad
  have bound (k : ℕ) (hk : k ≤ T) :
      ‖(hard I.val)^[k] w - z‖^2 + k*((p.n:ℝ)*p.R^2) ≤ ‖w-z‖^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := drop I u hs gp rp _ (bad k (by omega))
      change ‖hard I.val _ - z‖^2 + _ ≤ _ at h
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      linarith only [h, ih (by omega)]
  have high : ‖w-z‖ ≤ 5*(p.n:ℝ)*p.R^2/p.γ := by
    apply (norm_sub_le _ _).trans
    unfold z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu, mul_one]
    have h : p.R ≤ (p.n:ℝ)*p.R^2/p.γ := by
      rw [le_div_iff₀ gp]
      exact (mul_le_mul_of_nonneg_left gr rp.le).trans
        (by rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) np)
    exact (add_le_add (hw.trans h) le_rfl).trans_eq (by ring)
  have e : (5*(p.n:ℝ)*p.R^2/p.γ)^2 =
      25*(p.R/p.γ)^2*(p.n:ℝ)*((p.n:ℝ)*p.R^2) := by ring
  have ht := mul_le_mul_of_nonneg_right time (by positivity : 0 ≤ (p.n:ℝ)*p.R^2)
  linarith only [bound T le_rfl, pow_le_pow_left₀ (norm_nonneg _) high 2, e, ht,
    sq_nonneg ‖(hard I.val)^[T] w - z‖, show 0 < (p.R/p.γ)^2*(p.n:ℝ)*((p.n:ℝ)*p.R^2) by positivity]

lemma encoded (x : Rows p) (w : Point p) (k : ℕ) (hk : k ≤ T) :
    ∃ c : Counts p T, (∀ i, (c i).val ≤ k) ∧ (hard x)^[k] w = w + shift x c := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    simp [shift]
  | succ k ih =>
    obtain ⟨c, hc, he⟩ := ih (by omega)
    let S := active x ((hard x)^[k] w)
    let a (i : Fin p.n) := (c i).val + if i ∈ S then 1 else 0
    have ha (i) : a i ≤ k+1 := Nat.add_le_add (hc i) (by split <;> decide)
    refine ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((ha i).trans hk)⟩, ha, ?_⟩
    rw [Function.iterate_succ_apply']
    change (hard x)^[k] w + ∑ i ∈ S, x i = _
    rw [he, add_assoc]
    simp [shift, a, add_smul, Finset.sum_add_distrib, S, active, Finset.sum_filter]

end

end LongTails.Proofs.RandomLogistic
