import LongTails.Proofs.RelativeMask
import LongTails.Proofs.EscapeChainHiding

open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeParallelHiding

open RelativeSpectralModel RelativeBlocks RelativeMask EscapeChainHiding

noncomputable section

variable {d m T P b : ℕ} {μ L R β δ ρ : ℝ} {S Z : Type}
  (M : Model d T μ L β R) (u : Z → D m)

abbrev Keys (d : ℕ) (Z : Type) := Fin (2 * d) → Z

abbrev Batch (d m P : ℕ) := Fin P → Space (2 * d) m

variable (q : S → Batch d m P) (step : S → Batch d m P → S)
  (out : S → Space (2 * d) m) (x₀ : S)

def sim (δ : ℝ) (s : Keys d Z) : ℕ → S
  | 0 => x₀
  | t + 1 =>
    let x := sim δ s t
    step x (fun j => reply M (u ∘ s) δ t (q x j))

def view (δ : ℝ) (b : ℕ) (s : Keys d Z) (t : ℕ) (j : Fin P) : Space (2 * d) m :=
  if t < b then q (sim M u q step x₀ δ s t) j else out (sim M u q step x₀ δ s t)

lemma sim_agree (δ : ℝ) (s s' : Keys d Z) (t : ℕ) (ht : t ≤ 2 * d)
    (hs : ∀ i, M.Seen t i → s i = s' i) :
    sim M u q step x₀ δ s t = sim M u q step x₀ δ s' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (by omega) fun i hi => hs i ⟨Nat.lt_succ_of_lt hi.1, hi.2⟩
    simp only [sim, he]
    congr 1
    funext j
    exact reply_prefix M (u ∘ s) δ t ht _ _ (fun i hi => congrArg u (hs i hi))

lemma view_update (δ : ℝ) (s : Keys d Z) (t : ℕ) (ht : t ≤ 2 * d) (j : Fin P)
    (i : Fin (2 * d)) (hi : ¬M.Seen t i) (a : Z) :
    view M u q step out x₀ δ b (Function.update s i a) t j =
      view M u q step out x₀ δ b s t j := by
  have he := sim_agree M u q step x₀ δ (Function.update s i a) s t ht fun k hk =>
    Function.update_of_ne (show k ≠ i by rintro rfl; contradiction) _ _
  simp only [view, he]

def Good (δ : ℝ) (b : ℕ) (s : Keys d Z) : Prop :=
  ∀ t : Fin (b + 1), ∀ j : Fin P, ∀ i, ¬M.Seen t.val i →
    let x := view M u q step out x₀ δ b s t.val j i
    |⟪u (s i), x⟫| ≤ δ / 2 * ‖x‖

def answer (δ : ℝ) (s : Keys d Z) (x : Batch d m P) : Batch d m P :=
  fun j => G M (u ∘ s) δ (x j)

lemma good_gap (hu : ∀ a, ‖u a‖ = 1) (hμ : 0 ≤ μ) (hL : μ ≤ L)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hP : 0 < P) (hb : b ≤ T)
    (s : Keys d Z) (hs : Good M u q step out x₀ δ b s) :
    μ * R / 4 ≤ ‖F M (u ∘ s) (out ((fun x => step x (answer M u δ s (q x)))^[b] x₀))‖ := by
  have hsim : ∀ t ≤ b, (fun x => step x (answer M u δ s (q x)))^[t] x₀ =
      sim M u q step x₀ δ s t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega), sim]
      congr 1
      funext j
      symm
      apply coupled M (u ∘ s) (fun i => hu _) hδ hδ1
      intro i hi
      simpa only [view, ite_eq_left (show t < b from ht), Function.comp_apply] using
        hs ⟨t, by omega⟩ j i hi
  rw [hsim b le_rfl]
  apply terminal M (u ∘ s) (fun i => hu _) hμ hL hδ hδ1 b hb
  intro i hi
  simpa only [view, ite_eq_right (lt_irrefl b), Function.comp_apply] using
    hs ⟨b, by omega⟩ ⟨0, hP⟩ i hi

abbrev Test (d b P : ℕ) := Fin (b + 1) × Fin P × Fin (2 * d)

open Classical in
def hit (δ : ℝ) (b : ℕ) (s : Keys d Z) (k : Test d b P) : ℝ :=
  let i := k.2.2
  let x := view M u q step out x₀ δ b s k.1.val k.2.1 i
  if ¬M.Seen k.1.val i ∧ δ / 2 * ‖x‖ < |⟪u (s i), x⟫| then 1 else 0

variable [Fintype Z] [Nonempty Z]

lemma one_hit (hb : b ≤ 2 * d)
    (htail : ∀ x : D m, (∑ a, if δ / 2 * ‖x‖ < |⟪u a, x⟫| then (1 : ℝ) else 0) ≤
      Fintype.card Z * ρ) (k : Test d b P) :
    ∑ s, hit M u q step out x₀ δ b s k ≤ Fintype.card (Keys d Z) * ρ := by
  classical
  obtain ⟨t, j, i⟩ := k
  let f := fun s => hit M u q step out x₀ δ b s (t, j, i)
  have he : ∀ s, ∑ a, f (Function.update s i a) ≤ Fintype.card Z * ρ := by
    intro s
    by_cases h : M.Seen t.val i
    · have h0 := htail 0
      simp only [f, hit, h, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
      simpa using h0
    · have ht : t.val ≤ 2 * d := by omega
      simpa only [f, hit, h, not_false_eq_true, true_and, Function.update_self,
        view_update M u q step out x₀ δ s t.val ht j i h] using
          htail (view M u q step out x₀ δ b s t.val j i)
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < Fintype.card Z by positivity)).mp
  change (Fintype.card Z : ℝ) * ∑ s, f s ≤ _
  rw [← sum_update i f]
  refine (Finset.sum_le_sum (s := Finset.univ) fun s _ => he s).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma average_gap (hu : ∀ a, ‖u a‖ = 1) (hμ : 0 ≤ μ) (hL : μ ≤ L)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hP : 0 < P) (hb : b ≤ T) (hd : b ≤ 2 * d)
    (htail : ∀ x : D m, (∑ a, if δ / 2 * ‖x‖ < |⟪u a, x⟫| then (1 : ℝ) else 0) ≤
      Fintype.card Z * ρ) (hsize : Fintype.card (Test d b P) * ρ ≤ 1 / 4)
    {ε : ℝ} (he : 0 < ε) (hscale : μ * R / 4 = 2 * ε) :
    (Fintype.card (Keys d Z) : ℝ) * (3 * ε / 2) ≤
      ∑ s : Keys d Z, ‖F M (u ∘ s) (out ((fun x => step x (answer M u δ s (q x)))^[b] x₀))‖ := by
  classical
  let f := hit M u q step out x₀ δ b
  let g := fun s : Keys d Z =>
    ‖F M (u ∘ s) (out ((fun x => step x (answer M u δ s (q x)))^[b] x₀))‖
  have hf : ∀ s k, 0 ≤ f s k := by
    intro s k
    unfold f hit
    dsimp only
    split <;> norm_num
  have hp : ∀ s, 2 * ε * (1 - ∑ k, f s k) ≤ g s := by
    intro s
    by_cases h : Good M u q step out x₀ δ b s
    · have h1 := good_gap M u q step out x₀ hu hμ hL hδ hδ1 hP hb s h
      rw [hscale] at h1
      refine le_trans ?_ h1
      exact mul_le_of_le_one_right (by positivity)
        (sub_le_self _ (Finset.sum_nonneg fun k _ => hf s k))
    · unfold Good at h
      push Not at h
      obtain ⟨t, j, i, hi, hbad⟩ := h
      have hh : f s (t, j, i) = 1 := ite_eq_left ⟨hi, lt_of_not_ge hbad⟩
      have hc : 1 ≤ ∑ k, f s k := hh ▸
        Finset.single_le_sum (f := f s) (fun k _ => hf s k) (Finset.mem_univ (t, j, i))
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc))
        (norm_nonneg _)
  have hh : ∑ s, ∑ k, f s k ≤ (Fintype.card (Keys d Z) : ℝ) * (1 / 4) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      one_hit M u q step out x₀ hd htail k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hsize (by positivity)
  refine le_trans ?_ (Finset.sum_le_sum fun s _ => hp s)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left hh he.le]

abbrev Signs (m : ℕ) := Fin m → Bool

def direction (a : Signs m) : D m := blockVec (show 1 * m ≤ m by simp) 0 a

lemma direction_unit (hm : 0 < m) (a : Signs m) : ‖direction a‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, one_pow]
  exact blockVec_inner_self (show 1 * m ≤ m by simp) hm 0 a

lemma direction_tail (hm : 0 < m) (hδ : 0 < δ) (x : D m) :
    (∑ a, if δ / 2 * ‖x‖ < |⟪direction a, x⟫| then (1 : ℝ) else 0) ≤
      Fintype.card (Signs m) * (2 * Real.exp (-(δ ^ 2 * m / 8))) := by
  by_cases hx : x = 0
  · subst x
    simp only [norm_zero, mul_zero, inner_zero_right, abs_zero, lt_self_iff_false,
      ↓reduceIte, Finset.sum_const_zero]
    positivity
  have hn := norm_pos_iff.mpr hx
  have ht := tail_count_abs (show 1 * m ≤ m by simp) hm 0 x
    (show 0 < δ / 2 * ‖x‖ by positivity) hn le_rfl
  rw [show (δ / 2 * ‖x‖) ^ 2 * m / (2 * ‖x‖ ^ 2) = δ ^ 2 * m / 8 by field_simp; ring] at ht
  have hc : (Fintype.card (Signs m) : ℝ) = 2 ^ m := by simp [Signs]
  rw [hc, mul_left_comm]
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) ht
  change (if δ / 2 * ‖x‖ < |⟪direction a, x⟫| then (1 : ℝ) else 0) ≤
    if δ / 2 * ‖x‖ ≤ |⟪direction a, x⟫| then 1 else 0
  split_ifs <;> linarith

end

end LongTails.Proofs.RelativeParallelHiding
