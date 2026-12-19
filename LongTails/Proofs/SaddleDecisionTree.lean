import LongTails.Proofs.SaddleScaleFamily

namespace LongTails.Proofs.SaddleDecisionTree

open LongTails.Setups.EnvelopeSaddle SaddleSimulation SaddleScaleFamily SaddleCalibration
open SaddleWindow SaddleAveraging
open RelativeHessianOracle (jet)
open scoped RealInnerProductSpace Topology
open Classical

noncomputable section

variable {p : Params} {e : Point p.toPublic}

def hit (p : Params) (e x : Point p.toPublic) (i : Fin (p.K / 4)) : Prop :=
  3 * length p i.val ≤ ⟪e,x⟫ ∧ ⟪e,x⟫ ≤ 6 * length p i.val

def bit (P : Prop) : ℝ := if P then 1 else 0

lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> norm_num

lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num

lemma unique_hit (hp : Shape p.toProfile) (e x : Point p.toPublic) :
    ∑ i, bit (hit p e x i) ≤ 1 := by
  have hx (i j : Fin (p.K / 4)) (hi : hit p e x i) (hj : hit p e x j) (hij : i < j) : False := by
    linarith [hi.2, hj.1, separated hp (show i.val < j.val from hij), length_pos hp i.val]
  by_cases h : ∃ i, hit p e x i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [bit, hi]
    intro j _ hj
    exact ite_eq_right (fun h => (lt_or_gt_of_ne hj).elim (hx j i h hi) (hx i j hi h))
  push Not at h
  simp [bit, h]

def ray (p : Params) (e : Point p.toPublic) (a : ℝ) (x : Point p.toPublic) :=
  a * p.ε * ⟪e,x⟫

lemma outside (hp : Shape p.toProfile) (he : ‖e‖ = 1) (x : Point p.toPublic)
    (i : Fin (p.K / 4)) (h : ¬ hit p e x i) :
    let f := test p e (length p i.val)
    ¬ stationary p.toPublic f x ∧ (jet f x = jet (ray p e (-2)) x ∨ jet f x = jet (ray p e 2) x) := by
  let r := length p i.val
  have hr : 0 < r := length_pos hp _
  have hc : Continuous (fun y => ⟪e, r⁻¹ • y⟫) := by fun_prop
  have hu (a : ℝ) (ha : φ₁ ⟪e, r⁻¹ • x⟫ = a) (ha' : |a| = 2)
      (hf : ∀ᶠ y in 𝓝 x, φ ⟪e, r⁻¹ • y⟫ = a * ⟪e, r⁻¹ • y⟫) :
      ¬ stationary p.toPublic (test p e r) x ∧ jet (test p e r) x = jet (ray p e a) x := by
    constructor
    · intro hs
      have h₁ := hs.1
      rw [gradient_norm hp he hr, ha, ha'] at h₁
      linarith [hp.grad]
    have hh : test p e r =ᶠ[𝓝 x] ray p e a := by
      filter_upwards [hf] with y hy
      unfold test RidgeJets.value ray
      rw [hy, inner_smul_right]
      field_simp
    obtain ⟨h₁,h₂,h₃,_⟩ := ThirdOrderAffineCalculus.local_jets_eq hh
    simp only [jet, h₁, h₂, h₃]
  unfold hit at h
  rcases not_and_or.mp h with h | h
  · have h₁ : ⟪e, r⁻¹ • x⟫ < 3 := by
      rw [inner_smul_right, inv_mul_lt_iff₀ hr, mul_comm]
      exact lt_of_not_ge h
    have hh := hu (-2) (left h₁.le).2.1 (by norm_num) (by
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₁)] with y hy
      exact (left (le_of_lt hy)).1)
    exact ⟨hh.1, Or.inl hh.2⟩
  have h₁ : 6 < ⟪e, r⁻¹ • x⟫ := by
    rw [inner_smul_right, lt_inv_mul_iff₀ hr, mul_comm]
    exact lt_of_not_ge h
  have hh := hu 2 (right h₁.le).2.1 (by norm_num) (by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h₁)] with y hy
    exact (right (le_of_lt hy)).1)
  exact ⟨hh.1, Or.inr hh.2⟩

def reward (p : Params) (e : Point p.toPublic) (A : Alg (base p)) (n : ℕ)
    (s : A.State) (i : Fin (p.K / 4)) : ℝ :=
  let f := test p e (length p i.val)
  bit (stationary p.toPublic f (A.output ((step (base p) A f)^[n] s)))

lemma leaves (hp : Shape p.toProfile) (he : ‖e‖ = 1) (A : Alg (base p)) (n : ℕ)
    (s : A.State) : ∑ i, reward p e A n s i ≤ 2 ^ (n + 1) - 1 := by
  induction n generalizing s with
  | zero =>
    norm_num
    refine le_trans (Finset.sum_le_sum ?_) (unique_hit hp e (A.output s))
    intro i _
    by_cases hh : hit p e (A.output s) i
    · unfold reward bit
      simp only [hh, ite_true]
      split <;> norm_num
    simp only [reward, bit, Function.iterate_zero_apply, (outside hp he _ i hh).1, hh, ite_false, le_refl]
  | succ n ih =>
    let x := (A.query s).2
    let next (a : ℝ) := A.update s (jet (ray p e a) x)
    have h (i : Fin (p.K / 4)) : reward p e A (n + 1) s i ≤
        bit (hit p e x i) + reward p e A n (next (-2)) i + reward p e A n (next 2) i := by
      have hl : 0 ≤ reward p e A n (next (-2)) i := bit_nonneg _
      have hr : 0 ≤ reward p e A n (next 2) i := bit_nonneg _
      by_cases hh : hit p e x i
      · have hu : reward p e A (n + 1) s i ≤ 1 := bit_le _
        have h₁ : bit (hit p e x i) = 1 := ite_eq_left hh
        linarith
      have h₀ := bit_nonneg (hit p e x i)
      rcases (outside hp he x i hh).2 with hj | hj
      · have hstep : step (base p) A (test p e (length p i.val)) s = next (-2) :=
          congrArg (A.update s) hj
        have heq : reward p e A (n + 1) s i = reward p e A n (next (-2)) i := by
          simp only [reward, Function.iterate_succ_apply, hstep]
        linarith
      · have hstep : step (base p) A (test p e (length p i.val)) s = next 2 :=
          congrArg (A.update s) hj
        have heq : reward p e A (n + 1) s i = reward p e A n (next 2) i := by
          simp only [reward, Function.iterate_succ_apply, hstep]
        linarith
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, pow_succ _ (n+1)]
    linarith [unique_hit hp e x, ih (next (-2)), ih (next 2)]


lemma size_required {K b : ℕ} (h₀ : 16 ≤ Nat.size K) (h : b * 16 ≤ Nat.size K) :
    128 ≤ K ∧ 3 * 2 ^ (b + 1) ≤ K / 4 := by
  have hl : 2 ^ (b + 7) ≤ K := Nat.lt_size.mp (by omega)
  have h₁ : 2 ^ 7 ≤ K := (Nat.pow_le_pow_right (by decide) (by omega : 7 ≤ b + 7)).trans hl
  rw [pow_add] at hl
  rw [pow_succ]
  omega

lemma scale_bound (hp : Shape p.toProfile) (hB : 2 ^ 34 ≤ p.B) (hd₀ : 0 < p.d)
    (A : Alg (base p)) (b : ℕ) (h₀ : 16 ≤ Nat.size p.K) (h : b * 16 ≤ Nat.size p.K) :
    hard p A b := by
  obtain ⟨hK,hb'⟩ := size_required h₀ h
  let e : Point p.toPublic := EuclideanSpace.single ⟨0, hd₀⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hc : 0 < Fintype.card (Fin (p.K / 4)) := by rw [Fintype.card_fin]; omega
  refine average_steps _ hc (show Regular (base p) from ⟨hp, zero_lt_one⟩) A b
    (fun i => test p e (length p i.val)) (admissible hp hB hK he) ?_
  intro seed
  rw [Fintype.card_fin]
  have hu := leaves hp he A b (A.initial seed)
  have hh : (3 : ℝ) * 2 ^ (b + 1) ≤ ((p.K / 4 : ℕ) : ℝ) := by exact_mod_cast hb'
  change 3 * ∑ i, reward p e A b (A.initial seed) i ≤ _
  linarith

set_option exponentiation.threshold 512 in
lemma combined (hp : Shape p.toProfile) (hB : 2 ^ 34 ≤ p.B) (hd : 0 < p.d)
    (hdim : 4 * p.B ^ 4 ≤ p.d ∨ p.B ≤ Nat.size p.K) (A : Alg (base p)) (b : ℕ)
    (hb : b < 1 + ⌊max ((p.B : ℝ) / 2 ^ 330) ((Nat.size p.K : ℝ) / 16)⌋₊) :
    hard p A b := by
  have hB₁ : 1 ≤ p.B := by omega
  by_cases h : b ≤ p.B / 2 ^ 330
  · rcases hdim with hdim | hdim
    · exact chain_bound hp hB₁ hdim A b h
    apply scale_bound hp hB hd A b (by omega)
    have := (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 330)).mp h
    omega
  rw [Nat.add_comm] at hb
  have hh := (Nat.cast_le.mpr (Nat.le_of_lt_succ hb)).trans (Nat.floor_le (by positivity))
  rcases le_max_iff.mp hh with h' | h'
  · rw [le_div_iff₀ (by positivity)] at h'
    exact (h ((Nat.le_div_iff_mul_le (by positivity)).mpr (by exact_mod_cast h'))).elim
  rw [le_div_iff₀ (by norm_num)] at h'
  have hs : b * 16 ≤ Nat.size p.K := by exact_mod_cast h'
  exact scale_bound hp hB hd A b (by omega) hs

end

end LongTails.Proofs.SaddleDecisionTree
