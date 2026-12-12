import LongTails.Proofs.RelativeMonotoneTuning
import LongTails.Proofs.RelativeMonotoneExecution

noncomputable section

open scoped Real RealInnerProductSpace
open LongTails.Setups.RelativeErrorMonotone OracleTemplate MeasureTheory

namespace LongTails.Proofs.RelativeMonotone

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N M : ℕ}

lemma Data.valid_instance (p : Params) (d : Data E N)
    (J : Slots E N M →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p.d)) (s : Key N M)
    (hL : 0 < p.L) (ha : d.α = p.α) (hR : d.R = p.R) :
    spec.admissible p (fun x => (d.c * p.L / 4) • d.field J s x)
      (d.actual J (d.c * p.L / 4) s) := by
  let U := d.place J s
  let a := d.c * p.L / 4
  have hc := d.hc
  have h : 0 < a := by unfold a; positivity
  have hd (x y) : a • d.field J s x - a • d.field J s y = a • d.linear U (x-y) := by
    rw [← smul_sub, Data.field, Data.field, ← map_sub, sub_sub_sub_cancel_right]
  refine ⟨?_, ?_, ⟨U d.u, ?_, ?_⟩, fun x => a • d.reply J s x, ?_, ?_⟩
  · intro x y
    rw [hd, real_inner_smul_left]
    exact mul_nonneg h.le (le_trans (mul_nonneg d.hμ.le (sq_nonneg _)) (d.linear_inner U _))
  · intro x y
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos h]
    apply (mul_le_mul_of_nonneg_left (d.linear_upper U _) h.le).trans
    unfold a
    exact le_of_eq (by field_simp)
  · simp [Data.field, U]
  · rw [LinearIsometry.norm_map, d.size, hR]
  · intro x
    change ‖a • _ - a • d.field J s x‖ ≤ p.α * ‖a • d.field J s x‖
    rw [← smul_sub, norm_smul, norm_smul, ← ha, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (d.reply_valid J s x) (norm_nonneg _)
  · intros
    rfl

lemma parameters (q : Params) (hv : spec.valid q) {N : ℕ}
    (hN : N = ⌊(Real.sqrt (1 - q.α^2)*q.L*q.R/(64*q.ε)) ^
      (π/(2*Real.arccos q.α))⌋₊) :
    ∃ n M : ℕ, ∃ d : Data (EuclideanSpace ℂ (Fin n)) N,
      0 < M ∧ Module.finrank ℝ (Slots (EuclideanSpace ℂ (Fin n)) N M) ≤ q.d ∧
      d.α = q.α ∧ d.R = q.R ∧ 6*q.ε ≤ d.c*q.L/4*d.μ*d.R ∧
      4*((N : ℝ)+1)^2 ≤ M*d.β^2 := by
  obtain ⟨hL, hR, ha, ha', hε, hv', hd, hγ⟩ := hv
  let c := Real.sqrt (1 - q.α^2)
  let p := 2 * Real.arccos q.α / π
  let r := 1 - 1 / (2 * (N : ℝ))
  let μ := (1-r)^p / r
  let β := q.α*c / (4096*((N : ℝ)+1)^3)
  let M := ⌈67108864 * ((N : ℝ)+1)^8 / (q.α*c)^2⌉₊
  obtain ⟨hp,hp',he,he',hn,hs⟩ := scales (p := p) (c := c) ha ha' hε rfl hv' rfl hN
  have hc : 0 < c := he' ▸ cos_pos hp hp'
  obtain ⟨hm,hm'⟩ := slot_count (N := N) (M := M) (β := β) ha hc rfl rfl
  obtain ⟨n,hsize,d,hμ,hα,hdc,hdR,hβ⟩ := make_data (β := β) (r := r) (μ := μ)
    hn hp hp' hR ha ha' he he' rfl rfl rfl
  refine ⟨n, M, d, hm, ?_, hα, hdR, ?_, by rw [hβ]; exact hm'⟩
  · rw [slots_rank]
    have hdim : (N+1)*M*(4*(N+1)+2) ≤ q.d := by
      unfold M c
      rw [hN]
      simpa only [Nat.cast_add, Nat.cast_one, hγ] using hd
    exact (Nat.mul_le_mul_left _ (show 2*n ≤ 4*(N+1)+2 by omega)).trans hdim
  · rw [hdc, hμ, hdR]
    have hu := (radius_estimates (r := r) (μ := μ) hn hp hp' rfl rfl).2.2.2
    have h1 := mul_le_mul_of_nonneg_left hu.2.2.2 hε.le
    have h2 := mul_le_mul_of_nonneg_right hs hu.1.le
    linarith only [h1,h2,hε]

end LongTails.Proofs.RelativeMonotone
