import LongTails.Proofs.SeparableLogisticIntervals.Displacement
import LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticIntervals
variable {E ι:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype ι]

lemma energyCover [DecidableEq ι] (x : ι → E) (c : ι → ℝ) (w : E) (A : Finset ι)
    {τ M H : ℝ} (hc : ∀ i, 0 ≤ c i)
    (hw : ∀ i, 0 ≤ ⟪w, x i⟫)
    (htouch : ∀ i ∈ A, ⟪w + ∑ j, c j • x j, x i⟫ ≤ τ + M)
    (hother : ∀ i ∉ A, ⟪w + ∑ j, c j • x j, x i⟫ ≤ H)
    (ht : 0 ≤ τ + M) :
    ‖∑ i, c i • x i‖^2 ≤ (τ + M) * (∑ i, c i) + H * ∑ i ∈ Aᶜ, c i := by
  classical
  let d := ∑ i, c i • x i
  have hw' : 0 ≤ ⟪w, d⟫ := by
    simp only [d, inner_sum, real_inner_smul_right]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hw i)
  have hA := Finset.sum_le_sum (s := A) fun i hi =>
    mul_le_mul_of_nonneg_left (htouch i hi) (hc i)
  have hC := Finset.sum_le_sum (s := Aᶜ) fun i hi =>
    mul_le_mul_of_nonneg_left (hother i (Finset.mem_compl.mp hi)) (hc i)
  have hS : ∑ i ∈ A, c i ≤ ∑ i, c i :=
    Finset.sum_le_univ_sum_of_nonneg fun i => hc i
  calc
    _ ≤ ⟪w + d, d⟫ := by rw [inner_add_left, real_inner_self_eq_norm_sq]; linarith
    _ = ∑ i, c i * ⟪w + d, x i⟫ := by
      conv_lhs => arg 2; unfold d
      rw [inner_sum]; simp only [real_inner_smul_right, d]
    _ ≤ (∑ i ∈ A, c i) * (τ + M) + (∑ i ∈ Aᶜ, c i) * H := by
      rw [← Finset.sum_add_sum_compl A, Finset.sum_mul, Finset.sum_mul]
      exact add_le_add hA hC
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hS ht]

variable [DecidableEq ι]

lemma relativeCover (x : ι → E) {B θ : ℝ} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hB : 0 < B) (hθ : 0 < θ)
    (A : Finset ι) {s t v T : ℕ} (hst : s ≤ t) (htv : t ≤ v) (hvT : v ≤ T)
    (hfeas : ∀ i, 0 ≤ ⟪point x B s, x i⟫)
    (ha : ∀ k, s ≤ k → k < v → touch x B θ k ⊆ A)
    (hfull : ∀ i ∈ A, ∃ k, t ≤ k ∧ k < v ∧ i ∈ touch x B θ k) :
    let S := total x B v - total x B s
    let M := total x B v - total x B t
    ‖point x B v-point x B s‖^2 ≤ (1 / (B * θ) + M) * S +
      total x B T * ((Fintype.card ι : ℝ) * T * θ) := by
  let c := fun i => coeff x B v i - coeff x B s i
  have hvt := total_mono x B hvT
  have htc := total_mono x B htv
  have hmT : 0 ≤ total x B T := Finset.sum_nonneg fun i _ => coeff_nonneg x B T i
  have he : point x B s + ∑ i, c i • x i = point x B v := point_interval x B s v
  have hs : (∑ i, c i) = total x B v - total x B s := Finset.sum_sub_distrib _ _
  have hc (i : ι) : 0 ≤ c i := sub_nonneg.mpr (coeff_mono x B i (hst.trans htv))
  have hg (i : ι) (hi : i ∉ A) : c i ≤ (T : ℝ) * θ := by
    calc
      _ ≤ ((v - s : ℕ) : ℝ) * θ := by
        apply coeff_interval_le x B θ s v (hst.trans htv) i
        intro k hsk hkv
        by_contra! h
        exact hi (ha k hsk hkv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩))
      _ ≤ _ := by gcongr; omega
  have hsum : ∑ i ∈ Aᶜ, c i ≤ (Fintype.card ι : ℝ) * T * θ := by
    calc
      _ ≤ ∑ _i ∈ Aᶜ, (T : ℝ) * θ :=
        Finset.sum_le_sum fun i hi => hg i (Finset.mem_compl.mp hi)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        gcongr
        exact Finset.card_le_univ _
  have h := energyCover x c (point x B s) A (τ := 1 / (B * θ))
    (M := total x B v - total x B t) (H := total x B T) hc hfeas
  have hh := h (by
      intro i hi
      obtain ⟨k, htk, hkv, hk⟩ := hfull i hi
      have hθk := (Finset.mem_filter.mp hk).2
      have hh := margin_touched x hB hθ k i hθk
      have hm := (abs_le.mp (margin_move x B hx hkv.le i)).2
      rw [he]
      linarith [total_mono x B htk]) (by
      intro i _
      rw [he]
      have hh := real_inner_le_norm (point x B v) (x i)
      have hn := mul_le_mul_of_nonneg_left (hx i) (norm_nonneg (point x B v))
      linarith [norm_point_le x B hx v]) (add_nonneg (by positivity) (sub_nonneg.mpr htc))
  dsimp only
  rw [hs] at hh
  rw [arc]
  linarith [mul_le_mul_of_nonneg_left hsum hmT]



lemma cannotCover {g m M d A w τ z:ℝ} (gp:0<g)(mp:0<m)(mm:m≤M)(dp:0<d)
    (lower:g*M≤d)(Apos:0<A)(cap:M^2≤A*d^2)(bin:32*A*w≤M)
    (thermal:τ≤g^2*m/4)(dust:z≤g^2*m^2/4)
    (cover:d^2≤(τ+w)*M+z):False:=by
  have Mpos:=mp.trans_le mm
  have ww:w*M≤d^2/32:=by
    apply le_of_mul_le_mul_right (show (w*M)*A≤(d^2/32)*A from ?_) Apos
    nlinarith only [mul_le_mul_of_nonneg_right bin Mpos.le,cap]
  have d2:=pow_le_pow_left₀ (mul_nonneg gp.le Mpos.le) lower 2
  have t2:τ*M≤d^2/4:=by
    have mx:=mul_le_mul_of_nonneg_left mm (sq_nonneg g)
    nlinarith only [d2,mul_le_mul_of_nonneg_right (show τ≤g^2*M/4 by linarith only [thermal,mx]) Mpos.le]
  have z2:z≤d^2/4:=by
    nlinarith only [dust,d2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le mm 2) (sq_nonneg g)]
  nlinarith only [cover,t2,z2,ww,sq_pos_of_pos dp]
end LongTails.Proofs.SeparableLogisticIntervals
