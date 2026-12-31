import LongTails.Proofs.PowerMarginCentered
import LongTails.Proofs.PowerMarginWitness

namespace LongTails.Proofs.PowerMarginBenchmark

open Finset Real PowerMarginRectangle PowerMarginFacets PowerMarginCentered
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)
open scoped RealInnerProductSpace

variable {k d : ℕ}

lemma average_size (hd : 0 < d) (hk : 64 ≤ (k:ℝ)) :
    (∑ x : Frame k d, ‖agg x.1‖) ≤ Fintype.card (Frame k d)*((k:ℝ)/8) := by
  have h := initial (k:=k) hd
  simp only [potential,rent,charge,Pi.zero_apply,sub_zero,vec,initialVector_norm hd,one_pow,
    sub_self,sum_const_zero,add_zero,card_univ,mul_zero,← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul] at h
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (Nat.cast_pos.mpr hd).ne')
  have ht (x : Profile k d) : ‖agg x‖ ≤ ‖agg x‖^2/16 + k/16 := by
    nlinarith only [sq_nonneg (‖agg x‖-8),hk]
  have hb := sum_le_sum (s:=univ) fun x _ => ht x
  rw [sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul,he] at hb
  rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Fin d → Bool)))]

noncomputable def hull (x : Profile k d) := Submodule.span ℝ (Set.range (vec x))

noncomputable def witness (hd : 0 < d) (x : Frame k d) : Ball d :=
  ⟨(hull x.1)ᗮ.starProjection (target x),mem_closedBall_zero_iff.mpr
    ((Submodule.norm_starProjection_apply_le _ _).trans_eq (initialVector_norm hd _))⟩

variable [NeZero k]

lemma height_eq (hd : 0 < d) (x : Frame k d) :
    (k:ℝ)*level x (witness hd x).val =
      1-‖(hull x.1).starProjection (target x)‖^2 := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos k)
  have h (z) (hz : z ∈ hull x.1) : ⟪z,(witness hd x).val⟫ = 0 :=
    (Submodule.mem_orthogonal (hull x.1) _).mp
      (Submodule.starProjection_apply_mem _ _) z hz
  obtain ⟨i,hi⟩ := minimizing x.1 (witness hd x).val
  have ht : vec x.1 i ∈ hull x.1 := Submodule.subset_span (Set.mem_range_self _)
  have he : agg x.1 ∈ hull x.1 :=
    Submodule.sum_mem _ (fun j _ => Submodule.subset_span (Set.mem_range_self _))
  rw [level,hi,h _ ht,zero_add,offset,real_inner_smul_left,mul_inv_cancel_left₀ hp.ne',
    inner_sub_left,h _ he,sub_zero]
  have hl := Submodule.norm_sq_eq_add_norm_sq_starProjection (target x) (hull x.1)
  rw [show ‖target x‖ = 1 from initialVector_norm hd _,one_pow] at hl
  have h₀ := h _ (Submodule.starProjection_apply_mem (hull x.1) (target x))
  have hv : ⟪target x,(witness hd x).val⟫ = ‖(witness hd x).val‖^2 := by
    rw [← real_inner_self_eq_norm_sq (witness hd x).val]
    nth_rw 2 [show (witness hd x).val = target x - (hull x.1).starProjection (target x) by
      simp [witness,Submodule.starProjection_orthogonal]]
    rw [inner_sub_left,h₀,sub_zero]
  rw [hv]
  unfold witness
  linarith only [hl]

lemma average_height (hd : 0 < d) (hc : 1024*(k:ℝ) ≤ d) :
    (Fintype.card (Frame k d):ℝ)/2 ≤
      ∑ x : Frame k d, (k:ℝ)*level x (witness hd x).val := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_div_assoc]
  apply le_trans (b:=∑ _ : Profile k d, (Fintype.card (Fin d → Bool):ℝ)/2)
    (by simp)
  apply sum_le_sum
  intro y _
  let b (θ : Fin d → Bool) := if 1/2 < ‖(hull y).starProjection (initialVector θ)‖
    then (1:ℝ) else 0
  have hh (θ : Fin d → Bool) :
      3/4-b θ ≤ k*level (y,θ) (witness hd (y,θ)).val := by
    rw [height_eq]
    simp only [b,target]
    split
    · have he : ‖(hull y).starProjection (initialVector θ)‖ ≤ 1 :=
        (Submodule.norm_starProjection_apply_le _ _).trans_eq (initialVector_norm hd _)
      nlinarith [norm_nonneg ((hull y).starProjection (initialVector θ))]
    next h => nlinarith [norm_nonneg ((hull y).starProjection (initialVector θ))]
  have hs : Module.finrank ℝ (hull y) ≤ k :=
    (finrank_range_le_card (R:=ℝ) (vec y)).trans_eq (Fintype.card_fin _)
  have hb : 4*(k:ℝ)*∑ θ, b θ ≤ (Fintype.card (Fin d → Bool):ℝ) := by
    simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      using PowerMarginWitness.projected (hull y) hs hc hk
  apply le_trans _ (sum_le_sum (s:=univ) fun θ _ => hh θ)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hn : 0 ≤ ∑ θ, b θ := sum_nonneg fun θ _ => by unfold b; split <;> norm_num
  nlinarith only [hb,hn,hk]

end LongTails.Proofs.PowerMarginBenchmark
