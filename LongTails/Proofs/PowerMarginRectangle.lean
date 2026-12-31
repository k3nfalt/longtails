import LongTails.Proofs.PowerMarginPrediction

namespace LongTails.Proofs.PowerMarginRectangle

open Finset Real
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point)
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)

variable {k d : ℕ}

abbrev Profile (k d : ℕ) := Fin k → Fin d → Bool

def Box (R : Finset (Profile k d)) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, ∀ i, Function.update x i (y i) ∈ R

noncomputable def vec (x : Profile k d) (i : Fin k) := initialVector (x i)

noncomputable def agg (x : Profile k d) := ∑ i, vec x i

noncomputable def mu (R : Finset (Profile k d)) (i : Fin k) :=
  (R.card : ℝ)⁻¹ • ∑ x ∈ R, vec x i

lemma centered (R : Finset (Profile k d)) (i : Fin k) :
    ∑ x ∈ R, (vec x i - mu R i) = 0 := by
  rcases R.eq_empty_or_nonempty with h|h
  · simp [h]
  have hR : (R.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,mu,smul_inv_smul₀ hR,sub_self]

lemma swap {R : Finset (Profile k d)} (hr : Box R) (i : Fin k)
    (f g : Profile k d → Point d)
    (hf : ∀ x y : Profile k d, f (Function.update x i (y i)) = f y)
    (hg : ∀ x y : Profile k d, g (Function.update x i (y i)) = g x) :
    (R.card:ℝ) * ∑ x ∈ R, ⟪f x,g x⟫ = ⟪∑ x ∈ R, f x,∑ y ∈ R, g y⟫ := by
  let e (z : Profile k d × Profile k d) :=
    (Function.update z.1 i (z.2 i),Function.update z.2 i (z.1 i))
  have hin (z) (hz : z ∈ R ×ˢ R) : e z ∈ R ×ˢ R := by
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_product.mpr ⟨hr _ hx _ hy i,hr _ hy _ hx i⟩
  have h : Function.Involutive e := by
    intro z
    simp [e]
  have hs : ∑ z ∈ R ×ˢ R, ⟪f z.1,g z.1⟫ = ∑ z ∈ R ×ˢ R, ⟪f z.2,g z.1⟫ := by
    refine sum_nbij' e e hin hin (fun z _ => h z) (fun z _ => h z) ?_
    intro z _
    simp [e,hf,hg]
  rw [sum_product,sum_product] at hs
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at hs
  rw [sum_comm] at hs
  rw [sum_inner]
  simp_rw [inner_sum]
  exact hs

lemma orthogonal {R : Finset (Profile k d)} (hr : Box R) (i j : Fin k) (h : j ≠ i) :
    ∑ x ∈ R, ⟪vec x i - mu R i,vec x j - mu R j⟫ = 0 := by
  rcases R.eq_empty_or_nonempty with he|he
  · simp [he]
  have ht : (0:ℝ) < R.card := by exact_mod_cast card_pos.mpr he
  apply mul_left_cancel₀ ht.ne'
  rw [mul_zero]
  have hh := swap hr i (fun x => vec x i - mu R i) (fun x => vec x j - mu R j)
    (by intros; simp [vec]) (by intros; simp [vec,h])
  simpa only [centered,inner_zero_right] using hh

lemma norm_agg (hd : 0 < d) {R : Finset (Profile k d)} (hr : Box R) :
    ∑ x ∈ R, (‖agg x‖^2 - k) =
      (R.card:ℝ)*(‖∑ i,mu R i‖^2 - ∑ i, ‖mu R i‖^2) := by
  let f := fun x i => vec x i - mu R i
  let u := ∑ i,mu R i
  have he (x) : agg x = (∑ i,f x i) + u := by simp [agg,f,u,sum_sub_distrib]
  have h₀ : ∑ x ∈ R, ⟪∑ i,f x i,u⟫ = 0 := by
    rw [← sum_inner,sum_comm]
    simp only [f,centered,sum_const_zero,inner_zero_left]
  have h₁ : ∑ x ∈ R, ‖∑ i,f x i‖^2 = ∑ i,∑ x ∈ R, ‖f x i‖^2 := by
    simp_rw [← real_inner_self_eq_norm_sq,sum_inner,inner_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_eq_single i (fun j _ hij => orthogonal hr i j hij) (by simp)
  have h₂ (i) : ∑ x ∈ R, ‖f x i‖^2 = (R.card:ℝ)*(1-‖mu R i‖^2) := by
    have h₃ : ∑ x ∈ R, ⟪f x i,mu R i⟫ = 0 := by rw [← sum_inner]; simp only [f,centered,inner_zero_left]
    have h := sum_congr (s₁ := R) (s₂ := R) rfl fun x _ => show
        ‖f x i‖^2 = 1-‖mu R i‖^2-2*⟪f x i,mu R i⟫ by
      have h := norm_add_sq_real (f x i) (mu R i)
      rw [show f x i + mu R i = vec x i by simp [f],vec,initialVector_norm hd] at h
      linarith
    simpa only [sum_sub_distrib,← mul_sum,h₃,sum_const,nsmul_eq_mul,mul_zero,sub_zero,mul_sub] using h
  simp_rw [he,norm_add_sq_real]
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,h₁,← mul_sum,h₀]
  simp only [h₂,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  unfold u
  ring


open RademacherDirections

lemma mgf {d : ℕ} (v : Point d) :
    (∑ θ, exp ((d:ℝ)/2*(2*⟪initialVector θ,v⟫-‖v‖^2))) ≤ 2^d := by
  let a := fun i => v i
  have h : ∑ θ, exp (√d * lin a θ) ≤ 2^d * exp ((d:ℝ)*‖v‖^2/2) := by
    let e : Equiv.Perm (Fin d → Bool) :=
      ⟨fun θ i => !(θ i),fun θ i => !(θ i),by intro θ; ext; simp,by intro θ; ext; simp⟩
    have he (θ) : lin a (e θ) = -lin a θ := by
      unfold lin
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by simp [e,sgn]; cases θ i <;> simp
    have hx := Equiv.sum_comp e (fun θ => exp (√d * lin a θ))
    simp only [he,mul_neg] at hx
    have hs := PreferenceSignMoments.cosh_sum_bound a √d
    have hv : ∑ i, a i ^ 2 = ‖v‖^2 := by
      simpa only [sq] using (OracleTemplate.MatrixGeneralizedZO.norm_sq_eq_sum v).symm
    rw [sq_sqrt (by positivity),hv] at hs
    simp only [cosh_eq,← sum_div,sum_add_distrib] at hs
    linarith only [hx,hs]
  have hd : (d:ℝ) * (√(d:ℝ))⁻¹ = √d := by
    conv_lhs => lhs; rw [← sq_sqrt (Nat.cast_nonneg d)]
    by_cases hz : √(d:ℝ) = 0
    · simp [hz]
    rw [sq,mul_assoc,mul_inv_cancel₀ hz,mul_one]
  apply le_of_mul_le_mul_right _ (exp_pos (d*‖v‖^2/2))
  rw [sum_mul]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun θ _ => ?_
  rw [← exp_add,real_inner_comm,initialVector,real_inner_smul_right,
    OracleTemplate.MatrixGeneralizedZO.inner_vec]
  change exp ((d:ℝ)/2*(2*((√(d:ℝ))⁻¹*lin a θ) - ‖v‖^2) + _) = _
  congr 1
  linarith only [congrArg (fun z => z*lin a θ) hd]

noncomputable def charge (R : Finset (Profile k d)) :=
  log (Fintype.card (Profile k d)) - log R.card

lemma info (R : Finset (Profile k d)) :
    (d:ℝ) * ∑ i, ‖mu R i‖^2 ≤ 2 * charge R := by
  rcases R.eq_empty_or_nonempty with he|he
  · simp [he,mu,charge]
    positivity
  have hN : 0 < (Fintype.card (Profile k d):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hR : 0 < (R.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr he)
  let F := fun i θ => exp ((d:ℝ)/2*(2*⟪initialVector θ,mu R i⟫ - ‖mu R i‖^2))
  let G := fun x : Profile k d => (d:ℝ)/2 * ∑ i, (2*⟪vec x i,mu R i⟫ - ‖mu R i‖^2)
  have hG : (∑ x ∈ R, exp (G x)) ≤ (Fintype.card (Profile k d):ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ R)
      (fun x _ _ => (exp_pos (G x)).le)).trans ?_
    have h := Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset (Fin d → Bool))) F
    rw [Fintype.piFinset_univ] at h
    simp only [G,mul_sum,Real.exp_sum,vec]
    change (∑ x : Profile k d, ∏ i, F i (x i)) ≤ _
    rw [← h]
    refine (Finset.prod_le_prod₀ (f := fun i => ∑ θ, F i θ) (fun i _ => sum_nonneg (fun θ _ => (exp_pos _).le))
      (fun i _ => mgf (mu R i))).trans_eq ?_
    simp [Profile]
  have hs : (∑ x ∈ R, G x) = R.card * ((d:ℝ)/2 * ∑ i, ‖mu R i‖^2) := by
    unfold G
    rw [← mul_sum,sum_comm,mul_left_comm (R.card:ℝ),mul_sum _ _ (R.card:ℝ)]
    congr 1
    apply sum_congr rfl
    intro i _
    have hv := centered R i
    rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,sub_eq_zero] at hv
    rw [sum_sub_distrib,← mul_sum,← sum_inner,hv,real_inner_smul_left,real_inner_self_eq_norm_sq,
      sum_const,nsmul_eq_mul]
    ring
  have hh := sum_le_sum (s := R) fun x _ => add_one_le_exp (G x - charge R)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,hs,Real.exp_sub,← sum_div] at hh
  have ht : exp (charge R) = Fintype.card (Profile k d) / (R.card:ℝ) := by
    rw [charge,exp_sub,exp_log hN,exp_log hR]
  have hl := hh.trans (div_le_div_of_nonneg_right hG (exp_pos _).le)
  rw [ht,div_div_eq_mul_div,mul_div_cancel_left₀ _ hN.ne'] at hl
  apply le_of_mul_le_mul_left _ hR
  linarith only [hl]


noncomputable def rent (m : Fin k → Point d) (x : Profile k d) :=
  (d:ℝ)*((‖agg x‖^2 - k) + ∑ i, (‖vec x i - m i‖^2-1))

noncomputable def potential (R : Finset (Profile k d)) (m : Fin k → Point d) :=
  ∑ x ∈ R, rent m x + R.card * (4 * charge R)

lemma terminal (hd : 0 < d) {R : Finset (Profile k d)} (hr : Box R)
    (m : Fin k → Point d) (z : Point d) :
    (∑ x ∈ R, (d:ℝ)*(2*⟪agg x,z⟫ - ‖z‖^2)) ≤ potential R m := by
  have hh (i) : ∑ x ∈ R, (‖vec x i - m i‖^2-1) ≥ -(R.card:ℝ)*‖mu R i‖^2 := by
    have hv := centered R i
    rw [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,sub_eq_zero] at hv
    simp only [norm_sub_sq_real,vec,initialVector_norm hd,one_pow,sum_sub_distrib,sum_add_distrib,
      ← mul_sum,← sum_inner,sum_const,nsmul_eq_mul]
    unfold vec at hv
    rw [hv,real_inner_smul_left]
    have hn := sq_nonneg ‖mu R i - m i‖
    rw [norm_sub_sq_real] at hn
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) R.card) hn]
  have hs : ∑ x ∈ R, agg x = (R.card:ℝ) • ∑ i,mu R i := by
    rw [Finset.smul_sum]
    unfold agg
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    have hv := centered R i
    rwa [sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℝ,sub_eq_zero] at hv
  have h₀ := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [← mul_sum,sum_comm] at h₀
  have h₁ := sq_nonneg ‖(∑ i,mu R i) - z‖
  rw [norm_sub_sq_real] at h₁
  unfold potential rent
  rw [← mul_sum,sum_sub_distrib,← mul_sum,← sum_inner,hs,real_inner_smul_left,
    sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,norm_agg hd hr]
  have hd' := Nat.cast_nonneg (α := ℝ) d
  have hc := Nat.cast_nonneg (α := ℝ) R.card
  linarith only [mul_le_mul_of_nonneg_left h₀ hd',mul_nonneg (mul_nonneg hd' hc) h₁,
    mul_le_mul_of_nonneg_left (info R) hc]

lemma initial (hd : 0 < d) :
    potential (univ : Finset (Profile k d)) 0 = 0 := by
  have hr : Box (univ : Finset (Profile k d)) := by intro x _ y _ i; exact mem_univ _
  have h := info (univ : Finset (Profile k d))
  simp only [charge,card_univ,sub_self,mul_zero] at h
  have hm (i : Fin k) : mu (univ : Finset (Profile k d)) i = 0 := by
    apply norm_eq_zero.mp
    have hi := single_le_sum (f := fun j => ‖mu (univ : Finset (Profile k d)) j‖^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    have ht := (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg d)).trans h
    exact by_contra fun hu => (not_lt.mpr ht) (mul_pos (Nat.cast_pos.mpr hd) (sq_pos_of_ne_zero hu))
  simp only [potential,rent,charge,Pi.zero_apply,sub_zero,vec,initialVector_norm hd,one_pow,sub_self,
    sum_const_zero,add_zero,card_univ,mul_zero,← mul_sum,norm_agg hd hr,hm,norm_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]

end LongTails.Proofs.PowerMarginRectangle
