import LongTails.Proofs.PowerMarginFacets
import LongTails.Proofs.PowerMarginMatrix

namespace LongTails.Proofs.PowerMarginWitness

open Finset Real PowerMarginRectangle PowerMarginFacets PowerMarginMatrix
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)
open scoped RealInnerProductSpace

variable {k d : ℕ}

lemma projected (S : Submodule ℝ (Point d)) (hs : Module.finrank ℝ S ≤ k)
    (hc : 1024*(k:ℝ) ≤ d) (hk : 1 ≤ (k:ℝ)) :
    (4*(k:ℝ)) * (∑ θ, if 1/2 < ‖S.starProjection (initialVector θ)‖ then (1:ℝ) else 0) ≤
      (2:ℝ)^d := by
  classical
  obtain ⟨R,hR,hb,hn⟩ := packing S
  let f (v : S) (θ : Fin d → Bool) := exp ((d:ℝ)/2*
    (2*⟪initialVector θ,(1/8:ℝ) • (v:Point d)⟫-‖(1/8:ℝ) • (v:Point d)‖^2))
  have hm (θ : Fin d → Bool) : exp (d/32) *
      (if 1/2 < ‖S.starProjection (initialVector θ)‖ then (1:ℝ) else 0) ≤ ∑ v ∈ R, f v θ := by
    split
    next h =>
      rw [mul_one]
      let z := S.orthogonalProjectionOnto (initialVector θ)
      have hx : 1/2 < ‖z‖ := h
      have hp : 0 < ‖z‖ := by linarith
      let y := (2/‖z‖) • z
      have hy : ‖y‖ = 2 := by
        unfold y
        rw [norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2/‖z‖)]
        field_simp
      obtain ⟨v,hv,hv'⟩ := hn y hy.le
      have hh := (real_inner_le_norm z (y-v)).trans (mul_le_mul_of_nonneg_left hv' hp.le)
      have he : ⟪z,y⟫ = 2*‖z‖ := by
        simp only [y,real_inner_smul_right,real_inner_self_eq_norm_sq]
        field_simp
      rw [inner_sub_right, he,show ⟪z,v⟫ = ⟪initialVector θ,(v:Point d)⟫ from
        Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v _] at hh
      apply le_trans _ (single_le_sum (f := fun w => f w θ) (fun _ _ => (exp_pos _).le) hv)
      apply exp_le_exp.mpr
      rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/8)]
      have hv₂ : ‖(v:Point d)‖ ≤ 2 := hb v hv
      have hi : 1/16 ≤ 2*(1/8*⟪initialVector θ,(v:Point d)⟫)-(1/8*‖(v:Point d)‖)^2 := by
        nlinarith [norm_nonneg (v:Point d)]
      linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) d)]
    · rw [mul_zero]; exact sum_nonneg fun _ _ => (exp_pos _).le
  have hh := sum_le_sum (s := univ) fun θ _ => hm θ
  rw [← mul_sum,sum_comm] at hh
  have ht := hh.trans (sum_le_sum fun v _ => show ∑ θ, f v θ ≤ 2^d from mgf _)
  rw [sum_const,nsmul_eq_mul] at ht
  have he : 4*(k:ℝ)*R.card ≤ exp (d/32) := by
    apply le_trans (b := exp (4*k)*exp (5*k))
    · apply mul_le_mul (by linarith [add_one_le_exp (4*k)]) _ (by positivity) (exp_pos _).le
      apply le_trans (b := (5:ℝ)^k)
      · exact_mod_cast hR.trans (Nat.pow_le_pow_right (by decide : 0 < 5) hs)
      rw [mul_comm,exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 5]) _
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  apply le_of_mul_le_mul_left _ (exp_pos (d/32))
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*(k:ℝ))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (by positivity)

noncomputable def space (x : Profile k d) (i : Fin k) :=
  Submodule.span ℝ (Set.range fun j => if j = i then 0 else vec x j)

noncomputable def res (x : Profile k d) (i : Fin k) :=
  vec x i - (space x i).starProjection (vec x i)

lemma res_norm (hd : 0 < d) (x : Profile k d) (i : Fin k) : ‖res x i‖^2 ≤ 1 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection (vec x i) (space x i)
  rw [vec,initialVector_norm hd,one_pow] at h
  rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply] at h
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) h.ge

def flip (i : Fin k) (x : Profile k d) := Function.update x i (fun j => !(x i j))

lemma flipped (x : Profile k d) (i j : Fin k) :
    vec (flip i x) j = if j = i then -vec x j else vec x j := by
  by_cases h : j = i
  · subst j
    simp only [vec,flip,Function.update_self,ite_true,initialVector]
    rw [← smul_neg]
    congr 1
    ext l
    cases hl : x i l <;> simp [OracleTemplate.MatrixGeneralizedZO.signVec,
      OracleTemplate.MatrixGeneralizedZO.sgnR,hl]
  · simp [vec,flip,h]


lemma flip_space (x : Profile k d) (i j : Fin k) : space (flip i x) j = space x j := by
  have h (x : Profile k d) : space (flip i x) j ≤ space x j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    have hv : (if l = j then 0 else vec x l) ∈ space x j := Submodule.subset_span ⟨l,rfl⟩
    by_cases hl : l = j
    · simp [hl]
    change (if l = j then 0 else vec (flip i x) l) ∈ space x j
    rw [ite_eq_right hl] at hv ⊢
    rw [flipped]
    split
    · exact (space x j).neg_mem hv
    · exact hv
  exact le_antisymm (h x) (by simpa [flip] using h (flip i x))

lemma res_flip (x : Profile k d) (i j : Fin k) :
    res (flip i x) j = if j = i then -res x j else res x j := by
  unfold res
  simp only [flip_space,flipped]
  split
  · rw [map_neg]; abel
  · rfl

lemma energy (hd : 0 < d) :
    (∑ x : Profile k d, ‖∑ i, res x i‖^2) ≤ (Fintype.card (Profile k d):ℝ)*k := by
  have zero (i j : Fin k) (h : j ≠ i) : (∑ x : Profile k d, ⟪res x i,res x j⟫) = 0 := by
    have he : Function.Involutive (flip (d:=d) i) := by intro x; simp [flip]
    have hh := Equiv.sum_comp he.toPerm (fun x => ⟪res x i,res x j⟫)
    change (∑ x : Profile k d, ⟪res (flip i x) i,res (flip i x) j⟫) = _ at hh
    simp only [res_flip,ite_true,ite_eq_right h,inner_neg_left,sum_neg_distrib] at hh
    linarith
  simp_rw [← real_inner_self_eq_norm_sq,sum_inner,inner_sum]
  rw [sum_comm]
  apply le_trans (b := ∑ _i : Fin k, (Fintype.card (Profile k d):ℝ))
  · apply sum_le_sum
    intro i _
    rw [sum_comm,sum_eq_single i (fun j _ hj => zero i j hj) (by simp)]
    simp_rw [real_inner_self_eq_norm_sq]
    simpa using sum_le_sum (s := univ) fun x _ => res_norm hd x i
  · simp [mul_comm]

noncomputable def bad (x : Profile k d) (i : Fin k) :=
  if 1/2 < ‖(space x i).starProjection (vec x i)‖ then (1:ℝ) else 0

lemma failures (i : Fin k) (hc : 1024*(k:ℝ) ≤ d) (hk : 1 ≤ (k:ℝ)) :
    (4*(k:ℝ)) * ∑ x : Profile k d, bad x i ≤ (Fintype.card (Profile k d):ℝ) := by
  let e := fun z : Profile k d × (Fin d → Bool) => (Function.update z.1 i z.2,z.1 i)
  have he : Function.Involutive e := by intro z; simp [e]
  have hh := Equiv.sum_comp he.toPerm (fun z => bad z.1 i)
  change (∑ z : Profile k d × (Fin d → Bool), bad (Function.update z.1 i z.2) i) = _ at hh
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hh
  have h (x : Profile k d) :
      4*(k:ℝ)*(∑ θ, bad (Function.update x i θ) i) ≤ (2:ℝ)^d := by
    have hs : Module.finrank ℝ (space x i) ≤ k :=
      (finrank_range_le_card (R:=ℝ) (fun j => if j = i then 0 else vec x j)).trans_eq
        (Fintype.card_fin _)
    have he' (θ : Fin d → Bool) : space (Function.update x i θ) i = space x i := by
      unfold space
      congr 2
      funext j
      by_cases hj : j = i <;> simp [hj,vec]
    simpa only [bad,he',vec,Function.update_self] using projected (space x i) hs hc hk
  have ht := sum_le_sum (s := univ) fun x _ => h x
  rw [← mul_sum,hh] at ht
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,← mul_sum] at ht
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^d)
  simp only [Profile,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [ht]


variable [NeZero k]

def Good (x : Profile k d) :=
  ‖∑ i, res x i‖ ≤ 2*√k ∧ ∀ i, ‖(space x i).starProjection (vec x i)‖ ≤ 1/2

open scoped Classical in
lemma majority (hd : 0 < d) (hc : 1024*(k:ℝ) ≤ d) :
    (Fintype.card (Profile k d):ℝ)/2 ≤ ∑ x : Profile k d, if Good x then (1:ℝ) else 0 := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hl (x : Profile k d) :
      4*(k:ℝ)*(1-(if Good x then (1:ℝ) else 0)) ≤
        ‖∑ i, res x i‖^2 + 4*k*∑ i, bad x i := by
    have hb (i) : 0 ≤ bad x i := by unfold bad; split <;> norm_num
    have hh := mul_nonneg (show (0:ℝ) ≤ 4*k by positivity)
      (sum_nonneg (s := univ) fun i _ => hb i)
    split
    · rw [sub_self,mul_zero]; exact add_nonneg (sq_nonneg _) hh
    next h =>
      rw [sub_zero,mul_one]
      unfold Good at h
      push Not at h
      by_cases h₁ : ‖∑ i, res x i‖ ≤ 2*√k
      · obtain ⟨i,hi⟩ := h h₁
        have ht := single_le_sum (f := bad x) (fun j _ => hb j) (mem_univ i)
        rw [show bad x i = 1 from ite_eq_left hi] at ht
        exact le_add_of_nonneg_of_le (sq_nonneg _) (le_mul_of_one_le_right (by positivity) ht)
      have ht := pow_le_pow_left₀ (by positivity) (not_le.mp h₁).le 2
      rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at ht
      linarith
  have ht := sum_le_sum (s := univ) fun x _ => hl x
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    sum_comm (f := fun x i => bad x i)] at ht
  have hu := sum_le_sum (s := univ) fun i _ => failures i hc hk
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by linarith)
  linarith only [ht,hu,energy (k:=k) hd]

open scoped Classical in
noncomputable def aim (x : Profile k d) : Ball d :=
  if hx : Good x then ⟨(2*√k)⁻¹ • ∑ i, res x i,mem_closedBall_zero_iff.mpr (by
    have hk := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos k)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
    exact hx.1)⟩ else ⟨0,mem_closedBall_zero_iff.mpr (by simp)⟩

lemma gain (hd : 0 < d) (hc : 1024*(k:ℝ) ≤ d) :
    (Fintype.card (Profile k d):ℝ) / (8*√k) ≤
      ∑ x : Profile k d, height x (aim x).val := by
  classical
  have hk := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos k)
  have hl (x : Profile k d) : (if Good x then (1:ℝ) else 0)/(4*√k) ≤ height x (aim x).val := by
    apply le_inf'
    intro i _
    by_cases h : Good x
    · simp only [aim,dite_eq_left h,ite_eq_left h,real_inner_smul_right,inner_sum]
      have ho (j : Fin k) (hj : j ≠ i) : ⟪vec x i,res x j⟫ = 0 := by
        have hm : vec x i ∈ space x j := Submodule.subset_span ⟨i,ite_eq_right hj.symm⟩
        exact (Submodule.mem_orthogonal (space x j) _).mp
          (Submodule.sub_starProjection_mem_orthogonal (vec x j)) _ hm
      have hv : ‖vec x i‖ = 1 := initialVector_norm hd _
      rw [sum_eq_single i (fun j _ hj => ho j hj) (by simp),res,inner_sub_right,
        real_inner_self_eq_norm_sq,hv]
      have hh := real_inner_le_norm (vec x i) ((space x i).starProjection (vec x i))
      rw [hv] at hh
      field_simp
      linarith only [hh,h.2 i]
    · simp [aim,h]
  apply le_trans _ (sum_le_sum fun x _ => hl x)
  rw [← sum_div]
  apply le_trans _ (div_le_div_of_nonneg_right (majority hd hc) (by positivity))
  exact le_of_eq (by ring)

end LongTails.Proofs.PowerMarginWitness
