import LongTails.Proofs.SeparableLogisticHelper
import LongTails.Proofs.SeparableLogisticSimplexParameters

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticSimplexParameters
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticHelperInvariant

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def projection (a s : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  -1+2*mean z/s+2*(z i-mean z)/(1+a)

lemma projection_eq {a s : ℝ} (hr : 0 < Fintype.card ι)
    (hs : s=1-((Fintype.card ι : ℝ)-1)*a) (hs' : s ≠ 0) (ha : 1+a ≠ 0)
    (z : ι → ℝ) (i : ι) :
    ∑ j, projection a s z j*column a j i = 2*z i-s := by
  let c := -1+2*mean z/s
  have he : (∑ j,projection a s z j) = (Fintype.card ι : ℝ)*c := by
    simp only [projection,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,centered_sum hr,
      mul_zero,zero_div,add_zero,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp [c]; ring
  rw [gram_sum,he]
  change (1+a)*(c+2*(z i-mean z)/(1+a))-a*((Fintype.card ι : ℝ)*c)=_
  rw [mul_add,show (1+a)*(2*(z i-mean z)/(1+a))=2*(z i-mean z) by field_simp]
  have hh := congrArg (fun x : ℝ => c*x) hs
  have hval : c*s = -s+2*mean z := by dsimp only [c]; field_simp
  linarith only [hh,hval]

omit [DecidableEq ι] in
lemma projection_bound {a s D : ℝ} (hr : 1 ≤ (Fintype.card ι : ℝ)) (ha : 0 ≤ a)
    (hs : 0 < s) (hD : D ≤ s/8) (hD' : D ≤ 1/64)
    {z : ι → ℝ} (hz : (∑ i, |z i|) ≤ D) (i : ι) : |projection a s z i| ≤ 2 := by
  have hr' : (0:ℝ) < Fintype.card ι := by linarith
  have hn : 0 ≤ D := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (z j))).trans hz
  have hm : |mean z| ≤ D := (mean_bound hz).trans ((div_le_iff₀ hr').mpr (by nlinarith [mul_le_mul_of_nonneg_left hr hn]))
  have hi : |z i| ≤ D := (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)).trans hz
  have hd : |2*(z i-mean z)/(1+a)| ≤ 4*D := by
    rw [abs_div,abs_of_pos (by linarith : 0<1+a),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_le_iff₀ (by linarith : 0<1+a)]
    nlinarith [abs_sub (z i) (mean z),mul_nonneg ha hn]
  have hc : |2*mean z/s| ≤ 1/4 := by
    rw [abs_div,abs_of_pos hs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ hs]
    linarith
  unfold projection
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2,(abs_le.mp hc).1,(abs_le.mp hc).2]

omit [DecidableEq ι] in
lemma passive_projection (y : ι → E) (h : E) (d : ι → ℝ)
    (ho : ∀ i, ⟪h-∑ j,d j • y j,y i⟫=0) :
    let b := h-∑ j,d j • y j
    ⟪h,b⟫ = ‖b‖^2 := by
  let b := h-∑ j,d j • y j
  have he : h=b+∑ j,d j • y j := by dsimp [b]; abel
  change ⟪h,b⟫=_
  conv_lhs => lhs; rw [he]
  rw [inner_add_left,real_inner_self_eq_norm_sq,sum_inner]
  have hzero (i : ι) : ⟪y i,b⟫=0 := (real_inner_comm _ _).trans (ho i)
  simp [real_inner_smul_left,hzero,b]

omit [DecidableEq ι] in
lemma invariant (y : ι → E) (h : E) (d : ι → ℝ) (w : ℕ → E)
    (b : ℕ → ι → ℝ) (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j)
    (hstep : ∀ t, w (t+1)=w t+(∑ i,b t i • y i)+q t • h)
    (ho : ∀ i, ⟪h-∑ j,d j • y j,y i⟫=0) (t : ℕ) :
    ⟪w 0,h⟫ + ∑ j,d j*(⟪w t,y j⟫-⟪w 0,y j⟫) ≤ ⟪w t,h⟫ := by
  let e := h-∑ j,d j • y j
  have hperp (i : ι) : ⟪y i,e⟫=0 := (real_inner_comm _ _).trans (ho i)
  have hhe := passive_projection y h d ho
  change ⟪h,e⟫ = ‖e‖^2 at hhe
  have hprogress : ⟪w 0,e⟫ ≤ ⟪w t,e⟫ := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [hstep,inner_add_left,inner_add_left,sum_inner,real_inner_smul_left,hhe]
      simp only [real_inner_smul_left,hperp,mul_zero,Finset.sum_const_zero,add_zero]
      linarith [mul_nonneg (hq t) (sq_nonneg ‖e‖)]
  simp only [e,inner_sub_right,inner_sum,real_inner_smul_right] at hprogress
  simp only [mul_sub,Finset.sum_sub_distrib]
  linarith

end LongTails.Proofs.SeparableLogisticHelperInvariant
