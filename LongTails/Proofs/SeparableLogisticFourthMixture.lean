import LongTails.Proofs.SeparableLogisticFourthSupport

namespace LongTails.Proofs.SeparableLogisticFourthMixture

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma split {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) (q : Fin n → ℝ) (qn : ∀ a,0≤q a)
    {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    {δ : ℝ} (cold : ∀ a,i≠a → j≠a → k≠a → q a≤δ) (dp : 0≤δ) :
    let G:Finset (Fin n):={i,j,k}
    let r:=∑ a∈Gᶜ,q a • x a
    let v:=∑ a∈Gᶜ,q a
    ‖r‖≤v ∧ v≤n*δ ∧ 0≤v ∧
      (∑ a,q a • x a)=q i • x i+q j • x j+q k • x k+r ∧
      (∑ a,q a)=q i+q j+q k+v ∧ G.card=3 := by
  classical
  intro G r v
  have sq := Finset.sum_add_sum_compl G q
  have sv := Finset.sum_add_sum_compl G (fun a=>q a • x a)
  have sj : j∉({k}:Finset (Fin n)) := by simp [jk]
  have si : i∉({j,k}:Finset (Fin n)) := by simp [ij,ik]
  simp only [G,Finset.sum_insert si,Finset.sum_insert sj,Finset.sum_singleton] at sq sv
  refine ⟨(norm_sum_le _ _).trans (Finset.sum_le_sum ?_),?_,Finset.sum_nonneg (fun a _=>qn a),
    by simpa only [add_assoc,r,G] using sv.symm,by simpa only [add_assoc,v,G] using sq.symm,?_⟩
  · intro a _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (qn a)]
    simpa using mul_le_mul_of_nonneg_left (hx a) (qn a)
  · have sc a (ha : a∈Gᶜ) : q a≤δ := by
      have nt : a∉G := Finset.mem_compl.mp ha
      apply cold a <;> rintro rfl <;> simp [G] at nt
    have total:=Finset.sum_le_sum (s:=Gᶜ) sc
    simp only [Finset.sum_const,nsmul_eq_mul] at total
    apply total.trans (mul_le_mul_of_nonneg_right _ dp)
    exact_mod_cast (show Gᶜ.card≤n by simpa using Finset.card_le_univ Gᶜ)
  · simp [G,si,sj]

lemma fraction (x y z V r : E) {a b f v : ℝ} (an : 0≤a) (bn : 0≤b) (fn : 0≤f)
    (sum : a+b+f+v=1) (cold : ‖r‖≤v) (small : v≤1/1000)
    (mix : V=a • x+b • y+f • z+r) (vu : ‖V‖≤1) (zu : ‖z‖≤1)
    (xscore : ⟪V,x⟫≤1/10) (yscore : ⟪V,y⟫≤1/10) (radial : 999/1000≤‖V‖^2) : 99/100≤f := by
  have self : ‖V‖^2=a*⟪V,x⟫+b*⟪V,y⟫+f*⟪V,z⟫+⟪V,r⟫ := by
    rw [←real_inner_self_eq_norm_sq]
    conv_lhs => rhs;rw [mix]
    simp only [inner_add_right,real_inner_smul_right]
  have dot (w:E) := (real_inner_le_norm V w).trans (by simpa using mul_le_mul_of_nonneg_right vu (norm_nonneg w))
  nlinarith only [self,radial,mul_le_mul_of_nonneg_left xscore an,mul_le_mul_of_nonneg_left yscore bn,
    mul_le_mul_of_nonneg_left ((dot z).trans zu) fn,(dot r).trans cold,sum,small]

lemma radial_loss (x y z V r : E) {a b f v : ℝ} (an : 0≤a) (bn : 0≤b) (fn : f≤1)
    (sum : a+b+f+v=1) (cold : ‖r‖≤v) (mix : V=a • x+b • y+f • z+r)
    (xu : ‖x‖≤1) (yu : ‖y‖≤1) (zu : ‖z‖≤1) (vu : ‖V‖≤1) :
    1-‖V‖^2 ≤ 1-‖z‖^2+4*(a+b+v) := by
  have near : V-z=a • x+b • y+(f-1) • z+r := by rw [mix];module
  have ns (d:ℝ) (w:E) (wn : ‖w‖≤1) : ‖d • w‖≤|d| := by
    rw [norm_smul,Real.norm_eq_abs]
    simpa using mul_le_mul_of_nonneg_left wn (abs_nonneg d)
  have left:=ns a x xu
  have right:=ns b y yu
  have mid:=ns (f-1) z zu
  rw [abs_of_nonneg an] at left
  rw [abs_of_nonneg bn] at right
  rw [abs_of_nonpos (sub_nonpos.mpr fn)] at mid
  have diff:=norm_add_le (a • x+b • y+(f-1) • z) r
  have dif2:=norm_add_le (a • x+b • y) ((f-1) • z)
  have dif3:=norm_add_le (a • x) (b • y)
  have gap:=norm_sub_norm_le z V
  rw [norm_sub_rev z V,near] at gap
  have cost : ‖z‖-‖V‖≤2*(a+b+v) := by linarith only [gap,diff,dif2,dif3,left,right,mid,cold,sum]
  have vn : 0≤v := (norm_nonneg _).trans cold
  have am : 0≤2*(a+b+v) := by linarith only [an,bn,vn]
  nlinarith only [mul_le_mul_of_nonneg_right cost (add_nonneg (norm_nonneg z) (norm_nonneg V)),
    mul_le_mul_of_nonneg_left (add_le_add zu vu) am]

end LongTails.Proofs.SeparableLogisticFourthMixture
