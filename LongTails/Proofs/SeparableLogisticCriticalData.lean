import LongTails.Proofs.SeparableLogisticCornerData
import LongTails.Proofs.SeparableLogisticTriple

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalData

open SeparableLogisticTrajectory SeparableLogisticTriple SeparableLogisticCornerData
open SeparableLogisticCornerGeometry SeparableLogisticCornerBoxes SeparableLogisticCornerBounds

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma setup (x : ι → E) {i j k : ι} (C : Triple i j k) (t : ℕ) (ht : 1≤t) {B θ f : ℝ}
    (hB : 0<B) (hθ : 0<θ) (he : 1/(B*θ)≤(tol:ℝ)) (hh : (t:ℝ)*θ≤(tol:ℝ))
    (hx : ∀ l,‖x l‖≤1) (hi : 0≤score x B t i ∧ score x B t i≤2*f)
    (hj : 0≤score x B t j ∧ score x B t j≤2*f) :
    let q := coeff x B t k
    let a := coeff x B t i/q
    let b := coeff x B t j/q
    1/2≤q ∧ 1/2≤q*a ∧ 1/2≤q*b ∧
    (0≤⟪x k+a • x i+b • x j,x i⟫ ∧ ⟪x k+a • x i+b • x j,x i⟫≤4*f) ∧
    (0≤⟪x k+a • x i+b • x j,x j⟫ ∧ ⟪x k+a • x i+b • x j,x j⟫≤4*f) ∧
    q*⟪x k+a • x i+b • x j,x k⟫≤‖x k‖^2+2*tol+q*a*max 0 ⟪x k,x i⟫+q*b*max 0 ⟪x k,x j⟫ := by
  let q := coeff x B t k
  let a := coeff x B t i/q
  let b := coeff x B t j/q
  let W := x k+a • x i+b • x j
  have hq : 1/2≤q := initial_weight x B t ht k
  have hp : 0<q := by linarith
  have ea : q*a=coeff x B t i := by dsimp only [a]; field_simp
  have eb : q*b=coeff x B t j := by dsimp only [b]; field_simp
  have e (l) : score x B t l=q*⟪W,x l⟫ := by
    dsimp only [score,W]
    rw [C.form]
    simp only [inner_add_left,real_inner_smul_left]
    rw [←ea,←eb]; dsimp only [q]; ring
  have hv (l) (h : 0≤score x B t l ∧ score x B t l≤2*f) : 0≤⟪W,x l⟫ ∧ ⟪W,x l⟫≤4*f := by
    rw [e] at h
    have off := nonneg_of_mul_nonneg_right h.1 hp
    exact ⟨off,by nlinarith only [h.2,mul_le_mul_of_nonneg_right hq off]⟩
  refine ⟨hq,(initial_weight x B t ht i).trans_eq ea.symm,(initial_weight x B t ht j).trans_eq eb.symm,hv i hi,hv j hj,?_⟩
  have h := SeparableLogisticLastTouch.overshoot x k hB hθ (hx k) t
  rw [C.partialSum] at h
  change score x B t k≤_ at h
  change q*⟪W,x k⟫≤_
  rw [←e,show ⟪x k,x i⟫=⟪x i,x k⟫ from real_inner_comm _ _,show ⟪x k,x j⟫=⟪x j,x k⟫ from real_inner_comm _ _]
  change score x B t k≤‖x k‖^2+2*tol+q*a*_+q*b*_
  rw [ea,eb]
  linarith only [h,he,hh]

lemma cone {p : LongTails.Setups.SeparableLogisticLossGD.Params}
    (D : LongTails.Setups.SeparableLogisticLossGD.Instance p) (hR : 0<p.R) (hγ : 0<p.γ)
    {i j k : Fin p.n} (C : Triple i j k) :
    let x := SeparableLogisticCriticalGeometry.row D.val
    Cone (x i) (x j) (x k) ((p.R/p.γ)^2) := by
  intro x u v w hu hv hw
  let f := fun l => if l=i then u else if l=j then v else w
  have hi : f i=u := by simp [f]
  have hj : f j=v := by simp [f,Ne.symm C.ij]
  have hk : f k=w := by simp [f,Ne.symm C.ik,Ne.symm C.jk]
  have s : ∑ l,f l=u+v+w := by rw [C.sum,hi,hj,hk]
  have hf (l) : 0≤f l := by dsimp only [f]; split <;> first | assumption | split <;> assumption
  by_cases hh : 0<u+v+w
  · have h := SeparableLogisticCriticalGeometry.cone_margin D hR f hf (s ▸ hh)
    rw [s,C.sum] at h
    simp only [hi,hj,hk] at h
    have H := pow_le_pow_left₀ (mul_nonneg hh.le (div_pos hγ hR).le) h 2
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hγ)]
    rw [mul_pow,div_pow,mul_div_assoc',div_le_iff₀ (sq_pos_of_pos hR)] at H
    linarith only [H]
  · have hz : u+v+w=0 := by linarith
    rw [hz,zero_pow (by decide : 2≠0)]; positivity

end LongTails.Proofs.SeparableLogisticCriticalData
