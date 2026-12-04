import LongTails.Proofs.SeparableLogisticCriticalLocal
import LongTails.Proofs.SeparableLogisticCriticalCertificate

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalTriple

open SeparableLogisticTrajectory SeparableLogisticTriple SeparableLogisticCornerData
open SeparableLogisticCornerGeometry SeparableLogisticCornerBoxes SeparableLogisticCornerBounds
open SeparableLogisticCriticalLocal

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma endpoint (x : ι → E) {i j k : ι} (C : Triple i j k) (t : ℕ) (ht : 2≤t)
    {B θ m c δ d f : ℝ} (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (hm' : m≤1/2)
    (hθδ : θ≤δ) (hδ : δ≤(tol:ℝ)) (hδm : δ≤m/10000)
    (he : 1/(B*θ)≤δ) (hround : (t:ℝ)*θ≤δ)
    (hc : 0<c) (hc' : c≤33/4+d) (hd : 0≤d) (hd' : d≤1/1000)
    (hf : 0≤f) (hle : f≤(tol:ℝ)) (hslack : c-33/4≤(tol:ℝ)-f) (hC : Cone (x i) (x j) (x k) c) (hx : ∀ l,‖x l‖≤1)
    (hxy : ⟪x i,x j⟫≤f)
    (hi : 0≤score x B t i ∧ score x B t i≤2*f) (hj : 0≤score x B t j ∧ score x B t j≤2*f)
    (hit : θ≤weight x B t j) (hnext : θ≤weight x B (t+1) i)
    (h₁ : m≤∑ l,weight x B 1 l) (h₂ : m≤∑ l,weight x B 2 l)
    (s₀ : (∑ l,weight x B t l)≤(tol:ℝ)) (s₁ : (∑ l,weight x B (t+1) l)≤(tol:ℝ)) :
    19/20≤‖x i‖^2 ∧ 19/20≤‖x j‖^2 ∧ -(40*(δ+d))≤⟪x i,x j⟫ ∧
    -1≤⟪x k,x i⟫ ∧ -1≤⟪x k,x j⟫ ∧
    (∀ r,r≤2 → weight x B (t+r) k≤θ) ∧ ∀ l,2≤l → l≤t → weight x B l k≤θ := by
  let L : Localized := SeparableLogisticCriticalCertificate.localize
  have cc : ⟪x j,x i⟫=⟪x i,x j⟫ := real_inner_comm _ _
  have swap : Cone (x j) (x i) (x k) c := by
    intro u v w hu hv hw
    simpa only [add_comm v u,add_comm (v • x i) (u • x j)] using hC v u w hv hu hw
  have reg := region L x C t (by omega) hB hθ he hδ (hround.trans hδ) hc (by linarith only [hc',hd']) hf hle hslack hC hx hxy hi hj
  have reg' := region L x C.swap t (by omega) hB hθ he hδ (hround.trans hδ) hc (by linarith only [hc',hd']) hf hle hslack swap hx (cc ▸ hxy) hj hi
  have hif : δ<score x B 1 i := by by_contra! hh; have hh' := (reg false hh).1; contradiction
  have hjf : δ<score x B 1 j := by by_contra! hh; have hh' := (reg' false hh).1; contradiction
  have hkf : score x B 1 k≤δ := by
    by_contra! hh
    have h := h₁
    rw [C.sum] at h
    linarith only [h,cold x hB hθ he 1 i hif,cold x hB hθ he 1 j hjf,cold x hB hθ he 1 k hh,
      hθδ,hδm,hm]
  obtain ⟨_,hl,H⟩ := reg true hkf
  obtain ⟨X,Y,T,_⟩ := hl
  change 19/20≤‖x i‖^2 at X
  change 19/20≤‖x j‖^2 at Y
  change max 0 (-⟪x i,x j⟫)≤1/40 at T
  have lo : -(1/40:ℝ)≤⟪x i,x j⟫ := by linarith only [(le_max_right 0 (-⟪x i,x j⟫)).trans T]
  have hp : 0<coeff x B t k := lt_of_lt_of_le (by norm_num) (initial_weight x B t (by omega) k)
  have ei (l : ι) : coeff x B t l=coeff x B t k*(coeff x B t l/coeff x B t k) := by field_simp [hp.ne']
  obtain ⟨hq,cz,ch⟩ := returns x C t ht hB hθ hm hm' he (hθδ.trans hδm) hδm hround hx H lo (ei i) (ei j) h₁ h₂ s₀ s₁
  have hsm : weight x B t j≤1/100 := by
    have ht := Finset.single_le_sum (fun l _ => show 0≤weight x B t l from Real.sigmoid_nonneg _) (Finset.mem_univ j)
    exact (ht.trans s₀).trans (by norm_num [tol])
  have angle := SeparableLogisticCriticalAngle.angle x C t hB hθ he hθδ (by omega) hx hc' hd hC H X Y lo hkf hq
    hsm (cz 0 (by decide)) hit hnext
  refine ⟨X,Y,angle,?_,?_,cz,ch⟩
  · exact (show (-1:ℝ)≤ -(37/100:ℝ) by norm_num).trans (H.xz.1.trans_eq (real_inner_comm _ _))
  · exact (show (-1:ℝ)≤ -(37/100:ℝ) by norm_num).trans (H.yz.1.trans_eq (real_inner_comm _ _))

lemma impossible (x : ι → E) {i j k : ι} (C : Triple i j k) (t : ℕ) (ht : 2≤t)
    {B θ m c δ : ℝ} (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (hm' : m≤1/2)
    (hθδ : θ≤δ) (hδ : δ≤(tol:ℝ)) (hδm : δ≤m/10000)
    (he : 1/(B*θ)≤δ) (hround : (t:ℝ)*θ≤δ)
    (hc : 0<c) (hc' : c≤33/4) (hC : Cone (x i) (x j) (x k) c) (hx : ∀ l,‖x l‖≤1)
    (hxy : ⟪x i,x j⟫≤(tol:ℝ))
    (hi : 0≤score x B t i ∧ score x B t i≤2*tol) (hj : 0≤score x B t j ∧ score x B t j≤2*tol)
    (hit : θ≤weight x B t j) (hnext : θ≤weight x B (t+1) i)
    (h₁ : m≤∑ l,weight x B 1 l) (h₂ : m≤∑ l,weight x B 2 l)
    (h₀ : m≤∑ l,weight x B t l) (hr : m≤∑ l,weight x B (t+1) l) (hs : m≤∑ l,weight x B (t+2) l)
    (s₀ : (∑ l,weight x B t l)≤(tol:ℝ)) (s₁ : (∑ l,weight x B (t+1) l)≤(tol:ℝ)) : False := by
  obtain ⟨X,Y,angle,ki,kj,cz,_⟩ := endpoint x C t ht hB hθ hm hm' hθδ hδ hδm he hround
    hc (d:=0) (by simpa using hc') le_rfl (by norm_num) (show 0≤(tol:ℝ) by norm_num [tol])
    le_rfl (by linarith only [hc']) hC hx hxy hi hj hit hnext h₁ h₂ s₀ s₁
  rw [add_zero] at angle
  apply hs.not_gt
  exact SeparableLogisticCriticalExit.exit x C t hB hθ hm he hδm (hθδ.trans hδm) (hθ.le.trans hθδ)
    X Y angle ki kj hi.1 hj.1 h₀ hr cz

end LongTails.Proofs.SeparableLogisticCriticalTriple
