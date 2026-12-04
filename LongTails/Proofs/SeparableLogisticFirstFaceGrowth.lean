import LongTails.Proofs.SeparableLogisticFirstFaceLedger

namespace LongTails.Proofs.SeparableLogisticFirstFaceGrowth

open SeparableLogisticTrajectory SeparableLogisticFirstFaceLedger
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma read {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) {i j : Fin n} (ij : i≠j)
    {b B θ e m : ℝ} (hB : 0<B) (hp : 0<θ) (hn : 0≤b) (ratio : b≤e)
    (ep : 0<e) (eu : e≤1/64) (hm : 0<m) (hot : θ≤m/4)
    (cross : -b≤⟪x j,x i⟫) (self : ∀ k,1/4≤‖x k‖^2)
    (heat : 1/(B*θ)≤e*m) (ghost : (n:ℝ)*θ≤e*m)
    {v s t : ℕ} (vs : v≤s) (st : s<t) (dt : (n:ℝ)*((t:ℝ)*θ)≤e*m)
    (feas0 : ∀ k,0≤⟪point x B v,x k⟫) (feas : ∀ k,0≤⟪point x B s,x k⟫)
    (cold : ∀ k,i≠k → j≠k → ∀ z,v≤z → z≤t → weight x B z k≤θ)
    (mass : m≤∑ k,weight x B s k) (next : m≤∑ k,weight x B (s+1) k) :
    total x B s-total x B v≤64*e*(∑ k,weight x B s k) := by
  let q := fun k=>coeff x B s k-coeff x B v k
  let z := weight x B s
  let w := weight x B (s+1)
  have qn k : 0≤q k := sub_nonneg.mpr (coeff_mono x B k vs)
  have zn k : 0≤z k := Real.sigmoid_nonneg _
  have wn k : 0≤w k := Real.sigmoid_nonneg _
  have qc k (ik : i≠k) (jk : j≠k) : q k≤(t:ℝ)*θ := by
    apply (coeff_interval_le x B θ v s vs k (fun l vl ls=>cold k ik jk l vl (by omega))).trans
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact_mod_cast (show s-v≤t by omega)
  have zc k (ik : i≠k) (jk : j≠k) := cold k ik jk s vs st.le
  have wc k (ik : i≠k) (jk : j≠k) := cold k ik jk (s+1) (by omega) (by omega)
  have symm : -b≤⟪x i,x j⟫ := by rwa [real_inner_comm]
  have qq := batch x q ij hx qn (show 0≤(t:ℝ)*θ by positivity) hn qc (self i) cross
  have qq' := batch x q ij.symm hx qn (show 0≤(t:ℝ)*θ by positivity) hn (fun k jk ik=>qc k ik jk) (self j) symm
  have zz := batch x z ij hx zn hp.le hn zc (self i) cross
  have zz' := batch x z ij.symm hx zn hp.le hn (fun k jk ik=>zc k ik jk) (self j) symm
  have ww := batch x w ij hx wn hp.le hn wc (self i) cross
  have disp : (∑ k,q k • x k)=point x B s-point x B v := by
    simp only [q,sub_smul,Finset.sum_sub_distrib,←point_eq]
  have now : point x B (s+1)=point x B s+∑ k,z k • x k := rfl
  have totalq : (∑ k,q k)=total x B s-total x B v := by simp only [q,Finset.sum_sub_distrib,total]
  have hit := fun (k:Fin n) (h : (∑ z',z z')/4≤z k) =>
    margin_touched x hB hp s k (by linarith only [hot,mass,h] : θ≤z k)
  have nextHit : θ≤w i ∨ θ≤w j := by
    by_contra! miss
    have bound := mul_le_mul_of_nonneg_right eu hm.le
    change m≤∑ k,w k at next
    linarith only [miss.1,miss.2,next,ww.1,ghost,hot,bound,hm]
  rw [←totalq]
  apply price hm mass (ratio.trans eu) ratio ep eu dt heat ghost qq.1 zz.1
    (wi:=⟪point x B s,x i⟫) (wj:=⟪point x B s,x j⟫)
    (ui:=⟪point x B (s+1),x i⟫) (uj:=⟪point x B (s+1),x j⟫)
  · have h := qq.2
    rw [disp,inner_sub_left] at h
    linarith only [h,feas0 i]
  · have h := qq'.2
    rw [disp,inner_sub_left] at h
    linarith only [h,feas0 j]
  · exact ⟨feas i,feas j⟩
  · rw [now,inner_add_left];linarith only [zz.2]
  · rw [now,inner_add_left];linarith only [zz'.2]
  · exact zn i
  · exact zn j
  · exact ⟨hit i,hit j⟩
  · exact nextHit.imp (margin_touched x hB hp _ i) (margin_touched x hB hp _ j)

end LongTails.Proofs.SeparableLogisticFirstFaceGrowth
