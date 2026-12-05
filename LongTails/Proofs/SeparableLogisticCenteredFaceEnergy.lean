import LongTails.Proofs.SeparableLogisticCenteredFourWork
import LongTails.Proofs.SeparableLogisticFirstFaceTail

namespace LongTails.Proofs.SeparableLogisticCenteredFaceEnergy

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma fee {n:ℕ} (x : Fin n → E) (u:E) {i j : Fin n} (ij : i≠j) {g:ℝ} (gp : 0≤g) (gs : 1/5≤g^2)
    (hu : ‖u‖=1) (hx : ∀ k,‖x k‖≤1) (sep : ∀ k,g≤⟪u,x k⟫) (weak : ⟪x i,x j⟫≤1/65536)
    (q : Fin n → ℝ) (qn : ∀ k,0≤q k) (qu : ∀ k,q k≤1) :
    let d:=∑ k,q k • x k
    ‖d‖^2-⟪d,x i+x j⟫≤((n:ℝ)-6/5)*(∑ k,q k) := by
  intro d
  let A:=(Finset.univ.erase i).erase j
  let m:=∑ k∈A,q k
  let v:=∑ k∈A,q k • x k
  obtain ⟨_,card,split⟩:=SeparableLogisticFirstFaceTail.separate ij
  change A.card+2=n at card
  have cc : (A.card:ℝ)+2=n := by exact_mod_cast card
  have pp k:=SeparableLogisticCenteredFourWork.prices (x i) (x j) (x k) u gp gs hu (hx i) (hx j) (hx k) (sep i) (sep j) (sep k) weak
  have mn : 0≤m:=Finset.sum_nonneg (fun k _=>qn k)
  have mu : m≤(A.card:ℝ) := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using Finset.sum_le_sum (s:=A) (fun k _=>qu k)
  have vn : ‖v‖≤m := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _=>by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (qn k)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx k) (qn k)))
  have dot z : ⟪v,z⟫=∑ k∈A,q k*⟪x k,z⟫ := by simp only [v,sum_inner,real_inner_smul_left]
  have lower z (h:ℝ) (p:∀ k,h≤⟪x k,z⟫) : m*h≤⟪v,z⟫ := by
    rw [dot];unfold m;rw [Finset.sum_mul];exact Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (p k) (qn k))
  have upper z (h:ℝ) (p:∀ k,⟪x k,z⟫≤h) : ⟪v,z⟫≤m*h := by
    rw [dot];unfold m;rw [Finset.sum_mul];exact Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (p k) (qn k))
  have h:=SeparableLogisticCenteredFourWork.work (x i) (x j) v (qn i) (qn j) (qu i) (qu j) mn mu vn (pp i).1
    (by linarith only [lower _ _ (fun k=>(pp k).2.1)])
    (by linarith only [upper _ _ (fun k=>(pp k).2.2.1)])
    (abs_le.mpr ⟨by linarith only [lower _ _ (fun k=>(abs_le.mp (pp k).2.2.2).1)],
      by linarith only [upper _ _ (fun k=>(abs_le.mp (pp k).2.2.2).2)]⟩)
  have eq : (A.card:ℝ)+4/5=(n:ℝ)-6/5 := by linarith only [cc]
  dsimp only at h
  rw [eq] at h
  have qm : (∑ k,q k)=q i+q j+m := split q
  have dv : d=q i • x i+q j • x j+v := (SeparableLogisticFirstFaceTail.separate ij).2.2 (fun k=>q k • x k)
  rw [dv,qm]
  exact h

lemma bound {n:ℕ} (x : Fin n → E) (u:E) {i j : Fin n} (ij : i≠j) {g B m:ℝ} (gp : 0≤g) (gs : 1/5≤g^2)
    (hu : ‖u‖=1) (hx : ∀ k,‖x k‖≤1) (sep : ∀ k,g≤⟪u,x k⟫) (weak : ⟪x i,x j⟫≤1/65536)
    (bp:0<B) (heat:2*10^6*(n:ℝ)≤B*m) {t:ℕ} (ht:1≤t) (mass:∀ s,1≤s → s<t → m≤∑ k,weight x B s k) :
    let v:=(1/2:ℝ) • (x i+x j)
    ‖point x B t-v‖^2≤(((n:ℝ)-2)/2)^2+((n:ℝ)-6/5+1/10^6)*(total x B t-n/2) := by
  intro v
  induction t,ht using Nat.le_induction with
  | base =>
    let A:=(Finset.univ.erase i).erase j
    obtain ⟨_,card,split⟩:=SeparableLogisticFirstFaceTail.separate ij
    have cc : (A.card:ℝ)+2=n := by exact_mod_cast card
    have first k : coeff x B 1 k=1/2 := by simp [coeff,weight,point]
    have eq : point x B 1-v=∑ k∈A,(1/2:ℝ) • x k := by
      rw [point_eq,split];simp_rw [first];dsimp only [v];rw [smul_add];abel
    have b:= (norm_sum_le A (fun k=>(1/2:ℝ) • x k)).trans (Finset.sum_le_sum (s:=A) fun k _=> show ‖(1/2:ℝ) • x k‖≤1/2 by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)];linarith only [hx k])
    rw [Finset.sum_const,nsmul_eq_mul,eq,SeparableLogisticFirstFaceEnergy.initial,Fintype.card_fin] at *
    simpa only [sub_self,mul_zero,add_zero] using pow_le_pow_left₀ (norm_nonneg _) (b.trans_eq (by linarith only [cc] : (A.card:ℝ)*(1/2)=((n:ℝ)-2)/2)) 2
  | succ t ht ih =>
    let q:=weight x B t
    let d:=∑ k,q k • x k
    let M:=∑ k,q k
    have charge:=fee x u ij gp gs hu hx sep weak q (fun _=>Real.sigmoid_nonneg _) (fun _=>Real.sigmoid_le_one _)
    change ‖d‖^2-⟪d,x i+x j⟫≤((n:ℝ)-6/5)*M at charge
    have each k : B*(q k*⟪point x B t,x k⟫)≤1 := by
      have h:=SeparableLogisticIntervalEnergy.shifted_work (B*⟪point x B t,x k⟫) 0
      simp only [sub_zero,neg_zero,Real.exp_zero] at h
      change (B*⟪point x B t,x k⟫)*q k≤1 at h
      linarith only [h]
    have dot:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>each k)
    rw [←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at dot
    have hdot : B*⟪point x B t,d⟫≤n := by simpa only [d,inner_sum,real_inner_smul_right] using dot
    have mv:=mass t ht (Nat.lt_succ_self _)
    change m≤M at mv
    have thermal : 2*⟪point x B t,d⟫≤M/10^6 := by
      apply (mul_le_mul_iff_left₀ bp).mp
      nlinarith only [hdot,heat,mul_le_mul_of_nonneg_right mv bp.le]
    have step : point x B (t+1)-v=(point x B t-v)+d := by change point x B t+d-v=_;abel
    have prev:=ih (fun s h hs=>mass s h (by omega))
    rw [step,norm_add_sq_real,inner_sub_left,total_succ]
    have id : 2*⟪v,d⟫=⟪d,x i+x j⟫ := by dsimp only [v];rw [real_inner_smul_left,real_inner_comm d];ring
    change _≤_+_*(_+M-_)
    nlinarith only [prev,thermal,charge,id]

end LongTails.Proofs.SeparableLogisticCenteredFaceEnergy
