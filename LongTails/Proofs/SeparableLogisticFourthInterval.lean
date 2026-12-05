import LongTails.Proofs.SeparableLogisticFourthContact
import LongTails.Proofs.SeparableLogisticFirstFaceEnergy

namespace LongTails.Proofs.SeparableLogisticFourthInterval

open SeparableLogisticTrajectory SeparableLogisticFirstFaceEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma scaled {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) (u : E) {g : ℝ} (sep : ∀ k,g≤⟪u,x k⟫)
    (q : Fin n → ℝ) (qn : ∀ k,0≤q k) {S : ℝ} (sp : 0<S) (ss : ∑ k,q k=S) (w : E) (sw : ∑ k,q k • x k=w) :
    let W:=S⁻¹ • w
    let z:=fun k=>q k/S
    W=(∑ k,z k • x k) ∧ (∑ k,z k)=1 ∧ ‖W‖≤1 ∧ g≤⟪u,W⟫ ∧ S • W=w := by
  intro W z
  have zn k : 0≤z k := div_nonneg (qn k) sp.le
  have one : (∑ k,z k)=1 := by dsimp only [z];rw [←Finset.sum_div,ss,div_self sp.ne']
  have eq : W=(∑ k,z k • x k) := by
    dsimp only [W,z];rw [←sw,Finset.smul_sum];simp only [smul_smul,div_eq_inv_mul]
  refine ⟨eq,one,?_,?_,by dsimp only [W];rw [smul_smul,mul_inv_cancel₀ sp.ne',one_smul]⟩
  · rw [eq]
    apply (norm_sum_le _ _).trans
    rw [←one]
    apply Finset.sum_le_sum
    intro k _
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zn k),mul_one] using
      (show ‖z k • x k‖≤z k*1 from by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (zn k)]; exact mul_le_mul_of_nonneg_left (hx k) (zn k))
  · rw [eq,inner_sum]
    simp only [real_inner_smul_right]
    calc
      _=(∑ k,z k)*g := by rw [one,one_mul]
      _≤_ := by rw [Finset.sum_mul];exact Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (sep k) (zn k)

lemma growth {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) (u : E) (hu : ‖u‖=1)
    {g c B θ κ e m : ℝ} (gp : 0<g) (cp : 0<c) (cg : c*g^2=1) (sep : ∀ k,g≤⟪u,x k⟫)
    (large : (10:ℝ)^6≤n) (range : (n:ℝ)*(c-4)≤11/2) (cu : c≤5) (bp : 0<B) (tp : 0<θ)
    (mp : 0<m) (kp : 0<κ) (ku : κ≤1/8) (en : 0≤e) (thermal : (n:ℝ)*(3*e+2*κ)≤1/10)
    (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    (wake : 2/(B*θ)+(n:ℝ)*θ≤e*m) (heat : 2*(n:ℝ)≤B*m)
    {s t T : ℕ} (start : 1≤s) (st : s≤t) (endT : t+1<T) (ledger : 2*(n:ℝ)*(T:ℝ)/B≤e*m^2)
    (mass : ∀ v<T,m≤∑ k,weight x B v k) (fs : ∀ k,0≤⟪point x B s,x k⟫) (ft : ∀ k,0≤⟪point x B t,x k⟫)
    (amount : m≤total x B t-total x B s) (slow : 2*(total x B t-total x B s)≤total x B s) :
    total x B t-total x B s<2*(∑ k,weight x B t k) := by
  let S:=total x B s
  let A:=total x B t-S
  let W:=S⁻¹ • point x B s
  let v:=point x B t-point x B s
  let V:=A⁻¹ • v
  let q:=coeff x B s
  let z:=fun k=>coeff x B t k-q k
  let M:=∑ k,weight x B t k
  change m≤A at amount
  change 2*A≤S at slow
  have ap : 0<A := mp.trans_le amount
  have sp : 0<S := by linarith only [slow,ap]
  have qa k : 1/2≤q k := SeparableLogisticTriple.initial_weight x B s start k
  have zn k : 0≤z k := sub_nonneg.mpr (coeff_mono x B k st)
  have sumz : (∑ k,z k)=A := Finset.sum_sub_distrib _ _
  have vz : (∑ k,z k • x k)=v := by
    have rel:=point_interval x B s t
    change point x B s+(∑ k,z k • x k)=point x B t at rel
    dsimp only [v];rw [←rel];abel
  obtain ⟨_,_,wu,sepW,vecW⟩:=scaled x hx u sep q (coeff_nonneg x B s) sp rfl _ (point_eq x B s).symm
  obtain ⟨mix,zt,vu,sepV,vecV⟩:=scaled x hx u sep z zn ap sumz v vz
  change S • W=point x B s at vecW
  change A • V=v at vecV
  have work:=SeparableLogisticReferenceWork.interval x bp hx st (show t≤T by omega)
  dsimp only at work
  change 2*⟪point x B s,v⟫+‖v‖^2≤A^2+_ at work
  rw [←vecW,←vecV,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ap] at work
  rw [Fintype.card_fin] at work
  have m2 : m^2≤S*A := by
    have l : m≤S := by linarith only [amount,slow,ap]
    simpa only [sq] using mul_le_mul l amount mp.le sp.le
  have work' : 2*⟪W,V⟫≤(A/S)*(1-‖V‖^2)+e := by
    apply (mul_le_mul_iff_right₀ (mul_pos sp ap)).mp
    have norm : (S*A)*((A/S)*(1-‖V‖^2)+e)=A^2*(1-‖V‖^2)+e*(S*A) := by field_simp
    rw [norm];nlinarith only [work,ledger,mul_le_mul_of_nonneg_left m2 en]
  have fb k : 0≤⟪W,x k⟫ := by dsimp only [W];rw [real_inner_smul_left];exact mul_nonneg (inv_pos.mpr sp).le (fs k)
  have score k : A*((S/A)*⟪W,x k⟫+⟪V,x k⟫)=⟪point x B t,x k⟫ := by
    have path : point x B t=S • W+A • V := by rw [vecW,vecV];dsimp only [v];abel
    calc
      _=S*⟪W,x k⟫+A*⟪V,x k⟫ := by field_simp
      _=⟪S • W+A • V,x k⟫ := by simp only [inner_add_left,real_inner_smul_left]
      _=_ := congrArg (fun v:E=>⟪v,x k⟫) path.symm
  have initial:=initial x B
  rw [Fintype.card_fin] at initial
  have init : (n:ℝ)/2≤S := initial ▸ total_mono x B start
  have past:=energy x bp hx (by simpa using heat) start (fun s _ st=>mass _ (by omega))
  rw [Fintype.card_fin,←vecW,norm_smul,Real.norm_eq_abs,abs_of_pos sp] at past
  by_contra! no
  change 2*M≤A at no
  obtain ⟨i,j,weak,ci,cj⟩:=SeparableLogisticFourthContact.scores x hx bp tp mp kp (by linarith only [ku])
    t size coal ft (mass t (by omega)) (mass _ endT)
  have ij : i≠j := by
    rintro rfl
    have norm:=real_inner_le_norm u (x i)
    rw [hu,one_mul] at norm
    rw [real_inner_self_eq_norm_sq] at weak
    nlinarith only [cg,mul_le_mul_of_nonneg_right cu (sq_nonneg g),pow_le_pow_left₀ gp.le ((sep i).trans norm) 2,weak,ku]
  let b:=max 0 (-⟪x i,x j⟫)
  change _≤1/(B*θ)+n*θ+b*M at cj
  have bn : 0≤b:=le_max_left _ _
  have eb:=mul_le_mul_of_nonneg_left amount en
  have fee :=mul_le_mul_of_nonneg_left no bn
  have none : 0≤(n:ℝ)*θ := by positivity
  have pos : 0≤1/(B*θ) := by positivity
  have wake' : 1/(B*θ)+1/(B*θ)+(n:ℝ)*θ≤e*m := by rwa [←show 2/(B*θ)=1/(B*θ)+1/(B*θ) by ring]
  have rawI : ⟪point x B t,x i⟫≤A*e := by linarith only [ci,wake',eb,none,pos]
  have rawJ : ⟪point x B t,x j⟫≤A*(e+b/2) := by nlinarith only [cj,wake',eb,fee,pos]
  have rawSum : ⟪point x B t,x i⟫+⟪point x B t,x j⟫≤A*(e+b/2) := by
    nlinarith only [ci,cj,wake',eb,fee]
  have joint : (S/A)*(⟪W,x i⟫+⟪W,x j⟫)+(⟪V,x i⟫+⟪V,x j⟫)≤e+b/2 := by
    apply (mul_le_mul_iff_right₀ ap).mp
    calc
      _=A*((S/A)*⟪W,x i⟫+⟪V,x i⟫)+A*((S/A)*⟪W,x j⟫+⟪V,x j⟫) := by ring
      _≤_ := by rw [score,score];exact rawSum
  apply SeparableLogisticFourthExposure.exclude x hx q (fun k=>z k/A) qa (fun k=>div_nonneg (zn k) ap.le)
    zt u W V hu wu vu mix rfl ((point_eq x B s).symm.trans vecW.symm) large init cp cg gp range thermal kp.le
    sep sepW sepV fb ((div_le_iff₀ sp).mpr (by linarith only [slow])) ((le_div_iff₀ ap).mpr slow)
    work' past ij weak.le _ _ joint
  · exact (mul_le_mul_iff_right₀ ap).mp ((score i).le.trans rawI)
  · exact (mul_le_mul_iff_right₀ ap).mp ((score j).le.trans rawJ)

end LongTails.Proofs.SeparableLogisticFourthInterval
