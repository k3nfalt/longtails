import LongTails.Proofs.SeparableLogisticFourthPulse
import LongTails.Proofs.SeparableLogisticFourthInterval

namespace LongTails.Proofs.SeparableLogisticFourthPulseGeometry

open SeparableLogisticTrajectory SeparableLogisticFourthInterval
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma dominant {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) (u : E) (hu : ‖u‖=1)
    {g B θ κ e m d : ℝ} (gp : 0≤g) (sep : ∀ k,g≤⟪u,x k⟫) (geom : 4-16*g^2≤d)
    (bp : 0<B) (tp : 0<θ) (mp : 0<m) (kp : 0<κ) (ku : κ≤1) (kd : κ≤d)
    (en : 0≤e) (ed : e≤d) (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    (wake : 2/(B*θ)+(n:ℝ)*θ≤e*m)
    {s t T : ℕ} (st : s≤t) (endT : t+1<T) (ledger : 2*(n:ℝ)*(T:ℝ)/B≤e*m^2)
    (mass : ∀ v<T,m≤∑ k,weight x B v k) (fs : ∀ k,0≤⟪point x B s,x k⟫) (ft : ∀ k,0≤⟪point x B t,x k⟫)
    (amount : m≤total x B t-total x B s) (slow : 2*(total x B t-total x B s)≤total x B s)
    (no : 2*(∑ k,weight x B t k)≤total x B t-total x B s) :
    ∃ j,s≤j ∧ j<t ∧ (1-16*d)*(total x B t-total x B s)≤∑ k,weight x B j k := by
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
  obtain ⟨i,j,weak,ci,cj⟩:=SeparableLogisticFourthContact.scores x hx bp tp mp kp (by linarith only [ku])
    t size coal ft (mass t (by omega)) (mass _ endT)
  let b:=max 0 (-⟪x i,x j⟫)
  change _≤1/(B*θ)+n*θ+b*M at cj
  have bn : 0≤b:=le_max_left _ _
  have eb:=mul_le_mul_of_nonneg_left amount en
  have fee :=mul_le_mul_of_nonneg_left no bn
  have none : 0≤(n:ℝ)*θ := by positivity
  have pos : 0≤1/(B*θ) := by positivity
  have wake' : 1/(B*θ)+1/(B*θ)+(n:ℝ)*θ≤e*m := by rwa [←show 2/(B*θ)=1/(B*θ)+1/(B*θ) by ring]
  have rawSum : ⟪point x B t,x i⟫+⟪point x B t,x j⟫≤A*(e+b/2) := by
    nlinarith only [ci,cj,wake',eb,fee]
  have joint : (S/A)*(⟪W,x i⟫+⟪W,x j⟫)+(⟪V,x i⟫+⟪V,x j⟫)≤e+b/2 := by
    apply (mul_le_mul_iff_right₀ ap).mp
    calc
      _=A*((S/A)*⟪W,x i⟫+⟪V,x i⟫)+A*((S/A)*⟪W,x j⟫+⟪V,x j⟫) := by ring
      _≤_ := by rw [score,score];exact rawSum
  have frame:=SeparableLogisticFourthFrame.energy W V (x i) (x j) u hu gp sepW sepV (sep i) (sep j)
    vu ((div_le_iff₀ sp).mpr (by linarith only [slow])) work' weak.le kp.le joint
  have rg:= (le_div_iff₀ ap).mpr slow
  have posScore:=mul_nonneg (show 0≤S/A-1 by linarith only [rg]) (add_nonneg (fb i) (fb j))
  have norm (z : E) (nz : ‖z‖≤1) : ‖z‖^2≤1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) nz 2
  have rad : 1-12*d≤‖V‖^2 := by
    dsimp only [b] at bn
    linarith only [frame,geom,ed,kd,posScore,norm W wu,norm (x i) (hx i),norm (x j) (hx j),bn]
  have st' : s<t := by
    by_contra! z
    have eq : s=t := by omega
    change m≤total x B t-total x B s at amount
    rw [eq,sub_self] at amount
    linarith only [amount,mp]
  apply SeparableLogisticFourthPulse.concentration x bp hx st' (by omega : t≤T) mp (kp.trans_le kd) amount
    (ledger.trans (mul_le_mul_of_nonneg_right ed (sq_nonneg m))) fs
  change (1-12*d)*A^2≤‖v‖^2
  rw [←vecV,norm_smul,Real.norm_eq_abs,abs_of_pos ap,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_right rad (sq_nonneg A)]

end LongTails.Proofs.SeparableLogisticFourthPulseGeometry
