import LongTails.Proofs.SeparableLogisticFifthGeometry
import LongTails.Proofs.SeparableLogisticFourthInterval

namespace LongTails.Proofs.SeparableLogisticFifthPath

open SeparableLogisticTrajectory SeparableLogisticFifthGeometry
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma segment {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (u : E) {g B : ℝ}
    (sep : ∀ i,g≤⟪u,x i⟫) {s t : ℕ} (st : s≤t) (gain : 0<total x B t-total x B s) :
    let A:=total x B t-total x B s
    let a:=fun i=>(coeff x B t i-coeff x B s i)/A
    let V:=A⁻¹ • (point x B t-point x B s)
    (∀ i,0≤a i) ∧ V=∑ i,a i • x i ∧ (∑ i,a i)=1 ∧ ‖V‖≤1 ∧ g≤⟪u,V⟫ ∧
      A • V=point x B t-point x B s := by
  intro A a V
  have nn i:=sub_nonneg.mpr (coeff_mono x B i st)
  have path:=point_interval x B s t
  have eq : ∑ i,(coeff x B t i-coeff x B s i) • x i=point x B t-point x B s := by rw [←path];abel
  exact ⟨fun i=>div_nonneg (nn i) gain.le,SeparableLogisticFourthInterval.scaled x hx u sep
    (fun i=>coeff x B t i-coeff x B s i) nn gain (Finset.sum_sub_distrib _ _) _ eq⟩

lemma work {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {B m S e : ℝ} {s t T : ℕ}
    (bp : 0<B) (mp : 0<m) (en : 0≤e) (st : s≤t) (last : t≤T) (W V : E)
    (wv : S • W=point x B s) (vunit : ‖V‖≤1)
    (ledger : 2*(n:ℝ)*T/B≤e*m^2) :
    let A:=total x B t-total x B s
    A • V=point x B t-point x B s → m≤A → 2*A≤S →
    2*⟪W,V⟫≤(1-‖V‖^2)/2+e ∧ 2*⟪point x B s,V⟫≤A*(1-‖V‖^2+e) := by
  intro A move floor grow
  have ap:=mp.trans_le floor
  have sp : 0<S := by linarith only [ap,grow]
  have energy:=SeparableLogisticReferenceWork.interval x bp hx st last
  change 2*⟪point x B s,point x B t-point x B s⟫+‖point x B t-point x B s‖^2≤A^2+_ at energy
  rw [←move,←wv,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ap,Fintype.card_fin] at energy
  have deficit : 0≤1-‖V‖^2 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) vunit 2]
  have cap:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ mp.le floor 2) en
  have raw : 2*S*⟪W,V⟫≤A*(1-‖V‖^2+e) := by
    apply (mul_le_mul_iff_right₀ ap).mp
    nlinarith only [energy,ledger,cap]
  refine ⟨?_,by rw [←wv,real_inner_smul_left];linarith only [raw]⟩
  apply (mul_le_mul_iff_right₀ sp).mp
  nlinarith only [raw,mul_le_mul_of_nonneg_right grow deficit,mul_le_mul_of_nonneg_right (show A≤S by linarith only [grow,ap]) en]

lemma build {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (u : E) {g B θ m e κ : ℝ}
    (sep : ∀ i,g≤⟪u,x i⟫) (bp : 0<B) (tp : 0<θ) (mp : 0<m) (en : 0≤e)
    (kp : 0<κ) (ku : κ≤1) (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    (thermal : 2/(B*θ)+(n:ℝ)*θ≤e*m) {s t v T : ℕ} (st : s≤t) (tv : t≤v) (last : v≤T)
    (ledger : 2*(n:ℝ)*T/B≤e*m^2) (fs : ∀ i,0≤⟪point x B s,x i⟫)
    (ft : ∀ i,0≤⟪point x B t,x i⟫) (fv : ∀ i,0≤⟪point x B v,x i⟫)
    (mv : m≤∑ i,weight x B v i) (mn : m≤∑ i,weight x B (v+1) i) :
    let S:=total x B s
    let A:=total x B t-S
    let D:=total x B v-total x B t
    m≤A → m≤D → 2*A≤S → 2*D≤A → 2*(∑ i,weight x B v i)≤D →
    ∃ F : Frame x e κ, S • F.W=point x B s ∧ A • F.V=point x B t-point x B s ∧
      D • F.Z=point x B v-point x B t ∧ F.h=S/A ∧
      (∀ i,F.a i=(coeff x B t i-coeff x B s i)/A) ∧ (∀ i,F.b i=(coeff x B v i-coeff x B t i)/D) ∧
      ‖F.W‖≤1 ∧ ‖F.V‖≤1 ∧ ‖F.Z‖≤1 ∧ g≤⟪u,F.W⟫ ∧ g≤⟪u,F.V⟫ ∧ g≤⟪u,F.Z⟫ ∧
      2*⟪point x B s,F.V⟫≤A*(1-‖F.V‖^2+e) := by
  intro S A D af df as da light
  have ap:=mp.trans_le af
  have dp:=mp.trans_le df
  have sp : 0<S := by linarith only [as,ap]
  let W:=S⁻¹ • point x B s
  let V:=A⁻¹ • (point x B t-point x B s)
  let Z:=D⁻¹ • (point x B v-point x B t)
  let h:=S/A
  let k:=A/D
  obtain ⟨_,_,wu,ws,wvec⟩:=SeparableLogisticFourthInterval.scaled x hx u sep (coeff x B s)
    (coeff_nonneg x B s) sp rfl _ (point_eq x B s).symm
  change S • W=point x B s at wvec
  obtain ⟨an,av,asum,vu,vs,vvec⟩:=segment x hx u sep st ap
  obtain ⟨bn,bv,bsum,zu,zs,zvec⟩:=segment x hx u sep tv dp
  change A • V=point x B t-point x B s at vvec
  change D • Z=point x B v-point x B t at zvec
  have pvec : A • (h • W+V)=point x B t := by
    rw [smul_add,smul_smul,show A*h=S by dsimp only [h];field_simp,wvec,vvec];abel
  have qvec : D • (k • (h • W+V)+Z)=point x B v := by
    rw [smul_add,smul_smul,show D*k=A by dsimp only [k];field_simp,pvec,zvec];abel
  obtain ⟨one,raw⟩:=work x hx bp mp en st (tv.trans last) W V wvec vu ledger vvec af as
  obtain ⟨two,_⟩:=work x hx bp mp en tv last (h • W+V) Z pvec zu ledger zvec df da
  obtain ⟨i,j,weak,xlo,ylo⟩:=SeparableLogisticFourthContact.scores x hx bp tp mp kp ku v size coal fv mv mn
  let β:=max 0 (-⟪x i,x j⟫)
  have cost:=mul_le_mul_of_nonneg_left light (show 0≤β from le_max_left _ _)
  have joint : ⟪k • (h • W+V)+Z,x i+x j⟫≤e+β/2 := by
    apply (mul_le_mul_iff_right₀ dp).mp
    have bill : D*⟪k • (h • W+V)+Z,x i+x j⟫=⟪point x B v,x i⟫+⟪point x B v,x j⟫ := by rw [←real_inner_smul_left,qvec,inner_add_right]
    change _≤1/(B*θ)+n*θ+β*(∑ a,weight x B v a) at ylo
    rw [show 2/(B*θ)=1/(B*θ)+1/(B*θ) by ring] at thermal
    nlinarith only [xlo,ylo,bill,cost,thermal,mul_le_mul_of_nonneg_left df en]
  have feasible (U : E) (H : ℝ) (hp : 0<H) (w : ℕ) (eq : H • U=point x B w)
      (raw : ∀ i,0≤⟪point x B w,x i⟫) (i : Fin n) : 0≤⟪U,x i⟫ := by
    have a:=raw i
    rw [←eq,real_inner_smul_left] at a
    exact nonneg_of_mul_nonneg_right a hp
  let F : Frame x e κ := ⟨W,V,Z,h,k,i,j,_,_,(le_div_iff₀ ap).mpr as,(le_div_iff₀ dp).mpr da,
    an,bn,asum,bsum,av,bv,feasible W S sp s wvec fs,feasible _ A ap t pvec ft,feasible _ D dp v qvec fv,one,two,joint,weak.le⟩
  exact ⟨F,wvec,vvec,zvec,rfl,fun _=>rfl,fun _=>rfl,wu,vu,zu,ws,vs,zs,raw⟩

end LongTails.Proofs.SeparableLogisticFifthPath
