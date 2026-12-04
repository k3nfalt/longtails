import LongTails.Proofs.SeparableLogisticFirstFaceBootstrap
import LongTails.Proofs.SeparableLogisticFirstFaceHotHistory
import LongTails.Proofs.SeparableLogisticFirstFaceEntranceEnergy
import LongTails.Proofs.SeparableLogisticFirstFaceAngleStrong
import LongTails.Proofs.SeparableLogisticModerateFaceFreeze

open scoped RealInnerProductSpace
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory

namespace LogisticUniformModerateFaceHistory

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma history (x : Fin n→E) (hx : ∀ i,‖x i‖≤1) (u : E) (hu : ‖u‖=1)
    {g c B θ m κ : ℝ} (gp : 0<g) (scale : c*g^2=1) (sep : ∀ i,g≤⟪u,x i⟫) (cp : 3≤c)
    (cu : c≤16/5) (n₀ : (14:ℝ)≤n) (price : n*(c-(2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)))≤1/100)
    (bp : 0<B) (tp : 0<θ) (heat : 200*n≤B*m) (window : 1/(B*θ)≤1/2048)
    (tiny : n*θ≤1/100) (kp : 0≤κ) (nu : n*κ≤1/1000)
    {t : ℕ} (ht : 1≤t) (dose : ∀ s,1≤s → s<t → m≤∑ i,weight x B s i)
    {i j : Fin n} (ij : i≠j) (weak : ⟪x i,x j⟫≤κ)
    (ci : ⟪point x B t,x i⟫≤1/1024) (cj : ⟪point x B t,x j⟫≤1/1024) :
    21≤n ∧ coeff x B t i+coeff x B t j≤2 ∧
    ∀ k,i≠k → j≠k → (∀ s,1≤s → s≤t → weight x B s k≤θ) ∧ coeff x B t k≤1/2+(t:ℝ)*θ := by
  let w:=point x B t
  let S:=total x B t
  let D:=S-(n:ℝ)/2
  let a:=Real.sqrt (max (83/100) (1-403/(100*(n:ℝ))))
  let A:=1/(c-2)
  have np : 0<(n:ℝ) := by linarith
  have cp' : 0<c := by linarith
  have start:=SeparableLogisticFirstFaceEnergy.initial x B
  rw [Fintype.card_fin] at start
  have hp : (n:ℝ)/2≤S := start ▸ total_mono x B ht
  have dp : 0≤D := sub_nonneg.mpr hp
  have sp : 0<S := by linarith
  have sm : S=n/2+D := by dsimp only [D];ring
  obtain ⟨al,au,low,cost,A₁,id⟩:=LogisticUniformFaceAngleStrong.scale n₀ cp cu price
  change 91/100≤a at al
  change a≤1 at au
  change n*(1-a^2)≤403/100 at low
  change a^2+1/(100*n)≤A at cost
  change A≤1 at A₁
  change c*A=2*A+1 at id
  have a0 : 0≤a := by linarith
  have ap : 0<A := one_div_pos.mpr (by linarith)
  have sw : g*S≤⟪u,w⟫ := by
    rw [show w=∑ k,coeff x B t k • x k from point_eq x B t]
    change g*(∑ k,coeff x B t k)≤_
    simp only [Finset.mul_sum,inner_sum,real_inner_smul_right]
    exact Finset.sum_le_sum fun k _=>by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (sep k) (coeff_nonneg x B t k)
  have contact : ⟪w,x i+x j⟫≤1/512 := by rw [inner_add_right];linarith only [ci,cj]
  have z := SeparableLogisticFirstFaceRadial.cone (x i) (x j) w u sp.le gp.le
    (mul_nonneg ap.le sp.le) hu (sep i) (sep j) sw
  rw [norm_add_sq_real,norm_smul,Real.norm_of_nonneg (mul_nonneg ap.le sp.le),real_inner_smul_right] at z
  have zip : ‖x i+x j‖^2≤2+2*κ := by
    rw [norm_add_sq_real];nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hx i) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hx j) 2,weak]
  have cone : (S+2*(A*S))^2≤c*(‖w‖^2+(A*S)^2*‖x i+x j‖^2+2*(A*S)/512) := by
    have ub:=mul_le_mul_of_nonneg_left contact (show 0≤2*c*(A*S) by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right z cp'.le,congrArg (fun q:ℝ=>q*(S+2*(A*S))^2) scale,ub]
  have nw:=LogisticUniformFaceAngleStrong.radial np hp cp' a0 ap A₁ id cost kp nu (norm_nonneg w) zip cone
  have wp : 2≤‖w‖ := by nlinarith only [nw,mul_le_mul_of_nonneg_right al sp.le,hp,n₀]
  have ku : κ≤1/1000 := by nlinarith only [nu,mul_le_mul_of_nonneg_right n₀ kp,kp]
  have norm : ‖x i+x j‖≤142/100 := by
    by_contra! away
    nlinarith only [zip,ku,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤142/100) away]
  have entrance := LogisticUniformFaceEntranceEnergy.entrance x hx ij ht norm contact
  have bnd : 1-403/(100*n)≤a^2 := le_sub_iff_add_le.mp (by
    have d:= (le_div_iff₀ np).mpr (by nlinarith only [low] : (1-a^2)*(n:ℝ)≤403/100)
    have eq : (403/100)/(n:ℝ)=403/(100*n) := by field_simp
    linarith only [d,eq])
  have bill (h : ℝ) (cap : ∀ s,1≤s → s<t → (∑ i,weight x B s i)≤h) :=
    LogisticUniformFaceEntranceEnergy.bill np dp a0 bnd sm nw entrance (LogisticUniformFaceEntranceEnergy.trajectory x hx bp heat ht dose cap)
  have all s (_ : 1≤s) (_ : s<t) : (∑ i,weight x B s i)≤n := calc
    _≤∑ _i:Fin n,(1:ℝ) := Finset.sum_le_sum fun i _=>Real.sigmoid_le_one _
    _=_ := by simp
  have b₁:=bill n all
  have du := LogisticUniformFaceBootstrap.first n₀ al dp low (by linear_combination b₁)
  obtain ⟨deficit,move⟩:=LogisticUniformFaceBootstrap.first_support n₀ al au dp sm nw low du
  have nine:=LogisticUniformFaceHotHistory.mass x hx bp tp tiny ht (by linarith only [wp]) deficit move (by linarith only [wp,window])
  have b₂:=bill 9 (fun s hs st=>nine s hs st.le)
  obtain ⟨du₂,ds⟩:=LogisticUniformFaceBootstrap.second n₀ al dp (by
    nlinarith only [b₂,dp])
  obtain ⟨small,large⟩:=LogisticUniformFaceBootstrap.terminal n₀ al au dp sm nw low du₂ ds
  have alt (deficit : S-‖w‖≤96/100) : False := by
    have t0:=SeparableLogisticTriple.initial_weight x B t ht i
    let f:=fun l=>‖w‖-⟪w,x l⟫
    have f0 l : 0≤f l := sub_nonneg.mpr <| (real_inner_le_norm w (x l)).trans ((mul_le_mul_of_nonneg_left (hx l) (norm_nonneg w)).trans_eq (mul_one _))
    have cov : (∑ l,coeff x B t l*⟪w,x l⟫)=‖w‖^2 := by
      rw [←real_inner_self_eq_norm_sq]
      conv_rhs => rhs;rw [show w=∑ l,coeff x B t l • x l from point_eq x B t]
      simp only [inner_sum,real_inner_smul_right]
    have hsum : ∑ l,coeff x B t l*f l=(S-‖w‖)*‖w‖ := by
      simp only [f,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,cov]
      change S*‖w‖-‖w‖^2=_
      ring
    have both:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun l=>coeff x B t l*f l)
      (Finset.subset_univ ({i,j}:Finset (Fin n))) (fun l _ _=>mul_nonneg (coeff_nonneg _ _ _ _) (f0 l))
    simp only [Finset.sum_insert (show i∉({j}:Finset (Fin n)) by simp [ij]),Finset.sum_singleton,hsum] at both
    have ik:=mul_le_mul_of_nonneg_right t0 (f0 i)
    have jk:=mul_le_mul_of_nonneg_right (SeparableLogisticTriple.initial_weight x B t ht j) (f0 j)
    dsimp only [f] at ik jk both
    nlinarith only [wp,ci,cj,ik,jk,both,mul_le_mul_of_nonneg_right deficit (norm_nonneg w)]
  have h18 : 18≤(n:ℝ) := by
    by_contra! away
    have lt18 : n<18 := by exact_mod_cast away
    have nn : n≤17 := by omega
    exact alt (small (by exact_mod_cast nn))
  obtain ⟨def',move'⟩:=large h18
  have h21 : 21≤n := by
    by_contra! away
    have smallN : (n:ℝ)≤20 := by exact_mod_cast (show n≤20 by omega)
    apply alt
    have dsmall := ds h18
    nlinarith only [nw,mul_le_mul_of_nonneg_right al sp.le,sm,dsmall,smallN]
  refine ⟨h21,LongTails.Proofs.SeparableLogisticModerateFaceFreeze.freeze x hx bp tp
    (by linarith only [window]) ht ij (by linarith only [ci]) (by linarith only [cj]) move'
    wp (by linarith only [def'])⟩

end LogisticUniformModerateFaceHistory
