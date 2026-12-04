import LongTails.Proofs.SeparableLogisticFourthAngles
import LongTails.Proofs.SeparableLogisticFourthInterval
namespace LongTails.Proofs.SeparableLogisticFourthCriticalInterval

open SeparableLogisticTrajectory SeparableLogisticFirstFaceEnergy SeparableLogisticFourthInterval
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma growth {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) (u : E) (hu : ‖u‖=1)
    {g c B θ κ e m τ : ℝ} (gp : 0<g) (cp : 0<c) (cg : c*g^2=1) (sep : ∀ k,g≤⟪u,x k⟫)
    (large : (10:ℝ)^6≤n) (range : (n:ℝ)*(c-4)≤61/10) (cu : c≤5) (bp : 0<B) (tp : 0<θ)
    (mp : 0<m) (kp : 0<κ) (ku : κ≤1/8) (en : 0≤e) (thermal : (n:ℝ)*(3*e+2*κ)≤1/10)
    (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    (wake : 2/(B*θ)+(n:ℝ)*θ≤e*m) (heat : 2*(n:ℝ)≤B*m)
    {s t T : ℕ} (start : 1≤s) (st : s≤t) (endT : t+1<T) (ledger : 2*(n:ℝ)*(T:ℝ)/B≤e*m^2)
    (tpos : 0<τ) (tu : τ≤1/1000) (mu : m≤1) (tol : (n:ℝ)*e≤τ) (angle : κ≤τ)
    (drift : (n:ℝ)*(T:ℝ)*θ≤m*τ)
    (alternative : 10000*τ≤3+(n:ℝ)^2/(((n:ℝ)-3)^2-3)-c ∨
      (1≤c ∧ ((s+2≤t ∧ 2^20*(max 0 (c-(3+(n:ℝ)^2/(((n:ℝ)-3)^2-3)))+τ)≤m) ∨
        (let δ:=65536*(max 0 (c-(3+(n:ℝ)^2/(((n:ℝ)-3)^2-3)))+τ)
         ∀ G : Finset (Fin n),G.card=3 → total x B t-total x B s≤4 →
         (∀ a∈G,1/2≤‖x a‖^2) → (∀ a∈G,∀ b∈G,a≠b → -δ≤⟪x a,x b⟫) →
         (∀ v,s≤v → v<t → SeparableLogisticCoverage.touch x B θ v⊆G) → False))))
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
  have ti := (mul_le_mul_iff_right₀ ap).mp ((score i).le.trans rawI)
  have tj := (mul_le_mul_iff_right₀ ap).mp ((score j).le.trans rawJ)
  obtain ⟨short,radial,vhigh,sxi,sxj,vxi,vxj,k,ik,jk,active,vk,frozen⟩:=
    SeparableLogisticFourthRigidity.isolate x hx q (fun k=>z k/A) qa (fun k=>div_nonneg (zn k) ap.le)
      zt u W V hu wu vu mix rfl ((point_eq x B s).symm.trans vecW.symm) large init cp cg gp range thermal kp.le
      sep sepW sepV fb ((div_le_iff₀ sp).mpr (by linarith only [slow])) ((le_div_iff₀ ap).mpr slow)
      work' past ij weak.le ti tj joint
  let G:Finset (Fin n):={i,j,k}
  let r:=∑ a∈Gᶜ,(z a/A) • x a
  let tail:=∑ a∈Gᶜ,z a/A
  have np : 1≤(n:ℝ) := by linarith only [large]
  have eu : e≤τ := by nlinarith only [tol,mul_le_mul_of_nonneg_right np en]
  have tiny : 1/(B*θ)≤1 := by nlinarith only [coal,mul_le_mul_of_nonneg_left mu kp.le,ku]
  have atS : ‖point x B s‖=S*‖W‖ := by rw [←vecW,norm_smul,Real.norm_eq_abs,abs_of_pos sp]
  have cool a (ia : i≠a) (ja : j≠a) (ka : k≠a) := SeparableLogisticFourthFreeze.cold x hx bp tp tiny start
    large short slow (by rw [atS];change 99/100*S≤_;nlinarith only [mul_le_mul_of_nonneg_left radial sp.le])
    a (by rw [atS,←vecW,real_inner_smul_left];nlinarith only [mul_le_mul_of_nonneg_left (frozen a ia ja ka) sp.le])
  have cool' v (sv : s≤v) (vt : v<t) a (nt : a∉G) : weight x B v a≤θ := by
    apply cool a _ _ _ v (start.trans sv) vt.le <;> rintro rfl <;> simp [G] at nt
  have card : G.card=3 := by simp [G,ij,ik,jk]
  have au : A≤4 := by
    apply SeparableLogisticFourthDisplacement.short x bp tp.le _ hx st (show t≤T by omega) fs mp _ G card.le cool' amount
    · rw [←show v=point x B t-point x B s by rfl,←vecV,norm_smul,Real.norm_eq_abs,abs_of_pos ap]
      change 99/100*A^2≤_
      nlinarith only [mul_le_mul_of_nonneg_left vhigh (sq_nonneg A),sq_nonneg A]
    · nlinarith only [size,mul_le_mul_of_nonneg_left mu kp.le,ku]
    · nlinarith only [ledger,mul_le_mul_of_nonneg_left (show e*m≤1/4 by nlinarith only [mul_le_mul_of_nonneg_left mu en,eu,tu]) mp.le]
  have timele (a b : ℕ) (hb : b≤T) : ((b-a:ℕ):ℝ)*θ≤(T:ℝ)*θ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show b-a≤T by omega)) tp.le
  have tk a (ia : i≠a) (ja : j≠a) (ka : k≠a) : z a/A≤T*θ/A := by
    apply div_le_div_of_nonneg_right _ ap.le
    exact (coeff_interval_le x B θ s t st a (fun v h h'=>cool a ia ja ka v (start.trans h) h'.le)).trans (timele s t (by omega))
  have drift' : (n:ℝ)*(T*θ/A)≤τ := by
    rw [←mul_div_assoc,div_le_iff₀ ap];nlinarith only [drift,mul_le_mul_of_nonneg_right amount tpos.le]
  obtain ⟨cold,tailCap,vn,split,total',_⟩:=SeparableLogisticFourthMixture.split x hx (fun a=>z a/A)
    (fun a=>div_nonneg (zn a) ap.le) ij ik jk tk (by positivity)
  change ‖r‖≤tail at cold
  change tail≤_ at tailCap
  have small:=tailCap.trans drift'
  rw [zt] at total'
  change 1=z i/A+z j/A+z k/A+tail at total'
  have blend : V=(z i/A) • x i+(z j/A) • x j+(z k/A) • x k+r := mix.trans split
  have zp a : 0≤z a/A := div_nonneg (zn a) ap.le
  have fl:=SeparableLogisticFourthMixture.fraction _ _ _ _ _ (zp i) (zp j) (zp k) total'.symm cold (small.trans tu)
    blend vu (hx k) vxi vxj vhigh
  have rk : 0≤⟪W,r⟫ := by
    simp only [r,inner_sum,real_inner_smul_right]
    exact Finset.sum_nonneg fun a _=>mul_nonneg (zp a) (fb a)
  have vw : (z k/A)*⟪W,x k⟫≤⟪W,V⟫ := by
    rw [blend];simp only [inner_add_right,real_inner_smul_right]
    linarith only [rk,mul_nonneg (zp i) (fb i),mul_nonneg (zp j) (fb j)]
  change S≤51*(n:ℝ)/100 at short
  change g≤⟪u,W⟫ at sepW
  have thermalW : S*e≤τ := by
    nlinarith only [mul_le_mul_of_nonneg_right short en,tol,mul_nonneg (np.trans' zero_le_one) en]
  have rawWork : 2*(z k/A)*⟪point x B s,x k⟫≤A*(1-‖V‖^2)+τ := by
    rw [←vecW,real_inner_smul_left]
    have eq : S*((A/S)*(1-‖V‖^2)+e)=A*(1-‖V‖^2)+S*e := by field_simp
    have h:=mul_le_mul_of_nonneg_left work' sp.le
    rw [eq] at h
    nlinarith only [h,thermalW,mul_le_mul_of_nonneg_left vw sp.le]
  have rawTouch : (⟪point x B s,x i⟫+⟪point x B s,x j⟫)/A+⟪V,x i⟫+⟪V,x j⟫≤τ+b/2 := by
    have wm a : ⟪point x B s,x a⟫=S*⟪W,x a⟫ := by rw [←vecW,real_inner_smul_left]
    rw [wm i,wm j]
    convert joint.trans (show e+b/2≤τ+b/2 by linarith only [eu]) using 1; ring
  let U:=x i+x j+x k
  let D:=3-‖U‖^2
  obtain ⟨kn,shares,tot,dirs⟩:=SeparableLogisticFourthDebit.physical (x i) (x j) (x k) V (point x B s) r (zp i) (zp j)
    fl (by linarith only [total',zp i,zp j,vn]) total'.symm cold small blend (hx i) (hx j) (hx k) vu
    ap au tpos.le (fs i) (fs j) (fs k) sxi sxj (weak.le.trans angle) rawWork rawTouch
  change 0≤D+10*τ at kn
  have credit:=SeparableLogisticFourthSupport.credit _ _ _ (qa i) (qa j) (qa k) active (show 0≤4*(D+10*τ) by positivity)
    (dirs _ (Or.inl rfl)) (dirs _ (Or.inr (Or.inl rfl))) (dirs _ (Or.inr (Or.inr rfl)))
  have pastCold a (ia : i≠a) (ja : j≠a) (ka : k≠a) : q a≤1/2+(T:ℝ)*θ := by
    have fee:=coeff_interval_le x B θ 1 s start a (fun v h h'=>cool a ia ja ka v h (h'.le.trans st))
    rw [show coeff x B 1 a=1/2 by simp [coeff,weight,point]] at fee
    change coeff x B s a≤_
    linarith only [fee,timele 1 s (by omega)]
  have outside:=SeparableLogisticFourthCriticalCost.outside x hx q (coeff_nonneg x B s) ij ik jk
    (show 0≤(T:ℝ)*θ by positivity)
    (show (n:ℝ)*((T:ℝ)*θ)≤τ by nlinarith only [drift,mul_le_mul_of_nonneg_right mu tpos.le]) tpos.le (by linarith only [tu]) pastCold
  rw [show (∑ a,q a • x a)=point x B s from (point_eq x B s).symm] at outside
  let k':=(n:ℝ)-3
  let l:=(k'^2-3)/(2*(n:ℝ))
  let C:=3+(n:ℝ)^2/(k'^2-3)
  obtain ⟨kd,lp,lu,low,_⟩:=SeparableLogisticFourthCriticalCost.geom (c:=C) large le_rfl
  have keep:=SeparableLogisticFourthSupport.reserve _ _ _ _ (qa i) (qa j) (qa k) active lp tpos.le (show D=3-‖U‖^2 from rfl) kn
    (by change ‖U‖^2/4-2*(D+10*τ)≤_;change ‖U‖^2/4-4*(D+10*τ)/2≤_ at credit;linarith only [credit])
    tot (fs i) (fs j) (fs k) outside
  have cone : (S+3*l)^2≤c*‖point x B s+l • U‖^2 := by
    have ln : 0≤l := by change 1000≤l at lp;linarith only [lp]
    have d:=real_inner_le_norm u (point x B s+l • U)
    rw [hu,one_mul,inner_add_right,real_inner_smul_right] at d
    have root : ⟪u,point x B s⟫=S*⟪u,W⟫ := by rw [←vecW,real_inner_smul_right]
    have side : ⟪u,U⟫=⟪u,x i⟫+⟪u,x j⟫+⟪u,x k⟫ := by simp only [U,inner_add_right]
    rw [root,side] at d
    have cmp : g*(S+3*l)≤‖point x B s+l • U‖ := by
      nlinarith only [d,mul_le_mul_of_nonneg_left sepW sp.le,
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (sep i) (sep j)) (sep k)) ln]
    have sq:=pow_le_pow_left₀ (mul_nonneg gp.le (by linarith only [sp,ln])) cmp 2
    have eq : c*(g*(S+3*l))^2=(S+3*l)^2 := by rw [mul_pow,←mul_assoc,cg,one_mul]
    simpa only [eq] using mul_le_mul_of_nonneg_left sq cp.le
  have identity:=SeparableLogisticFourthSupport.scale (by linarith only [np] : 0<(n:ℝ)) kd
  rcases alternative with near|⟨c1,alt⟩
  · exact SeparableLogisticFourthCriticalCost.exclude large lp lu low cp cu init tpos near kn keep cone identity
  · let d:=max 0 (c-C)
    have shape:=SeparableLogisticFourthReturn.shape large
    have paid:=SeparableLogisticFourthReturn.price large shape.1 lu low shape.2.1 c1 cu init tpos.le
      (le_max_left 0 (c-C)) (le_max_right 0 (c-C)) kn keep cone identity
    change D+10*τ≤4096*(d+τ) at paid
    change z i/A+z j/A+b≤2*(D+10*τ) at shares
    have zhi := (real_inner_le_norm V (x k)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right vu (norm_nonneg (x k)))
    have strong : 3/4≤‖x k‖^2 := by
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) (vk.trans zhi) 2]
    rcases alt with ⟨apart,room⟩|exclude
    · change 2^20*(d+τ)≤m at room
      have amount' : A-z k=A*(z i/A+z j/A+tail) := by
        have h:=congrArg (fun t:ℝ=>A*t) total'
        field_simp at h ⊢
        linarith only [h]
      have others : A-z k≤m/8 := by
        have cap:=mul_le_mul_of_nonneg_right au (add_nonneg (add_nonneg (zp i) (zp j)) vn)
        nlinarith only [cap,amount',shares,bn,small,paid,room,show 0≤d from le_max_left _ _,tpos]
      apply SeparableLogisticFourthReturn.twice x hx bp tp mp _ _ apart k strong (fs k)
        (mass s (by omega)) (mass (s+1) (by omega)) others
      · have nxt:=mul_le_mul_of_nonneg_right np tp.le
        nlinarith only [nxt,size,mul_le_mul_of_nonneg_right ku mp.le,mp]
      · nlinarith only [coal,mul_le_mul_of_nonneg_right ku mp.le,mp]
    · let P:=D+10*τ
      let δ:=65536*(d+τ)
      have bn' : 0≤d := le_max_left _ _
      have ci' : ⟪V,x i⟫≤τ := by nlinarith only [ti,mul_nonneg (div_nonneg sp.le ap.le) (fb i),eu]
      have cj' : ⟪V,x j⟫≤τ+b/2 := by nlinarith only [tj,mul_nonneg (div_nonneg sp.le ap.le) (fb j),eu]
      have ang:=SeparableLogisticFourthAngles.oblique (x i) (x j) (x k) V r (zp i) (zp j) fl tpos.le kn
        (cold.trans small) blend (hx i) (hx j) (hx k) shares (weak.le.trans angle)
        (show D≤D+10*τ by linarith only [tpos]) ci' cj'
      have fee : 10*P+10*τ≤δ := by dsimp only [P,δ];linarith only [paid,tpos,bn']
      change -(10*P+10*τ)≤_ ∧ -(10*P+10*τ)≤_ ∧ -(10*P+10*τ)≤_ at ang
      have xy : -δ≤⟪x i,x j⟫ := by linarith only [ang.1,fee]
      have xz : -δ≤⟪x i,x k⟫ := by linarith only [ang.2.1,fee]
      have yz : -δ≤⟪x j,x k⟫ := by linarith only [ang.2.2,fee]
      apply exclude G card au
      · intro a ha
        simp only [G,Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl|rfl|rfl <;> linarith only [sxi,sxj,strong,weak,ku]
      · intro a ha b' hb' ab
        simp only [G,Finset.mem_insert,Finset.mem_singleton] at ha hb'
        rcases ha with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;>
          first | exact (ab rfl).elim | assumption | rw [real_inner_comm];assumption
      · intro v sv vt a ha
        by_contra no
        have qt:=cool' v sv vt a no
        have outside:=(Finset.mem_filter.mp ha).2
        have hit:=margin_touched x bp tp v a outside
        have coldScore:=frozen a (fun h=>no (h ▸ by simp [G])) (fun h=>no (h ▸ by simp [G])) (fun h=>no (h ▸ by simp [G]))
        have high : 3/4*‖point x B s‖≤⟪point x B s,x a⟫ := by
          rw [atS,←vecW,real_inner_smul_left]
          nlinarith only [mul_le_mul_of_nonneg_left coldScore sp.le]
        have move:=(abs_le.mp (margin_move x B hx sv a)).1
        have cap : total x B v≤total x B t := total_mono x B vt.le
        change _≤_ at cap
        have bound : total x B t-S≤4 := au
        rw [atS] at high
        change 99/100≤‖W‖ at radial
        nlinarith only [move,cap,bound,high,hit,tiny,init,large,mul_le_mul_of_nonneg_left radial sp.le]


end LongTails.Proofs.SeparableLogisticFourthCriticalInterval
