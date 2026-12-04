import LongTails.Proofs.SeparableLogisticFifthCold
import LongTails.Proofs.SeparableLogisticFifthRecovery

namespace LongTails.Proofs.SeparableLogisticFifthInterval

open SeparableLogisticTrajectory SeparableLogisticFirstFaceEnergy SeparableLogisticCoverage
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma stable {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (u : E) (hu : ‖u‖=1)
    {g c B θ κ e m τ : ℝ} (gp : 0<g) (cl : 1≤c) (cg : c*g^2=1) (sep : ∀ i,g≤⟪u,x i⟫)
    (large : (10:ℝ)^6≤n) (range : (n:ℝ)*(c-5)≤161/20) (cu : c≤6)
    (bp : 0<B) (tp : 0<θ) (mp : 0<m) (mu : m≤1) (kp : 0<κ) (ku : κ≤1)
    (en : 0≤e) (et : e≤τ) (kt : κ≤τ) (tu : τ≤1/100) (small : (n:ℝ)*(4*e+2*κ)≤1/10)
    (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4) (wake : 2/(B*θ)+(n:ℝ)*θ≤e*m)
    (heat : 2*(n:ℝ)≤B*m) {s t v z T : ℕ} (start : 1≤s) (st : s≤t) (tv : t≤v) (vz : v≤z)
    (endT : z+1<T) (ledger : 2*(n:ℝ)*T/B≤e*m^2) (drift : (n:ℝ)*T*θ≤m*τ)
    (mass : ∀ v<T,m≤∑ i,weight x B v i) (fs : ∀ i,0≤⟪point x B s,x i⟫)
    (ft : ∀ i,0≤⟪point x B t,x i⟫) (fv : ∀ i,0≤⟪point x B v,x i⟫) :
    let S:=total x B s
    let A:=total x B t-S
    let D:=total x B v-total x B t
    let C:=4+(n:ℝ)^2/(((n:ℝ)-4)^2-4)
    let δ:=2^18*(max 0 (c-C)+τ)
    m≤A → m≤D → 2*(total x B z-S)≤S → 2*D≤A → 2*(∑ i,weight x B v i)≤D →
    ∃ G : Finset (Fin n),G.card=4 ∧ (∀ i∈G,1/2≤‖x i‖^2) ∧
      (∀ i∈G,∀ j∈G,i≠j → -δ≤⟪x i,x j⟫) ∧ (∀ h,s≤h → h<z → touch x B θ h⊆G) := by
  intro S A D C δ af df slow da light
  have ap:=mp.trans_le af
  have dp:=mp.trans_le df
  have aslow : 2*A≤S := by dsimp only [A];linarith only [slow,total_mono x B (tv.trans vz)]
  have sp : 0<S := by linarith only [aslow,ap]
  obtain ⟨F,wv,vv,zv,scale,coeffA,coeffD,wu,vu,zu,ws,vs,zs,raw⟩:=
    SeparableLogisticFifthPath.build x hx u sep bp tp mp en kp ku size coal wake st tv (by omega : v≤T)
      ledger fs ft fv (mass _ (by omega)) (mass _ (by omega)) af df aslow da light
  let q:=coeff x B s
  let w:=point x B s
  have half i : 1/2≤q i:=SeparableLogisticTriple.initial_weight x B s start i
  have init:=initial x B
  rw [Fintype.card_fin] at init
  have initialS : (n:ℝ)/2≤S := init ▸ total_mono x B start
  have past:=energy x bp hx (by simpa using heat) start (fun a _ ha=>mass _ (by omega))
  have radius : ‖point x B s‖=S*‖F.W‖ := by rw [←wv,norm_smul,Real.norm_eq_abs,abs_of_pos sp]
  rw [Fintype.card_fin,radius] at past
  have cp : 0<c := by linarith only [cl]
  have low:=real_inner_le_norm u (F.W+F.V+F.Z+(x F.i+x F.j))
  rw [hu,one_mul] at low
  simp only [inner_add_right] at low
  have price : 5-‖F.W+F.V+F.Z+(x F.i+x F.j)‖^2≤c-5 := by
    have rad : 5*g≤‖F.W+F.V+F.Z+(x F.i+x F.j)‖ := by linarith only [low,ws,vs,zs,sep F.i,sep F.j]
    have r:=pow_le_pow_left₀ (by positivity : 0≤5*g) rad 2
    have sq:=sq_nonneg (c-5)
    have h : (10-c)*c≤25 := by nlinarith only [sq]
    have inv : 10-c≤25*g^2 := by
      apply (mul_le_mul_iff_right₀ cp).mp
      nlinarith only [h,cg]
    nlinarith only [r,inv]
  have nn : 0≤(n:ℝ) := by positivity
  have quarter : (n:ℝ)*(e+κ)≤1/20 := by nlinarith only [small,mul_nonneg nn en]
  have qvec : ∑ i,q i • x i=S • F.W := (point_eq x B s).symm.trans wv.symm
  obtain ⟨short,rad,k,l,card,vk,zl,norm,cross,weights,frozen⟩:=SeparableLogisticFifthGeometry.isolate x hx F en kp.le large quarter q half
    rfl qvec initialS past wu vu zu (by nlinarith only [range,small,mul_le_mul_of_nonneg_left price nn])
  let G:Finset (Fin n):={F.i,F.j,k,l}
  change G.card=4 at card
  have cold i (ig : i∉G) := SeparableLogisticFourthFreeze.cold x hx bp (by positivity : 0<θ/2)
    (by rw [show 1/(B*(θ/2))=2*(1/(B*θ)) by ring];nlinarith only [coal,mul_le_mul_of_nonneg_right ku mp.le,mu])
    start large short slow (by rw [radius];nlinarith only [mul_le_mul_of_nonneg_left rad sp.le]) i
    (by rw [radius,←wv,real_inner_smul_left];nlinarith only [mul_le_mul_of_nonneg_left (frozen i ig) sp.le])
  have warm i (ig : i∉G) h (h1 : 1≤h) (hz : h≤z) : weight x B h i≤θ := (cold i ig h h1 hz).trans (by linarith only [tp])
  have tn:=en.trans et
  have outside (a b : ℕ) (sa : s≤a) (ab : a≤b) (bz : b≤z) (floor : m≤total x B b-total x B a) :=
    SeparableLogisticFifthCold.fraction x G tp.le mp tn ab (by omega : b≤T) drift
      (fun i ig h ah hb=>warm i (Finset.mem_compl.mp ig) h (by omega) (by omega)) floor
  have ac : (∑ i∈Gᶜ,F.a i)≤τ := by simp_rw [coeffA];exact outside s t le_rfl st (tv.trans vz) af
  have bc : (∑ i∈Gᶜ,F.b i)≤τ := by simp_rw [coeffD];exact outside t v st tv vz df
  have au : A≤6 := by
    apply SeparableLogisticFifthCold.short x hx G card bp tp.le mp _ st (by omega : t≤T) fs _
      (fun h sh ht i ig=>warm i ig h (by omega) (by omega)) F.V k vk (norm k (by simp)) af vv
    · nlinarith only [size,mul_le_mul_of_nonneg_right ku mp.le,mu]
    · have h:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (et.trans tu) mp.le) mp.le
      nlinarith only [ledger,h,mul_le_mul_of_nonneg_right mu mp.le,mp]
  let U:=∑ i∈G,x i
  let P:=4-‖U‖^2+32*τ
  obtain ⟨pn,score,angles⟩:=SeparableLogisticFifthRecovery.recover x hx F k l en kp.le et kt tu vu zu ap au sp.le
    scale w wv raw card vk zl norm cross ac bc
  let ell:=(((n:ℝ)-4)^2-4)/(2*n)
  have lp : 20000≤ell := (le_div_iff₀ (by positivity : 0<2*(n:ℝ))).mpr (by nlinarith only [sq_nonneg ((n:ℝ)-40006),large])
  have ln : 0≤ell := by linarith only [lp]
  have bill : ‖w-(∑ i∈G,q i • x i)‖^2≤((n:ℝ)-4)^2/4+(n+1)*τ := by
    rw [show w=∑ i,q i • x i from point_eq x B s]
    refine SeparableLogisticFifthCold.outside x hx G card q (coeff_nonneg x B s) (by positivity : 0≤(T:ℝ)*θ) ?_ tn (by linarith only [tu]) ?_
    · nlinarith only [drift,mul_le_mul_of_nonneg_right mu tn]
    · intro i ig
      have bound:=coeff_interval_le x B θ 1 s start i (fun h h1 hs=>warm i (Finset.mem_compl.mp ig) h h1 (by omega))
      have init : coeff x B 1 i=1/2 := by simp [coeff,weight,point]
      rw [init] at bound
      have time : ((s-1:ℕ):ℝ)*θ≤T*θ := by gcongr;omega
      change coeff x B s i≤_;linarith only [bound,time]
  have reserve:=SeparableLogisticFifthSupport.reserve x G q half weights w fs
    (fun i hi=>by linarith only [(SeparableLogisticFifthSupport.band x G card hx norm cross i hi).1]) lp tn bill pn score
  have sepU : 4*g≤⟪u,U⟫ := by
    have sum:=Finset.sum_le_sum (s:=G) (fun i _=>sep i)
    simpa only [U,inner_sum,Finset.sum_const,nsmul_eq_mul,card,Nat.cast_ofNat] using sum
  have sepW : S*g≤⟪u,w⟫ := by rw [←show S • F.W=w from wv,real_inner_smul_right];exact mul_le_mul_of_nonneg_left ws sp.le
  have cone : (S+4*ell)^2≤c*‖w+ell • U‖^2 := by
    have h:=real_inner_le_norm u (w+ell • U)
    rw [hu,one_mul,inner_add_right,real_inner_smul_right] at h
    have lo : (S+4*ell)*g≤‖w+ell • U‖ := by nlinarith only [h,sepW,mul_le_mul_of_nonneg_left sepU ln]
    have squared:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤(S+4*ell)*g) lo 2) cp.le
    nlinarith only [squared,congrArg (fun z:ℝ=>(S+4*ell)^2*z) cg]
  have priced:=SeparableLogisticFifthSupport.price large initialS cl cu tn pn reserve cone
  change P≤4096*(max 0 (c-C)+τ) at priced
  change 0≤P at pn
  refine ⟨G,card,fun i hi=>by linarith only [norm i hi],?_,?_⟩
  · intro i hi j hj ne
    have h : -((30:ℝ)*P+6*τ)≤⟪x i,x j⟫ := (abs_le.mp (angles i hi j hj ne)).1
    dsimp only [δ]
    linarith only [h,priced,le_max_left 0 (c-C),tn]
  · intro h sh hz i mem
    by_contra bad
    have hit: θ≤weight x B h i := (Finset.mem_filter.mp mem).2
    linarith only [hit,cold i bad h (by omega) hz.le,tp]

end LongTails.Proofs.SeparableLogisticFifthInterval
