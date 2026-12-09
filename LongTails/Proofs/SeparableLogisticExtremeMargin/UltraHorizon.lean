import LongTails.Proofs.SeparableLogisticExtremeMargin.NominalStep
import LongTails.Proofs.SeparableLogisticExtremeMargin.PhysicalHorizon
import LongTails.Proofs.SeparableLogisticExtremeMargin.UltraSample

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra
open LongTails.Proofs LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticActiveLift LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticSampleCounts LongTails.Proofs.SeparableLogisticChainMass
open LongTails.Proofs.SeparableLogisticTimerParameters LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.Chain
set_option exponentiation.threshold 8192
variable {k n : ℕ} {F : Model k} {H h g : ℝ}

structure Nominal (F : Model k) (h H g : ℝ) where
  T : ℕ
  x : ℕ→Node F
  moves : ∀ t<T,Move F (x t) (x (t+1))
  horizon : H/(2^512*g^2)≤T
  upper : F.s*(T:ℝ)≤h
  margins : ∀ t≤T,∀ i,score F (x t) i∈Set.Icc 0 h
  final : ∀ i,score F (x T) i∈Set.Icc 0 (2*F.w 0)
  reserve : F.w 0/2^97≤massMean F (score F (x T))

lemma normed (I : Inputs F h H g n) : (∑ i : Site k,F.π i.1)=1 := by rw [I.priors];exact probability I.count
lemma mass_bound (I : Inputs F h H g n) (hp : 0≤h) :
    (∑ i,F.m i)≤h := by
  simp_rw [I.masses,←Finset.mul_sum,normed I,mul_one]
  have hμ := (statistics k n I.count I.samples).2.2.1
  rw [roots.1]
  nlinarith only [mul_le_mul_of_nonneg_left hμ.2 hp,hp]
lemma mass_one (I : Inputs F h H g n) (hp : 0≤h) (i : Site k) : F.m i≤h :=
  (Finset.single_le_sum (s:=Finset.univ) (fun j _ => (F.positive j).le) (Finset.mem_univ i)).trans (mass_bound I hp)

lemma schedule (I : Inputs F h H g n) (hH : 2^4096≤H) (hh : H≤h) (hg : 0<g) : Nonempty (Nominal F h H g) := by
  let D := h/2^20
  have hp : 0<h := by linarith only [hH,hh]
  have hz : 0<z k := by dsimp only [z];positivity
  have hD : 0≤D := by dsimp only [D];positivity
  have hHp : 0<H := by linarith only [hH]
  obtain ⟨hscale,hsroom⟩ := SeparableLogisticTimerCore.scale_room hH
  have hdp : 0<SeparableLogisticTimerCore.scale H := by linarith only [hscale]
  have hw : F.w 0≤h/2^40 := by
    rw [I.start,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hscale hp.le]
  have wh : 384*F.w 0≤D := by dsimp only [D];linarith only [hw,hp.le]
  have hπ (j : Fin (k+1)) : z k≤F.π j := by rw [I.priors];exact floor I.count j
  have hr : 1/20≤F.π 0 := by rw [I.priors];simpa using near I.count (0:Fin (k+1))
  obtain ⟨T,x,hx,halt,hm,hup,hlo⟩ := SeparableLogisticNominalHorizon.duration F D (z k) hD I.coef wh hz hπ (normed I) I.room
    I.beta.le (I.discount.trans (by rw [I.beta];norm_num)) I.units (by rw [I.priors];exact far I.count)
  have hY : (x 0).Y=SeparableLogisticInitialCharge.start F D := by rw [hx];rfl
  have hlog : Real.log h≤F.w 0 := by
    rw [I.start];apply log_small hscale _ hh;linarith only [hsroom,pow_nonneg hdp.le 4]
  have hmar (t : ℕ) (ht : t≤T) (i : Site k) : score F (x t) i∈Set.Icc 0 h := by
    have a := SeparableLogisticTimerCore.margins F x T D h hD hY hm (mass_one I hp.le) t ht i
    exact ⟨a.1,by linarith only [a.2,hlog,hw,hp.le]⟩
  have hthin (i : Site k) : score F (x T) i∈Set.Icc 0 (2*F.w 0) :=
    SeparableLogisticHaltRange.range F x T D h (2*F.w 0) hD hY hm halt (mass_one I hp.le) (by linarith only [hlog]) i
  have hfloor := SeparableLogisticTimerCore.mean_floor F (x T) hr (fun i => (hthin i).1)
  rw [I.beta] at hfloor
  refine ⟨⟨T,x,hm,?_,?_,hmar,hthin,by unfold massMean;linarith only [hfloor]⟩⟩
  · have hpM : 0<F.M := by linarith only [F.hM]
    have hM : F.M=F.w (Fin.last k) := by simp [SeparableLogisticCutEvolution.Frame.w,size]
    rw [←hM] at hlo
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right (a:=h) _ hp
    have raw := (div_le_iff₀ (by positivity [F.hs] : 0<2^51*F.s*F.M)).mp hlo
    rw [I.beta] at raw
    have πd := mul_le_mul_of_nonneg_right hr hD
    have mx := (le_div_iff₀ hHp).mp I.maxM
    have mul := mul_le_mul I.above mx (mul_nonneg hpM.le hHp.le) (by positivity)
    have fin := mul_le_mul_of_nonneg_left mul (Nat.cast_nonneg T (α:=ℝ))
    have raw' := mul_le_mul_of_nonneg_right raw hHp.le
    have πd' := mul_le_mul_of_nonneg_right πd hHp.le
    dsimp only [D] at raw' πd'
    nlinarith only [raw',πd',fin,mul_nonneg (mul_nonneg (Nat.cast_nonneg T (α:=ℝ)) (sq_nonneg g)) hp.le]
  · have hei := SeparableLogisticReservoirTrace.start_energy F D hD (x 0) hY (normed I)
    have ub : (T:ℝ)*(F.s*(F.b*F.M/8))≤h := hup.trans (by dsimp only [D] at hei;linarith only [hei,hw,hp.le])
    have m1 : 2^360≤F.M := by apply le_trans _ I.minM;rw [le_div_iff₀ hHp];linarith only [hh]
    have hi : 1≤F.b*F.M/8 := by rw [I.beta];linarith only [m1]
    nlinarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg (Nat.cast_nonneg T (α:=ℝ)) F.hs.le),ub]
end LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra
open LongTails.Proofs LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain
set_option exponentiation.threshold 8192
variable {k n : ℕ} {F : Model k} {H h g : ℝ}

lemma shape_room (I : Inputs F h H g n) (hH : 2^4096≤H) (hh : H≤h) :
    let R := dimScale F (z k)
    0<z k ∧ z k≤1 ∧ 1≤R ∧ R≤h^8 ∧ 1/h≤z k ∧ ((2*k+1:ℕ):ℝ)≤h ∧
    65536*R*F.w 0≤h*(z k) ∧ 262144*Real.sqrt R≤h*(z k) ∧ Real.sqrt R/(z k)≤h := by
  let L := 1+Real.log H
  let d := SeparableLogisticTimerCore.scale H
  let R := dimScale F (z k)
  change _ ∧ _ ∧ 1≤R ∧ _
  have L1 : 1≤L := by dsimp [L];linarith only [Real.log_nonneg (show 1≤H by linarith only [hH])]
  have Lk : ((k:ℝ)+1)≤L := by dsimp [L];linarith only [I.levels]
  obtain ⟨d1,room⟩ := SeparableLogisticTimerCore.scale_room hH
  change 1≤d at d1
  change 2^404*d^4≤H at room
  have dp : 0<d := by linarith only [d1]
  have d4 : d≤d^4 := by simpa only [pow_succ d 3] using le_mul_of_one_le_left dp.le (one_le_pow₀ d1 (n:=3))
  have dh : 2^18*d≤h := by linarith only [d4,room,hh,dp.le]
  have hp : 0<h := by linarith only [hH,hh]
  have hz : 0<z k := by unfold z;positivity
  have hz' : z k≤1 := by unfold z;rw [div_le_one (by positivity)];linarith only [Nat.cast_nonneg k (α:=ℝ)]
  have rEq : R=64*(2*(k:ℝ)+1)*(20*((k:ℝ)+1))^2*2^40 := by
    dsimp only [R,dimScale,z];rw [I.beta];push_cast;field_simp;ring
  have r1 : 1≤R := by
    rw [rEq];nlinarith only [Nat.cast_nonneg k (α:=ℝ),sq_nonneg (k:ℝ),pow_nonneg (Nat.cast_nonneg k (α:=ℝ)) 3]
  have rz : R≤d*(z k) := by
    rw [rEq];dsimp only [z,d,SeparableLogisticTimerCore.scale];rw [mul_one_div,le_div_iff₀ (by positivity)]
    have lp := pow_le_pow_left₀ (show 0≤(k:ℝ)+1 by positivity) Lk 4
    change ((k:ℝ)+1)^4≤(1+Real.log H)^4 at lp
    nlinarith only [lp,Nat.cast_nonneg k (α:=ℝ),sq_nonneg (k:ℝ),pow_nonneg (Nat.cast_nonneg k (α:=ℝ)) 3,pow_nonneg (Nat.cast_nonneg k (α:=ℝ)) 4]
  have sqrtR : Real.sqrt R≤R := by apply (Real.sqrt_le_iff).mpr;exact ⟨by linarith only [r1],by nlinarith only [sq_nonneg (R-1),r1]⟩
  have rh : R≤h := rz.trans ((mul_le_of_le_one_right dp.le hz').trans (by linarith only [dh,dp.le]))
  have hzh : 1≤h*(z k) := r1.trans (rz.trans (mul_le_mul_of_nonneg_right (by linarith only [dh,dp.le]) hz.le))
  have p1 : 1≤h := by linarith only [hH,hh]
  refine ⟨hz,hz',r1,rh.trans (by simpa only [pow_one] using pow_le_pow_right₀ p1 (show 1≤8 by decide)),
    (div_le_iff₀ hp).mpr (by linarith only [hzh]),?_,?_,?_,(div_le_iff₀ hz).mpr (sqrtR.trans (rz.trans (mul_le_mul_of_nonneg_right (by linarith only [dh,dp.le]) hz.le)))⟩
  · have e := hzh;unfold z at e;rw [mul_one_div,le_div_iff₀ (by positivity)] at e;push_cast;linarith only [e,Nat.cast_nonneg k (α:=ℝ)]
  · rw [I.start];change 65536*R*(h/(2^40*d))≤h*z k
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right rz hp.le,mul_nonneg (mul_nonneg dp.le hz.le) hp.le]
  · nlinarith only [sqrtR,rz,mul_le_mul_of_nonneg_right dh hz.le]

lemma thermal_room (I : Inputs F h H g n) (hH : 2^4096≤H) (hh : H≤h) :
    2^20*(2000*Real.log h+64)≤F.w 0/2^97 ∧ 2*F.w 0≤h/2^44 := by
  let d := SeparableLogisticTimerCore.scale H
  have hd : 2^120≤d := by
    dsimp only [d,SeparableLogisticTimerCore.scale]
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith only [Real.log_nonneg (show 1≤H by linarith only [hH])]) )
  have dp : 0<d := by linarith only [hd]
  have room := (SeparableLogisticTimerCore.scale_room hH).2
  change 2^404*d^4≤H at room
  have hp : 0<h := by linarith only [hH,hh]
  have sh : 2^200*d≤Real.sqrt h := by
    apply (Real.le_sqrt (by positivity) hp.le).mpr
    have d4 : d^2≤d^4 := by nlinarith only [sq_nonneg (d^2-1),one_le_pow₀ (by linarith only [hd] : 1≤d) (n:=2)]
    rw [mul_pow];nlinarith only [room,d4,hh,sq_nonneg d]
  have l : Real.log h≤2*Real.sqrt h := by
    conv_lhs => rw [←Real.sq_sqrt hp.le,Real.log_pow]
    norm_num;linarith only [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)]
  have hh' := mul_le_mul_of_nonneg_right sh (Real.sqrt_nonneg h)
  have ss := Real.sq_sqrt hp.le
  have ld := mul_le_mul_of_nonneg_right l dp.le
  have floor : 1≤Real.log h := (Real.le_log_iff_exp_le hp).mpr (by linarith only [Real.exp_one_lt_three,hH,hh])
  rw [I.start];change 2^20*(2000*Real.log h+64)≤(h/(2^40*d))/2^97 ∧ 2*(h/(2^40*d))≤h/2^44
  constructor
  · rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    nlinarith only [ld,hh',ss,mul_le_mul_of_nonneg_right floor dp.le,dp.le]
  · rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hd hp.le,hp.le]
end LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra
open LongTails.Proofs LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticActiveLift LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticSampleCounts LongTails.Proofs.SeparableLogisticTimerLift
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleCounts LongTails.Proofs.SeparableLogisticExtremeMargin.SpliceBox LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration LongTails.Proofs.SeparableLogisticExtremeMargin.Seed
open LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse LongTails.Proofs.SeparableLogisticExtremeMargin.DoubleInstance LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
open scoped RealInnerProductSpace
set_option exponentiation.threshold 8192
set_option maxHeartbeats 1500000
variable {k n : ℕ} {F : Model k} {H h g : ℝ}

lemma feature_rows (I : Inputs F h H g n) :
    let f := fun i : Site k => F.π i.1
    let rows := centeredRow F (normed I)
    (∀ i,‖rows i‖≤1) ∧ (∑ i,f i • rows i)=0 ∧
    ∀ v : centerSpace F,∃ i,‖v‖^2≤dimScale F (z k)*⟪v,rows i⟫^2 := by
  dsimp only
  refine ⟨fun i => ?_,?_,fun v => ?_⟩
  · rw [centered_length];apply (Real.sqrt_le_iff).mpr;exact ⟨zero_le_one,by linarith only [F.hs.le]⟩
  · apply Subtype.ext
    change (↑(∑ i,F.π i.1 • centeredRow F (normed I) i):_)=(0:SeparableLogisticIncidence.Space (Site k))
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul,centeredRow,smul_sub,Finset.sum_sub_distrib,mean F (normed I),smul_smul,←Finset.sum_smul,
      ←Finset.sum_mul,normed I,one_mul,sub_self]
  · have zp : 0<z k := by unfold z;positivity
    obtain ⟨i,a⟩ := observed_frame F (normed I) (z k) zp (fun j => by rw [I.priors];exact floor I.count j) v.val v.property.1 v.property.2
    refine ⟨i,?_⟩
    change ‖v.val‖^2≤_*⟪v.val,rowVec F i-Real.sqrt F.s • axis F⟫^2
    rw [inner_sub_right,real_inner_smul_right,v.property.2,mul_zero,sub_zero]
    exact a

lemma kernel (I : Inputs F h H g n) (S : Nominal F h H g) (hh : H≤h) (hH : 2^4096≤H)
    (hsmall : H*g^2≤1) : Nonempty (ResponseKernel (T:=S.T) F S.x (normed I) h ρ) := by
  obtain ⟨_,_,_,_,hz,hk,_⟩ := shape_room I hH hh
  have hp : 0<h := by linarith only [hH,hh]
  have gm : g^2≤1/8 := by nlinarith only [mul_le_mul_of_nonneg_right (by linarith only [hH] : 8≤H) (sq_nonneg g),hsmall]
  apply kernel_exists F S.x S.moves (normed I) (by linarith only [I.above,gm]) (by norm_num at hH ⊢;linarith only [hH,hh]) hk
    (fun i => hz.trans (by rw [I.priors];exact floor I.count i)) (by rw [I.beta];norm_num)
  · intro i
    have wi : F.w i≤F.w 0 := by
      change F.M*(8:ℝ)^(k-i.val)≤F.M*8^(k-(0:Fin (k+1)).val)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by simp)) (by linarith only [F.hM])
    exact wi.trans (by linarith only [(thermal_room I hH hh).2,hp.le])
  · have m : 2^360≤F.M := by apply le_trans _ I.minM;rw [le_div_iff₀ (by linarith only [hH] : 0<H)];linarith only [hh]
    rw [I.beta];nlinarith only [sq_nonneg (F.M-2^360),m]
  · exact mass_one I hp.le
  · exact S.upper
  · intro t _
    apply le_trans _ (mass_bound I hp.le)
    apply Finset.sum_le_sum;intro i _
    change F.m i*SeparableLogisticSecants.slope _≤F.m i
    apply mul_le_of_le_one_right (F.positive i).le
    unfold SeparableLogisticSecants.slope
    exact (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith only [Real.sigmoid_nonneg (-⟪SeparableLogisticTimerLift.w F (S.x (t+1)),rowVec F i⟫)] )).trans (Real.sigmoid_le_one _)
  · rw [roots.1];constructor <;> norm_num

lemma gate_weight (n : ℕ) (hn : 512≤n) : (mover n:ℝ)/(4*n)∈Set.Icc (1/64:ℝ) (1/60) := by
  have h₁ : n≤16*mover n := by unfold mover;omega
  have h₂ : 15*mover n≤n := by unfold mover;omega
  have hp : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  rw [Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨by linarith only [show (n:ℝ)≤16*(mover n:ℝ) by exact_mod_cast h₁],
    by linarith only [show 15*(mover n:ℝ)≤n by exact_mod_cast h₂]⟩

lemma manufacture (I : Inputs F h H g n) (S : Nominal F h H g) (hh : H≤h) (hH : 2^4096≤H)
    (hs : H*g^2≤1) (hg : 0<g) (hbig : (2:ℝ)^16384≤h) (ultra : h≤2^130*Real.log (1/g^2)) :
    ∃ p : Shell (centerSpace F),∃ B : BulkFrame (Site k) p,∃ D : MainData F B,∃ a : Anchor p,
    Physical D ∧ D.mean 0=p.win.target ∧ D.center 0=a.center ∧ p.Tm=S.T ∧ p.h=h ∧ p.g=g ∧
    p.g₀=g/r ∧ p.g₀≤1/64 ∧ p.κ≤1/4 ∧ B.ρ=ρ ∧
    ∀ i,LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights.freq B.f p.win.μ p.win.νG B.mover p.ν i=(count k n i:ℝ)/n := by
  let R := dimScale F (z k)
  let κ := z k/(8*Real.sqrt R)
  let μ : ℝ := (copiesCore k n:ℝ)/n
  let ν : ℝ := (copiesGate n:ℝ)/n
  let P : ℝ := (mover n:ℝ)/(4*n)
  let Q := 2000*Real.log h
  let target := A F S.x S.T
  let y := centeredRow F (normed I)
  let f := fun i : Site k => F.π i.1
  have hp : 0<h := by linarith only [hH,hh]
  have h1 : 1≤h := by linarith only [hH,hh]
  have gmax : g≤1/128 := by
    by_contra! a
    have q := mul_le_mul (show 32768≤H by linarith only [hH]) (pow_le_pow_left₀ (by norm_num : 0≤(1/128:ℝ)) a.le 2) (by norm_num) (show 0≤H by linarith only [hH])
    linarith only [q,hs]
  have rp : 0<r := by linarith only [roots.2.2.2.1]
  have gb : g/r∈Set.Icc g (2*g) := by
    rw [Set.mem_Icc,le_div_iff₀ rp,div_le_iff₀ rp]
    exact ⟨mul_le_of_le_one_right hg.le roots.2.2.2.2,by nlinarith only [mul_le_mul_of_nonneg_left roots.2.2.2.1 hg.le,hg.le]⟩
  obtain ⟨_,_,hμ,hν,_,seedLo⟩ := statistics k n I.count I.samples
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := I.samples;omega)
  have seedUp : (seed k n:ℝ)/n≤1 := (div_le_one np).mpr (by exact_mod_cast (show seed k n≤n by unfold seed;omega))
  let env : BurnEnv := ⟨h,g,g/r,(seed k n:ℝ)/n,hbig,hg,gmax,gb,⟨seedLo,seedUp⟩,ultra⟩
  have tb : target∈Set.Icc 0 (2*F.w 0) := (range F (normed I) _ S.final).1
  have room := thermal_room I hH hh
  let win : Window env := ⟨target,Q,μ,ν,hμ,hν,tb.2.trans room.2,room.1.trans S.reserve,le_rfl⟩
  obtain ⟨zp,z1,r1,rh8,floorz,_,seedR,rootR,rzh⟩ := shape_room I hH hh
  obtain ⟨kp,κmax,cr,rs,leaves⟩ := roles r1 zp z1 hp.le seedR rootR
  have hbase : LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.B μ ν∈Set.Icc (1/2048:ℝ) (1/512) := by
    have q := burn μ ν hμ hν
    convert q using 1; unfold LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.B; ring
  have q0 : 0≤Q := mul_nonneg (by norm_num) (Real.log_nonneg h1)
  let p : Shell (centerSpace F) := ⟨env,win,S.T,LongTails.Proofs.SeparableLogisticExtremeMargin.BurnField.B μ ν,κ,kp.le,hbase,
    by change Q+33≤h/2^20;have v : 2^20*(Q+64)≤target := win.reserve;have c : target≤h/2^44 := win.cap;linarith only [v,c,hp.le,q0]⟩
  obtain ⟨un,center,frame⟩ := feature_rows I
  let C : Cloud (Site k) p := ⟨f,y,ρ,P,fun i => (F.hp i.1).le,normed I,un,⟨by linarith only [roots.2.2.1.1],roots.2.2.1.2⟩,
    gate_weight n I.samples,by change κ≤1;linarith only [κmax],rfl⟩
  let B : BulkFrame (Site k) p := ⟨C,R,⟨r1,rh8⟩,frame,center,fun i => floorz.trans (by change z k≤F.π i.1;rw [I.priors];exact floor I.count i.1)⟩
  obtain ⟨K⟩ := kernel I S hh hH hs
  let am := fun t : ℕ => A F S.x (S.T-t)
  let zm := fun t : ℕ => Z F (normed I) S.x (S.T-t)
  have ar (t : ℕ) : am t∈Set.Icc target h := ⟨axial_floor F (normed I) S.x S.T S.moves _ (Nat.sub_le ..),
    (range F (normed I) _ (S.margins _ (Nat.sub_le ..))).1.2⟩
  have zr (t : ℕ) : ‖zm t‖≤Real.sqrt R*(am t/z k) := no_cancel F _ _ (fun i => (S.margins _ (Nat.sub_le ..) i).1) zp z1
    (fun j => by rw [I.priors];exact floor I.count j)
  let D : MainData F B := ⟨S.x,normed I,K,am,zm,fun t _ => by
      change 16*(Q+64)+2≤am t
      have rv : 2^20*(Q+64)≤target := win.reserve
      linarith only [rv,(ar t).1,q0],
    (by change (S.T:ℝ)*g^2≤h;nlinarith only [S.upper,mul_le_mul_of_nonneg_left I.below (Nat.cast_nonneg S.T (α:=ℝ))]),
    fun t _ => (mul_le_mul_of_nonneg_right (zr t) kp.le).trans (leaves _ (tb.1.trans (ar t).1)),
    fun t _ => by
      have lo := tb.1.trans (ar t).1
      have mid : Real.sqrt R*(am t/z k)≤h*h := by
        rw [show Real.sqrt R*(am t/z k)=(Real.sqrt R/z k)*am t by ring]
        exact mul_le_mul rzh (ar t).2 lo hp.le
      exact ⟨(ar t).2.trans (by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1≤4 by decide)),
        (zr t).trans (mid.trans (by simpa only [←sq] using pow_le_pow_right₀ h1 (show 2≤4 by decide)))⟩⟩
  let a : Anchor p := ⟨zm 0,cr,(by
    change ‖Z F (normed I) S.x (S.T-0)‖≤_
    rw [Nat.sub_zero]
    have a := terminal_size F (normed I) _ zp (fun j => by rw [I.priors];exact floor I.count j) (by positivity [F.wp (0:Fin (k+1))]) S.final
    change ‖tangentPoint F (normed I) (score F (S.x S.T))‖≤h*(z k/(8*Real.sqrt (dimScale F (z k))))/4096
    linarith only [a,rs])⟩
  refine ⟨p,B,D,a,⟨rfl,I.masses,I.scale,fun _ => rfl,fun _ => rfl,S.moves⟩,?_,rfl,rfl,rfl,rfl,rfl,
    (by change g/r≤1/64;linarith only [gb.2,gmax]),κmax,rfl,?_⟩
  · change A F S.x (S.T-0)=target;rw [Nat.sub_zero]
  · intro i
    change LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights.freq (fun i : Site k => F.π i.1) μ ν P _ i=_
    rw [I.priors];exact LongTails.Proofs.SeparableLogisticExtremeMargin.GroupedWeights.exact_freq n I.samples I.count i
end LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra
open LongTails.Proofs LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticStable LongTails.Proofs.SeparableLogisticExecution
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExtremeMargin.RowCoordinates
set_option exponentiation.threshold 8192

lemma cost {H h g ε : ℝ} {k n : ℕ} {F : Model k} (I : Inputs F h H g n) (hH : 2^4096≤H) (hh : H≤h)
    (hs : ε*H^2=1) : ε<Real.sigmoid (-16)/16 ∧ ε<F.b*F.M/(64*h) := by
  have Hp : 0<H := by linarith only [hH]
  have hp := Hp.trans_le hh
  have es : ε=1/H^2 := (eq_div_iff (sq_pos_of_pos Hp).ne').mpr hs
  have exp : Real.exp 16=(Real.exp 1)^16 := by convert Real.exp_nat_mul (1:ℝ) 16 using 1;norm_num
  have lim := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 16
  have H₁ : 1≤H := by linarith only [hH]
  have H₂ := le_mul_of_one_le_right Hp.le H₁
  rw [es,I.beta,Real.sigmoid_def,neg_neg,exp]
  constructor
  · rw [inv_eq_one_div,div_div,div_lt_div_iff₀ (sq_pos_of_pos Hp) (by positivity)]
    nlinarith only [lim,hH,H₂]
  · rw [div_lt_div_iff₀ (sq_pos_of_pos Hp) (by positivity)]
    have floor := (div_le_iff₀ Hp).mp I.minM
    have hpM : 0≤F.M := by linarith only [F.hM]
    nlinarith only [mul_le_mul_of_nonneg_left (show H≤H^2 by nlinarith only [H₂]) hpM,floor,hp]

lemma active {par : Params} {H h g η : ℝ} (hH : 2^16384≤H) (hh : H≤h) (hg : 0<g) (hs : H*g^2≤1)
    (u : h≤2^130*Real.log (1/g^2)) (hn : 128*(1+Real.log H)≤(par.n:ℝ)) (hε : par.ε*H^2=1) (he : par.ε<Real.log 2)
    (hR : 0<par.R) (hγ : par.R*g=par.γ) (hη : h=η*par.R^2) :
    ∃ I : Instance par,∀ t≤⌊H/(2^512*g^2)⌋₊,par.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hi : 2^4096≤H := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 4096≤16384 by decide)).trans hH
  obtain ⟨k,F,I⟩ := choose hn hi hh hg hs
  obtain ⟨S⟩ := schedule I hi hh hg
  obtain ⟨p,B,D,a,m,am,cm,eqT,eqh,eqg,eqg₀,gmax,κmax,eqρ,w⟩ := manufacture I S hh hi hs hg (hH.trans hh) u
  have c := cost I hi hh hε
  have hr : Real.sqrt (127/128)*p.g₀=p.g := by
    change r*p.g₀=p.g;rw [eqg₀,eqg];field_simp [show r≠0 by linarith only [roots.2.2.2.1]]
  obtain ⟨J,hJ⟩ := physical_hard D a m am cm hR (by rwa [eqg]) η (eqh.trans hη) hr gmax κmax (by rw [eqρ,roots.1])
    I.samples I.count w he c.1 (by rw [eqh];exact c.2)
  refine ⟨J,fun t ht => hJ t ?_⟩
  rw [eqT];exact ht.trans (Nat.floor_le_of_le S.horizon)

lemma hard {par : Params} {g H η : ℝ} (P : Instance par) (hg : 0<g)
    (hR : 0<par.R) (hγ : par.R*g=par.γ) (hη : 0<η) (hε : 0<par.ε) (he : par.ε<Real.log 2)
    (scale : par.ε*H^2=1) (hnH : (par.n:ℝ)≤H) (hH : 2^16384≤H) (hs : H*g^2≤1)
    (hn : 128*(1+Real.log H)≤(par.n:ℝ)) :
    ∃ I : Instance par,∀ t≤⌊H/(2^512*g^2)⌋₊,par.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hi : 2^4096≤H := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 4096≤16384 by decide)).trans hH
  have hp : 0<H := by linarith only [hi]
  have log := Real.log_nonneg (show 1≤H by linarith only [hi])
  have hn' : 128*(1+Real.log H)≤(par.n:ℝ) := by linarith only [hn,log]
  by_cases large : H≤η*par.R^2
  · by_cases u : η*par.R^2≤2^130*Real.log (1/g^2)
    · exact active hH large hg hs u hn scale he hR hγ rfl
    · exact SeparableLogisticTimerHorizon.large hi large hg hs (le_of_not_ge u) hn' scale he hR hγ rfl
  · have gr : g≤1/8 := by
      by_contra! a
      have q := mul_le_mul (show 128≤H by linarith only [hi]) (pow_le_pow_left₀ (by norm_num : 0≤(1/8:ℝ)) a.le 2) (by norm_num) hp.le
      linarith only [q,hs]
    have num : 2≤(par.n:ℕ) := by exact_mod_cast (show (2:ℝ)≤par.n by linarith only [hn,log])
    have low : 16≤H := by linarith only [hi]
    have room := SeparableLogisticTimerParameters.short_room low hg gr hn'
    obtain ⟨J,hJ⟩ := SeparableLogisticShortStep.below P hg gr hR hγ hη low num hnH hε he scale le_rfl (le_of_not_ge large) room
    refine ⟨J,fun t ht => hJ t (ht.trans (Nat.floor_mono ?_))⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg H) (sq_nonneg g)]
end LongTails.Proofs.SeparableLogisticExtremeMargin.Ultra
