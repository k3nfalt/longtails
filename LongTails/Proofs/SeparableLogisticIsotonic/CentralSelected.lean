import LongTails.Proofs.SeparableLogisticIsotonic.CentralFactor
import LongTails.Proofs.SeparableLogisticIsotonic.SelectedDuration
import LongTails.Proofs.SeparableLogisticIsotonic.CentralEngineering

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralSelected

open LongTails.Algorithms.SeparableLogisticContactStep


open LogisticRenewal.Thermal LogisticRenewal.Motif.Segments LogisticRenewal.Period.Clock
open CentralDesign CentralUnits CentralCapacity

set_option maxHeartbeats 600000 in
lemma choose {n C ε z:ℝ} (eq:z=Real.log n) (baseSize:1000000000≤z) (floor:z^2≤2*C) (price:C≤2*z^2)
    (big:z^2000000≤Real.exp (z/100)) (np:0<n) (ep:0<ε)
    (left:5*z≤2*(-Real.log ε)) (right:2*(-Real.log ε)≤7*z) :
    let h:=LongTails.Algorithms.SeparableLogisticContactStep.scale n C ε
    let hot:=h*z^11
    let J:=levels z
    let q:=Real.sqrt (Real.sqrt (h/donorScale z))
    let A:=q^4
    let b:=q^2
    let c:=C-(rounds:ℝ)*(C/(256*J))
    let Q:=max 16 C
    let P:=(2+hot+n+A+C)^4
    let κ:=20*Real.log P+2
    let L:=16384*(1+C+Q+(J:ℝ)+κ)^2
    let σ:=2048*L^3
    CentralEngineering.Feasible n hot ε C A b κ L σ P ∧
      c+(8*Real.sqrt (C+5)+8*((J:ℝ)+10)+40)≤C ∧
      1≤c ∧ c≤C ∧ 1≤b ∧ 128*(1+c)*A≤(2:ℝ)^J ∧ 0≤κ ∧
      ∃T:ℕ,∃a:ℕ→ℝ,∃B:Choice a T J A b c Q,
        (∀i<T,0≤a i ∧ a i≤A) ∧ (∑i∈Finset.range T,a i)≤c*A ∧
        (envelope (131072*h) C:ℝ)≤(2^786575*z^11)*(Fintype.card (Active B.G.outerPick):ℝ)*(B.fine.N+1) := by
  intro h hot J q A b c Q P κ L σ
  have large:100000000≤z:=by linarith only [baseSize]
  have z1:1≤z:=by linarith only [large]
  have zpos:=zero_lt_one.trans_le z1
  have c1:1≤C:=by nlinarith only [floor,large,sq_nonneg (z-1)]
  have cp:=zero_lt_one.trans_le c1
  obtain ⟨rp,sc,highScale⟩:=scales eq large floor price big np ep left right
  let t:=Real.exp (z/100)
  obtain ⟨nt,lo,hi,tail⟩:=sc
  change t^120≤h at lo
  have tpos:0<t:=Real.exp_pos _
  have hp:0<h:=(pow_pos tpos _).trans_le lo
  have jt:z≤t:=by simpa using le_monomial z1 big (show 1≤2000000 by decide)
  have t1:=z1.trans jt
  have fone:1≤donorScale z:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ z1)
  have fstep:donorScale z≤shrink z:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ z1 (by decide : 5≤16)) (pow_nonneg (by norm_num) _)
  have fcap:=fstep.trans (shrink_range (by linarith only [large] : 128≤z)).2
  have fpos:=zero_lt_one.trans_le fone
  have raw:q^4=h/donorScale z:=by
    dsimp only [q];rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (div_nonneg hp.le fpos.le)]
  have prod:shrink z*q^4=hot:=by
    rw [show shrink z=donorScale z*z^11 by dsimp [shrink,donorScale];ring,raw]
    dsimp only [hot];field_simp
  have fea:=CentralEngineering.parameters large big cp price ep (Real.sqrt_nonneg _) prod highScale
  obtain ⟨_,tq,ahot,_⟩:=amplitude large big highScale.2.1 highScale.2.2.1 (Real.sqrt_nonneg _) prod
  have ah:q^4≤h:=by rw [raw,div_le_iff₀ fpos];simpa only [mul_one] using mul_le_mul_of_nonneg_left fone hp.le
  have fee:=slack baseSize floor price
  refine ⟨fea,fee.2.2.2,?_⟩
  have bound:Real.log h≤19/10*z:=by
    have log:=Real.log_le_log hp hi
    rw [exp_pow,Real.log_exp] at log
    push_cast at log;linarith only [log]
  have cap:Real.log C≤z/100:=by
    have c3:C≤z^3:=price.trans (by nlinarith only [mul_nonneg (show 0≤z-2 by linarith only [large]) (sq_nonneg z)])
    have cs:=c3.trans (le_monomial z1 big (by decide))
    simpa only [Real.log_exp] using Real.log_le_log cp cs
  have wide:=range large hp cp cap bound
  have fp:=fone
  have height:2*donorScale z≤h:=by
    calc
      _ ≤ t*t:=mul_le_mul (by linarith only [jt,large]) (fcap.trans (le_monomial z1 big (by decide))) fpos.le tpos.le
      _ = t^2:=by ring
      _ ≤ t^120:=pow_le_pow_right₀ t1 (by decide)
      _ ≤ h:=lo
  have jp:0<J:=by
    have jl:=(levels_bounds z1).1
    change _≤(J:ℝ) at jl
    exact_mod_cast (show (0:ℝ)<J by linarith only [jl,large])
  let V:=(64*(J:ℝ))^rounds*(2*((2:ℝ)^rounds*(262144*C*z^32)))
  let V':=(4:ℝ)^rounds*(2*((2:ℝ)^rounds*(262144*C*donorScale z)))
  have j1:1≤(J:ℝ):=by exact_mod_cast jp
  have j4:4≤64*(J:ℝ):=by linarith only [j1]
  have comp (d:ℕ):(4:ℝ)^d*(2*((2:ℝ)^d*(262144*C*donorScale z)))≤(64*(J:ℝ))^d*(2*((2:ℝ)^d*(262144*C*z^32))):=by
    have multiple:0≤262144*C:=mul_nonneg (by norm_num) cp.le
    have tw:(0:ℝ)≤2:=by norm_num
    have pn:=pow_nonneg tw d
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) j4 d)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fcap multiple) pn) tw)
      (mul_nonneg tw (mul_nonneg pn (mul_nonneg multiple fpos.le))) (pow_nonneg ((show (0:ℝ)≤4 by norm_num).trans j4) d)
  have vc:V'≤V:=comp rounds
  have vn (d:ℕ):0≤(4:ℝ)^d*(2*((2:ℝ)^d*(262144*C*donorScale z))):=mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (mul_nonneg (by norm_num) cp.le) fpos.le)))
  have non:0≤V':=vn rounds
  have vlim':(16*V'*C)^2≤(16*V*C)^2:=pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) non) cp.le) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vc (by norm_num)) cp.le) 2
  have vlim: (16*V*C)^2≤q:=((loss_poly large cp.le price).2.trans (le_monomial z1 big (by decide))).trans tq
  obtain ⟨T,a,B,bd,mass,base⟩:=SelectedDuration.selected jp fp height (t1.trans tq) raw fee.1 wide fee.2.1 rp (le_max_left 16 C) (le_max_right 16 C) (vlim'.trans vlim)
  have jc:0≤(J:ℝ):=Nat.cast_nonneg _
  have cc:c≤C:=by dsimp only [c];exact sub_le_self _ (by positivity)
  have q1:=t1.trans tq
  have input:0≤A:=pow_nonneg (zero_le_one.trans q1) 4
  have kl:0≤κ:=by
    have b1:1≤2+hot+n+A+C:=by linarith only [mul_pos hp (pow_pos zpos 11),np,input,cp,show hot=h*z^11 from rfl]
    have one:1≤P:=one_le_pow₀ b1
    dsimp only [κ];linarith only [Real.log_nonneg one]
  have af:128*(1+c)*A≤(2:ℝ)^J:=by
    apply le_trans _ wide.le
    have step1:128*(1+c)*A≤256*C*h:=by
      have pr:128*(1+c)≤256*C:=by linarith only [cc,c1]
      exact mul_le_mul pr ah input (by positivity)
    have s:256*C*h≤131072*h*C:=by nlinarith only [mul_nonneg cp.le hp.le]
    have normal:=mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=rounds) (by norm_num : (1:ℝ)≤2)) (show 0≤131072*h*C by positivity)
    exact step1.trans (s.trans (by simpa only [one_mul] using normal))
  refine ⟨fee.2.2.1,cc,one_le_pow₀ q1,af,kl,T,a,B,bd,mass,base.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (CentralFactor.factor large cp.le price) (Nat.cast_nonneg _)) (by positivity)

end LongTails.Proofs.SeparableLogisticIsotonic.CentralSelected
