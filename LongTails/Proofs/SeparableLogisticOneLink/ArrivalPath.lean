import LongTails.Proofs.SeparableLogisticOneLink.Arrival
import LongTails.Proofs.SeparableLogisticOneLink.Execution
import LongTails.Proofs.SeparableLogisticOneLink.TransferThreshold

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
noncomputable section
open SeparableLogisticThreeSampleTime (epochs pairs)
lemma transferPrices {c j B : ℝ} (D:Design c j) (x:X D.δ D.N j) (wide : (10:ℝ)^15≤j)
    (scale : c=10^9*j) (hot:ThermalResolution.heat (resolution D.N j)≤B):
    let w:=physical D.δ D.r D.N j x
    let Q:=resolution D.N j
    let G:=matrix D.δ D.r D.N j c x
    1/(10:ℝ)^9≤G 0 0 ∧ 1/((10:ℝ)^29*c)≤SeparableLogisticMixedPivots.lower D.δ (pairs D.δ 16384) ∧
      21*w.b^2*D.δ+3*Real.exp (-(B/Q))≤(10:ℝ)^23/c^3:=by
  intro w Q G
  let δ:=D.δ
  let N:ℝ:=D.N
  let L:=multiplier D.δ D.r D.N j c x
  have jp:0<j:=by linarith only [wide]
  have cp:0<c:=by rw [scale];positivity
  have np:0<N:=by linarith only [D.hw.size]
  have dp:0<δ:=D.hw.core.pos
  have H:=hardware D.hw x
  have W:=H.2.2.2.2.2.2.2.checked
  have bp:0<w.b:=W.bp
  have k:100*w.b≤1/j:=W.bk
  have bc:100*w.b*j≤1:=(le_div_iff₀ jp).mp k
  have expB:w.b*c≤10^7:=by nlinarith only [bc,congrArg (fun k:ℝ=>w.b*k) scale]
  have fee:=D.hw.pitch.2
  change c*δ≤10^7 at fee
  have cr:δ*(107*N+1)=1:=D.hw.calibrated
  have nc:c≤10^10*N:=by
    have m:=mul_le_mul_of_nonneg_right fee (by positivity : 0≤107*N+1)
    rw [mul_assoc,cr,mul_one] at m
    nlinarith only [m,D.hw.size]
  have qcap:c^3≤Q:=by
    dsimp [Q,resolution]
    change c^3≤10^150*N^2*j
    have p: c^2≤10^20*N^2:=by nlinarith only [pow_le_pow_left₀ cp.le nc 2]
    nlinarith only [mul_le_mul_of_nonneg_right p jp.le,congrArg (fun x:ℝ=>c^2*x) scale,
      mul_nonneg (sq_nonneg N) jp.le]
  have q4:4≤Q:=H.2.2.1
  have qb:Q≤B:=ThermalResolution.above (by linarith only [q4]) hot
  have Bp:0<B:=by linarith only [qb,q4]
  have ta:=ThermalResolution.tail (H:=Q) (T:=1) (by linarith only [q4]) hot (by nlinarith only [q4,sq_nonneg (Q-2)])
  simp only [one_mul,mul_one_div] at ta
  have expCap:3*Real.exp (-(B/Q))*c^3≤1:=by
    have e:= (le_div_iff₀ (by positivity : 0<10*B)).mp ta
    have q:=mul_le_mul_of_nonneg_left (qcap.trans qb) (Real.exp_pos (-(B/Q))).le
    nlinarith only [e,q,mul_nonneg (Real.exp_pos (-(B/Q))).le Bp.le]
  have cub:21*w.b^2*δ*c^3≤21*(10:ℝ)^21:=by
    have a:=pow_le_pow_left₀ (mul_nonneg bp.le cp.le) expB 2
    nlinarith only [mul_le_mul a fee (mul_nonneg cp.le dp.le) (by positivity : 0≤((10:ℝ)^7)^2)]
  have dc:1000≤c*δ:=D.hw.pitch.1
  have tf:=Shooting.tailFloor D.hw.core.pos D.hw.core.tiny
  have core:1/((10:ℝ)^29*c)≤SeparableLogisticMixedPivots.lower D.δ (pairs D.δ 16384):=by
    rw [div_le_iff₀ (by positivity)]
    change 1≤(((1-δ)^2)^(pairs δ 16384)*δ/3)*_
    change 1/(10:ℝ)^31≤((1-δ)^2)^(pairs δ 16384) at tf
    nlinarith only [mul_le_mul tf dc (by norm_num : (0:ℝ)≤1000) (pow_nonneg (sq_nonneg _) _)]
  have self:G 0 0=L+w.Kx*(slope D.N j x)^2:=by
    simp [G,L,matrix,subentry,OneLinkGram.slow,OneLinkGram.tilt,SeparableLogisticMixedRows.gram,w];ring
  refine ⟨?_,core,(le_div_iff₀ (pow_pos cp 3)).mpr ?_⟩
  · have hl:1/(10:ℝ)^9≤L:=H.1
    rw [self];linarith only [hl,mul_nonneg (show 0≤w.Kx from W.kp.le) (sq_nonneg (slope D.N j x))]
  · change (21*w.b^2*δ+3*Real.exp (-(B/Q)))*c^3≤_
    linarith only [cub,expCap,show (21*w.b^2*δ+3*Real.exp (-(B/Q)))*c^3=21*w.b^2*δ*c^3+3*Real.exp (-(B/Q))*c^3 by ring]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (step stoppedStep stopped_of_miss)
open SeparableLogisticTrajectory (point)
open OneLinkMotion (multiplierIndex)
open SeparableLogisticThreeSampleTime (epochs pairs)
open scoped RealInnerProductSpace
noncomputable section
lemma sharpPhysicalPath {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ)
    {c j:ℝ} (eqc:c=(p.R/p.γ)^2) (D:Design c j) (wide:(10:ℝ)^15≤j)
    (scale:c=10^9*j) (η:ℝ) (hot:ThermalResolution.heat (resolution D.N j)≤η*p.R^2/(p.n:ℝ)):
    let B:=η*p.R^2/(p.n:ℝ)
    let J:=sweepLength j
    ∃I:Instance p, ∃a:Fin p.n,
      let y:=fun l=>p.R⁻¹ • LongTails.Setups.SeparableLogisticLossGD.signed I.val l
      let w:=SeparableLogisticTrajectory.weight y B
      1/(10:ℝ)^9≤‖y a‖^2 ∧
      ∀(k:Fin (epochs D.δ))(i:Fin (pairs D.δ 16384)),4≤(i.val:ℝ)*D.δ→
        let t:=OneLinkVisits.coreDate J D.burn k (.pair i true)
        (t-1)+1=t ∧ w (t-1) a≤1/2 ∧ 1/((10:ℝ)^29*c)≤w t a ∧
        (∑l,if l=a then 0 else max (-⟪y l,y a⟫) 0*w (t-1) l)≤10^23/c^3 :=by
  intro B J
  let e:=OneLinkGram.index hn
  obtain ⟨x,I,y,M,sy,eq,step'⟩:=physicalTrace hn rp gp eqc D η hot
  let real:ℕ→Fin 5→ℝ:=fun t i=>⟪point y B t,y (e i)⟫
  have xy:(fun l=>p.R⁻¹ • LongTails.Setups.SeparableLogisticLossGD.signed I.val l)=y:=by
    funext l
    rw [sy l,smul_smul,inv_mul_cancel₀ rp.ne',one_smul]
  refine ⟨I,e 0,?_⟩
  rw [xy]
  have price:=transferPrices D x wide scale hot
  constructor
  · rw [←real_inner_self_eq_norm_sq,eq]
    exact price.1
  intro k i rich
  let t:=OneLinkVisits.coreDate J D.burn k (.pair i true)
  have bounds:=sharpArrival D x wide hot M real (fun i=>by simp [real,point]) (fun t _=>step' t) k i rich
  refine ⟨bounds.1,bounds.2.1,price.2.1.trans bounds.2.2.1,?_⟩
  change (∑l,if l=e 0 then (0:ℝ) else max (-⟪y l,y (e 0)⟫) 0 * SeparableLogisticTrajectory.weight y B (t-1) l)≤_
  rw [←e.sum_comp (fun l=>if l=e 0 then (0:ℝ) else max (-⟪y l,y (e 0)⟫) 0*SeparableLogisticTrajectory.weight y B (t-1) l)]
  have gram (a:Fin 5):⟪y (e a),y (e 0)⟫=matrix D.δ D.r D.N j c x a 0:=eq a 0
  simp only [Equiv.apply_eq_iff_eq,gram]
  exact bounds.2.2.2.2.2.trans price.2.2

open SeparableLogisticOneLink.TransferThreshold (externalDrive thresholdOrSmall)
open SeparableLogisticTrajectory (weight)

def weakArrival {p:Params} (I:Instance p) (c B:ℝ) : Prop :=
  let y:=fun l=>p.R⁻¹ • LongTails.Setups.SeparableLogisticLossGD.signed I.val l
  ∃(s:ℕ)(a:Fin p.n), 1/(10:ℝ)^9≤‖y a‖^2 ∧ weight y B s a≤1/2 ∧
    1/((10:ℝ)^29*c)≤weight y B (s+1) a ∧ externalDrive y B s a≤10^23/c^3

lemma arrivalThreshold {p:Params} {I:Instance p} {c B:ℝ}
    (large:(10:ℝ)^23≤c) (bp:0<B) (h:weakArrival I c B):
    B≤6*10^38*c ∨ c^3*Real.log (c/(2*10^38))≤B*10^23:=by
  obtain ⟨s,a,len,before,after,drive⟩:=h
  have cp:0<c:=by linarith only [large]
  let y:=fun l=>p.R⁻¹ • LongTails.Setups.SeparableLogisticLossGD.signed I.val l
  have dose: (1/(10:ℝ)^29)/c≤weight y B (s+1) a:=by
    simpa only [div_div] using after
  have bound:=thresholdOrSmall y bp cp (by norm_num : 0<1/(10:ℝ)^9)
    (by norm_num : 0<1/(10:ℝ)^29) large s a len before dose drive
  rwa [show 6*c/(1/(10:ℝ)^9*(1/10^29))=6*10^38*c by ring,
    show c*(1/(10:ℝ)^9)*(1/10^29)/2=c/(2*10^38) by ring] at bound

lemma attainWeakArrival {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ)
    {c:ℝ} (eqc:c=(p.R/p.γ)^2) (big:(10:ℝ)^110≤c) (η:ℝ)
    (hot:10^143*c^3*(1+Real.log c)≤η*p.R^2/(p.n:ℝ)):
    ∃I:Instance p, weakArrival I c (η*p.R^2/(p.n:ℝ)):=by
  let j:=c/10^9
  have wide:(10:ℝ)^15≤j:=by dsimp only [j];linarith only [big]
  have scale:c=10^9*j:=by dsimp only [j];ring
  have j0:1000≤j:=by linarith only [wide]
  obtain ⟨D⟩:=design big j0 scale.ge
  have heat:=heatUpper big j0 scale.ge D
  have heq:10^152*c^2*j*(1+Real.log c)=10^143*c^3*(1+Real.log c):=by dsimp only [j];ring
  obtain ⟨I,a,len,path⟩:=sharpPhysicalPath hn rp gp eqc D wide scale η (heat.trans (heq.le.trans hot))
  have rounds:0<epochs D.δ:=by
    by_contra! h
    have z:epochs D.δ=0:=by omega
    have r:=(SeparableLogisticThreeSampleTime.rounds D.hw.core.pos D.hw.core.tiny).1
    rw [z] at r
    norm_num at r
  let P:=pairs D.δ 16384
  have depth:= (SeparableLogisticThreeSampleTime.depth D.hw.core.pos D.hw.core.tiny (show (16384:ℝ)≤16384 by norm_num)).2.2
  change 16384≤(P:ℝ)*(1024*D.δ) at depth
  have pp:0<P:=by
    by_contra! h
    have z:P=0:=by omega
    rw [z] at depth
    norm_num at depth
  let i:Fin P:=⟨P-1,by omega⟩
  have count:i.val+1=P:=by dsimp [i];omega
  have count':(i.val:ℝ)+1=P:=by exact_mod_cast count
  have rich:4≤(i.val:ℝ)*D.δ:=by
    nlinarith only [depth,congrArg (fun z:ℝ=>z*D.δ) count',D.hw.core.tiny]
  obtain ⟨inc,before,after,drive⟩:=path ⟨0,rounds⟩ i rich
  let t:=OneLinkVisits.coreDate (sweepLength j) D.burn (⟨0,rounds⟩:Fin (epochs D.δ)) (.pair i true)
  refine ⟨I,t-1,a,len,before,?_,?_⟩
  · rw [inc]
    exact after
  apply le_trans _ drive
  let y:=fun l=>p.R⁻¹ • LongTails.Setups.SeparableLogisticLossGD.signed I.val l
  let w:=weight y (η*p.R^2/(p.n:ℝ)) (t-1)
  change -(∑ l ∈ Finset.univ.erase a, w l*⟪y l,y a⟫)≤
    ∑ l,if l=a then 0 else max (-⟪y l,y a⟫) 0*w l
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ←Finset.sum_neg_distrib]
  rw [show Finset.univ.filter (fun l=>¬l=a)=Finset.univ.erase a by ext l;simp [ne_eq]]
  apply Finset.sum_le_sum
  intro l _
  rw [show -(w l*⟪y l,y a⟫)=(-⟪y l,y a⟫)*w l by ring]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sigmoid_nonneg _)

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
