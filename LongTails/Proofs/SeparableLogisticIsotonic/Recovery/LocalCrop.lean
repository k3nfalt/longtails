import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.ReceiveOffer
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalResources

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
noncomputable section

lemma lowDisplacement {S E z h H l B T D q : ℝ} (sp : 0<S) (zp : 0<z)
    (hp : 0<H) (hz : H≤z) (hn : 0<h) (dp : 16≤D)
    (small : q≤D^2) (old : S≤(q-D)*h) (hard : q*h≤S+2*z)
    (prior : E≤h*S) (en : B*l=E+z^2) (m : B=S+z)
    (lo : -(B*(l-H))/32≤T) (hi : T≤B*(l-H)/4) :
    let y := T/(2*z-H)
    (-z/4≤y) ∧ y≤z := by
  intro y
  have den : 0<2*z-H := by linarith only [hz,zp]
  have mH := congrArg (fun r:ℝ=>r*H) m
  have d0 : 0≤D := by linarith only [dp]
  have dh : D*h≤2*z := by nlinarith only [old,hard]
  have hcap : h≤z/8 := by nlinarith only [dh,mul_le_mul_of_nonneg_right dp hn.le]
  have eu : E≤4*z^2 := by
    have a1 : S≤q*h := by nlinarith only [old,mul_nonneg d0 hn.le]
    have sq := pow_le_pow_left₀ (mul_nonneg d0 hn.le) dh 2
    nlinarith only [prior,mul_le_mul_of_nonneg_left a1 hn.le,mul_le_mul_of_nonneg_right small (sq_nonneg h),sq]
  have reg : B*(l-H)≤5*z^2 := by nlinarith only [en,eu,mH,mul_nonneg sp.le hp.le,mul_nonneg zp.le hp.le]
  constructor
  · apply (le_div_iff₀ den).mpr
    nlinarith only [lo,reg,mul_le_mul_of_nonneg_left hz zp.le,sq_nonneg z]
  · apply (div_le_iff₀ den).mpr
    by_cases cross : h≤H
    · nlinarith only [hi,en,mH,prior,mul_le_mul_of_nonneg_right cross sp.le,mul_le_mul_of_nonneg_left hz zp.le,sq_nonneg z]
    · have low : H≤z/8 := (le_of_not_ge cross).trans hcap
      nlinarith only [hi,reg,mul_le_mul_of_nonneg_left low zp.le,sq_nonneg z]

lemma splitResponse {H z T b : ℝ} (zp : 0<z) (_hp : 0<H) (hz : H≤z)
    (bn : 0≤b) (lo : -(z*(z-H))/32≤T) (hi : T≤z*(z-H)/4) :
    let y := T/(2*z-H)
    (-z/4≤y) ∧ y≤z ∧ 0≤2*z*b/(2*z-H) ∧ 2*z*b/(2*z-H)≤2*b := by
  intro y
  have den : 0<2*z-H := by linarith only [hz,zp]
  refine ⟨(le_div_iff₀ den).mpr ?_,(div_le_iff₀ den).mpr ?_,div_nonneg (by positivity) den.le,(div_le_iff₀ den).mpr ?_⟩
  · nlinarith only [lo,mul_le_mul_of_nonneg_left hz zp.le,sq_nonneg z]
  · nlinarith only [hi,mul_le_mul_of_nonneg_left hz zp.le,sq_nonneg z]
  · nlinarith only [mul_le_mul_of_nonneg_right hz bn]

lemma premia {S z q H h A : ℝ} (big : 2^20≤A) (zp : 0<z)
    (_hp : 0<H) (hz : H≤z) (rich : A^880≤q)
    (early : A^32*S≤z) (bp : 0<demand S (2*z) h q)
    (d : Dose S (2*z) h q (demand S (2*z) h q)) :
    let b := demand S (2*z) h q
    let ν := 2*z*b/(2*z-H)
    0≤ν ∧ ν≤(2^15/A^456)*(z/2) ∧ ν≤z/8 := by
  intro b ν
  have p : 0<A := by linarith only [big]
  have den : 0<2*z-H := by linarith only [hz,zp]
  have bonus : ν≤2*b := (div_le_iff₀ den).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hz bp.le])
  have shape := unmarked_power big (by linarith only [zp]:0<2*z) bp.le rich
    (show A^32*S≤2*z by linarith only [early,zp]) d
  have bill : ν≤(2^15/A^456)*(z/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos p 456)]
    nlinarith only [shape,mul_le_mul_of_nonneg_left bonus (pow_nonneg p.le 456)]
  refine ⟨div_nonneg (by positivity) den.le,bill,bill.trans ?_⟩
  have strong := pow_le_pow_right₀ (show 1≤A by linarith only [big]) (show 1≤456 by decide)
  simp only [pow_one] at strong
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (pow_pos p 456) (by norm_num : (0:ℝ)<8)]
  nlinarith only [mul_le_mul_of_nonneg_right (big.trans strong) zp.le,zp.le]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (Pair actuals originals transfer)
noncomputable section

lemma cropAt (stack : List Block) {S z h q K U y : ℝ} {J : ℕ}
    (sp : 0<S) (zp : 1/2≤z) (hn : 0≤h) (qp : 0<q)
    (bp : 0<demand S (2*z) h q) (dose : Dose S (2*z) h q (demand S (2*z) h q))
    (small : 32*demand S (2*z) h q≤z) (long : z≤S)
    (lo : 31*S≤32*blockMass stack) (hi : blockMass stack≤2*S)
    (energy : blockEnergy stack≤h*blockMass stack) (slack : q*(h*blockMass stack-blockEnergy stack)≤4*S*z)
    (low : -z/4≤y) (high : y≤z)
    (ord : ordered stack) (old : funded stack U) (cash : rent stack≤q) (room : q+12≤U)
    (bounds : ∀X∈stack,1≤X.tree.height ∧ X.tree.height≤h)
    (kn : 1≤K) (qk : q≤K) (space : demand S (2*z) h q≤RawHardware.seed K*((2:ℝ)^(J+1)-1)) :
    let b := demand S (2*z) h q
    let share := 1-b/blockMass stack
    ∃ (B : Block) (x rad : ℝ) (t : ℕ), 7/8≤share ∧ share≤1 ∧ 0<t ∧ t≤J+1 ∧
      RawHardware.seed K/3≤x ∧ x≤RawHardware.seed K ∧ MixedPilot.mass x t=b ∧ 0<rad ∧ rad≤1 ∧
      B.tree.word=(word stack).map (fun p=>(share*p.1,p.2))++Motif.word (MixedPilot.raw x) (fun _=>1) 0 t++[(z+y,rad)] ∧
      B.tree.mass=blockMass stack+(z+y) ∧ B.tree.energy=blockEnergy stack+z^2+2*z*y ∧ B.tree.fee≤U := by
  intro b share
  have pp : 0<blockMass stack := by linarith only [sp,lo]
  have num : b/blockMass stack≤1/8 := (div_le_iff₀ pp).mpr (by change 32*b≤z at small;linarith only [small,long,lo,sp.le])
  have l : 7/8≤share := by dsimp only [share];linarith only [num]
  have u : share≤1 := sub_le_self _ (div_nonneg bp.le pp.le)
  have bp2 : 0<share := by linarith only [l]
  have one : share*blockMass stack+b=blockMass stack := by
    dsimp only [share];rw [sub_mul,one_mul,div_mul_cancel₀ _ pp.ne'];ring
  have grain := (RawHardware.funding (h:=h) kn qp qk zp sp.le).1
  obtain ⟨x,t,tp,tu,xl,xu,dm,_,_⟩ := RawHardware.fixedDyad kn grain (le_refl b) space
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne'
  have xp : 0<x := (div_pos (RawHardware.width kn).1 (by norm_num : (0:ℝ)<3)).trans_le xl
  obtain ⟨B,rad,rp,ru,w,m,e,fee⟩ := PilotFrontier.Frozen.scaledCrop stack sp (by linarith only [zp]:0<z) hn qp
    bp bp2 u one small dose hi energy slack low (by linarith only [high,zp]) ord old cash room xp
    (fun X hx=>(xu.trans (RawHardware.width kn).2.2).trans (by nlinarith only [mul_le_mul_of_nonneg_left (bounds X hx).1 bp2.le,l]))
    (fun X hx=>(bounds X hx).2) dm
  exact ⟨B,x,rad,k+1,l,u,tp,tu,xl,xu,dm,rp,ru,w,m,e,fee⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.LowLocal
open Motif Weighted Seal PilotFrontier Octave
noncomputable section
lemma deployForests {A U R:ℝ} {J:ℕ} (big:(2:ℝ)^20≤A) (amp:U≤(2:ℝ)^J)
    (rn:0≤R) (p:ℕ→ℝ) (pp:∀i,0<p i) (raw:∀i,1/2≤p i)
    (maxRaw:∀i,2*p i≤U) (rise:∀i,p (i+1)≤R*p i) :
    ∃b:Sizes, (∀s n k,0<n → 0≤k → k≤A^880 → tests p (eOne p) s (n+1) k →
      Nonempty (Prepared p (eOne p) s n (k+(2^83*A^440+2)) b)) ∧ 1/(204800*A^66)≤b.base ∧
      b.ratio=2*(A^880+2) ∧ b.jump≤2^17*(A^880+R+1)^2 ∧
      (b.steps:ℝ)≤J+4*A^11+7 := by
  let s:=A^11
  have a1:1≤A:=by linarith only [big]
  have sl:512≤s:=by
    have r:=pow_le_pow_right₀ a1 (show 1≤11 by decide)
    dsimp [s];simp only [pow_one] at r;linarith only [r,big]
  obtain ⟨N,down,up,count⟩:=stageDepth sl
  let design:Design:=⟨s,N,U,R,J,sl,down,up,amp,rn⟩
  let cfg:=shell (design.stage 0 (Nat.zero_le _)) (design.s^80)
  have tu : (design.stage 0 (Nat.zero_le _)).U=U := by
    change 2^0*U=U;simp
  have G:=resources design
  change _≤cfg.base ∧ cfg.ratio=_ ∧ cfg.jump≤_ ∧ cfg.steps=_ at G
  have h80 : design.s^80=A^880 := by change (A^11)^80=_;rw [←pow_mul]
  have h40 : design.s^40=A^440 := by change (A^11)^40=_;rw [←pow_mul]
  have h6 : design.s^6=A^66 := by change (A^11)^6=_;rw [←pow_mul]
  have tar : 2*(2^82*design.s^40)+2=2^83*A^440+2 := by rw [h40];ring
  have designR : design.R=R:=rfl
  have designJ : design.J=J:=rfl
  have designN : design.N=N:=rfl
  have Ns : (N:ℝ)≤2*s := by
    have lp := Real.log_le_sub_one_of_pos (by linarith only [sl] : 0<s)
    linarith only [count,lp]
  refine ⟨cfg,?_,?_,?_,?_,?_⟩
  · intro t j k jp kn small src
    have out := every design p pp raw (tu ▸ maxRaw) rise kn (small.trans_eq h80.symm) t j jp src
    change Nonempty (Prepared p (eOne p) t j (k+(2*(2^82*design.s^40)+2)) cfg) at out
    simpa only [tar] using out
  · simpa only [h6] using G.1
  · simpa only [h80] using G.2.1
  · simpa only [h80,designR] using G.2.2.1
  · rw [G.2.2.2,designJ,designN]
    push_cast
    change _ ≤ (J:ℝ)+4*s+7
    linarith only [Ns]

end
end LogisticRenewal.PilotLedger.LowLocal

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (actuals originals transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma spanFloor {s m : ℕ} {l : List Block} (sp : PilotFrontier.Span a (fun i=>a i^2) s l m)
    (amp : ∀i,1≤a i) : ∀B∈l,1≤B.tree.height := by
  induction sp with
  | empty => simp
  | @add l m k X _ seg ih =>
    intro B h
    rcases List.mem_cons.mp h with rfl|tail
    · rw [B.attained,le_div_iff₀ B.mass_pos,one_mul,seg.mass,seg.energy]
      exact Finset.sum_le_sum (fun i _=>by
        have lo := amp (s+m+i)
        change a (s+m+i)≤(a (s+m+i))^2
        nlinarith only [mul_le_mul_of_nonneg_right lo (by linarith only [lo]:0≤a (s+m+i))])
    · exact ih _ tail

include pos in
lemma lowPaidFront {s m : ℕ} {q h D Δ U : ℝ} {b : Sizes}
    (data : AtLast a (fun i=>a i^2) s m q h) (dp : 0≤D) (amp : ∀i,1≤a i)
    (src : tests a (fun i=>a i^2) s (m+1) (q-D))
    (pre : Prepared a (LowLocal.eOne a) s m (q-D+Δ) b) (room : q+Δ≤U) :
    let stack := pre.parts
    let S := roll a s m
    let E := roll (fun i=>a i^2) s m
    blockMass stack=S ∧ blockEnergy stack=E ∧ funded stack U ∧ rent stack≤q ∧
      (∀X∈stack,1≤X.tree.height ∧ X.tree.height≤h) ∧
      blockEnergy stack≤h*blockMass stack ∧ q*(h*blockMass stack-blockEnergy stack)≤4*S*a (s+m) := by
  intro stack S E
  have one : LowLocal.eOne a=(fun i=>a i^2) := by funext i;simp [LowLocal.eOne,pulseEnergy]
  have ss : PilotFrontier.Span a (fun i=>a i^2) s stack m := one ▸ pre.span
  have lim := ss.upper pos pre.decreasing data.prior
  have orig := ss.totals
  have bill := ss.strip pos (fun i=>sq_pos_of_pos (pos i)) pre.decreasing (t:=0)
    (fun X _ j hj=>by obtain rfl := Nat.eq_zero_of_le_zero hj;simp [roll]) (by simpa using src)
  have cash : rent stack≤q := by linarith only [bill.2,dp]
  have en := roll_pos (fun i=>a i^2) (fun i=>sq_pos_of_pos (pos i)) s data.nonempty
  have sp : 0<S := roll_pos a pos s data.nonempty
  have Epos : 0<blockEnergy stack := orig.2 ▸ en
  have yn := (PilotFrontier.Frozen.rentSquare stack).trans (mul_le_mul_of_nonneg_right cash Epos.le)
  have hard := data.hard.le
  have old := data.prior m le_rfl
  refine ⟨orig.1,orig.2,PilotLedger.fundedLarger pre.price (by linarith only [room,dp]),cash,
    fun X hx=>⟨spanFloor ss amp X hx,lim X hx⟩,?_,?_⟩
  · rw [orig.1,orig.2];exact old
  · rw [orig.1,orig.2] at yn ⊢
    change q*h≤S+2*a (s+m) at hard
    change S^2≤q*E at yn
    change q*(h*S-E)≤4*S*a (s+m)
    nlinarith only [mul_le_mul_of_nonneg_right hard sp.le,yn,mul_nonneg sp.le (pos (s+m)).le]

lemma lowCropShape (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {s m : ℕ} {q h D Δ U K : ℝ} {cfg : Sizes} {J : ℕ}
    (dom : f.domain=span s (m+1) q) (beg : f.beginning=s) (atom : f.kind=.atom)
    (emp : parts.localRows=[]) (data : AtLast a (fun i=>a i^2) s m q h)
    (ready : Ready a pos C D f.domain) (dp : 2^40≤D) (smallQ : q≤D^2)
    (long : a (s+m)<roll a s m) (amp : ∀i,1≤a i) (bal : p.Balance) (good : sound r L)
    (pre : Prepared a (LowLocal.eOne a) s m (q-D+Δ) cfg)
    (fees : rent (r.blocks (parts.older++p.step.rest))+q+Δ+12≤U) (free : 0≤Δ)
    (kn : 1≤K) (qk : q≤K) (space : demand (roll a s m) (2*a (s+m)) h q≤RawHardware.seed K*((2:ℝ)^(J+1)-1)) :
    let S := roll a s m
    let z := a (s+m)
    let b := demand S (2*z) h q
    let T := transfer (r.rows p.step.gone) p.height
    let y := T/(2*z-p.height)
    let share := 1-b/S
    ∃ (gift : Offer p parts r y U) (x rad : ℝ) (t : ℕ), 7/8≤share ∧ share≤1 ∧ 0<t ∧ t≤J+1 ∧
      RawHardware.seed K/3≤x ∧ x≤RawHardware.seed K ∧ MixedPilot.mass x t=b ∧ 0<rad ∧ rad≤1 ∧
      gift.core.tree.word=(word pre.parts).map (fun v=>(share*v.1,v.2))++Motif.word (raw x) (fun _=>1) 0 t++[(z+y,rad)] ∧
      -z/4≤y ∧ y≤z ∧ r.delta p.step.gone+y=p.mixChange r := by
  intro S z b T y share
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have last : f.domain.stop-1=s+m := by omega
  have src := (show Ready a pos C D (span s (m+1) q) from dom ▸ ready).source
  simp only [span,Nat.add_sub_cancel_left] at src
  let E := roll (fun i=>a i^2) s m
  have mass : p.atom.tree.mass=S+z := by
    rw [Page.atom,p.point.source.mass,beg,stop,Nat.add_sub_cancel_left];exact Finset.sum_range_succ ..
  have en : p.atom.tree.energy=E+z^2 := by
    rw [Page.atom,p.point.source.energy,beg,stop,Nat.add_sub_cancel_left];exact Finset.sum_range_succ ..
  have read : reading (pos:=pos) f=z := by
    have wide : ¬p.atom.tree.mass≤2*z := by rw [mass];change z<S at long;linarith only [long]
    unfold reading;rw [atom,last];exact ite_eq_right wide
  have hp : 0<p.height := p.step.head.block.height_pos
  have hz : p.height≤z := bal.slope.trans ((readingAbove f p.point).trans read.le)
  have sp : 0<S := roll_pos a pos s data.nonempty
  have zp : 0<z := pos _
  have old := (div_le_iff₀ data.positive).mp (old_room _ _ s m data.positive src (data.prior m le_rfl))
  have be : p.atom.tree.mass*p.atom.tree.height=E+z^2 := by
    rw [mul_comm,←PilotFrontier.Frozen.heightWork];exact en
  have transferRoom := p.weightRoom r bal (p.poppedWidth r good)
  obtain ⟨yl,yu⟩ := lowDisplacement sp zp hp hz data.positive (by linarith only [dp]:16≤D) smallQ old
    data.hard.le (data.prior m le_rfl) be mass transferRoom.1 transferRoom.2
  obtain ⟨bp,dq,ds,tiny⟩ := hardDose data (dom ▸ ready) dp
  have qp : 0<q := by linarith only [dp,dq]
  let U₀ := U-rent (r.blocks (parts.older++p.step.rest))
  obtain ⟨mm,ee,pd,cash,range,below,slack⟩ := lowPaidFront (pos:=pos) data (show 0≤D by linarith only [dp]) amp src pre
    (show q+Δ≤U₀ by dsimp only [U₀];linarith only [fees])
  obtain ⟨B,x,rad,t,kl,ku,tp,tu,xl,xu,dm,rp,ru,w,wm,we,fee⟩ := cropAt pre.parts sp
    (show 1/2≤z by have u : 1≤z := amp _;linarith only [u]) data.positive.le qp bp ds tiny long.le
    (by rw [mm];change 31*S≤32*S;linarith only [sp]) (by rw [mm];change S≤2*S;linarith only [sp])
    below slack yl yu pre.decreasing pd cash (by dsimp only [U₀];linarith only [fees,free]) range kn qk space
  have de : 0<2*z-p.height := by linarith only [hp,hz]
  have ex : y*(2*z-p.height)=T := div_mul_cancel₀ _ de.ne'
  have m0 : blockMass (r.blocks parts.localRows)=0 := by rw [emp];rfl
  have e0 : blockEnergy (r.blocks parts.localRows)=0 := by rw [emp];rfl
  rw [mm] at kl ku w wm;rw [ee] at we
  refine ⟨⟨B,?_,?_,?_⟩,x,rad,t,kl,ku,tp,tu,xl,xu,dm,rp,ru,w,yl,yu,?_⟩
  · rw [m0,zero_add,mass,wm];ring
  · rw [e0,zero_add,en,we];change E+z^2+2*z*y=E+z^2+T+p.height*y;nlinarith only [ex]
  · change B.tree.fee≤U₀ at fee;dsimp only [U₀] at fee;linarith only [fee]
  · exact ((congrArg (fun t=>r.delta p.step.gone+T/(2*t-p.height)) read).symm).trans (p.transferEq r bal).symm

end
end LogisticRenewal.PilotLedger.Snapshot
