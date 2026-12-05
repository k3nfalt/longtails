import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceLength
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceRegister
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.RestoredOffer
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalCrop
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.DonorOffer

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif RawHardware PilotFrontier MixedPilot
noncomputable section
variable {a : ℕ→ℝ} {tags : PriceTags} {w : List (ℝ×ℝ)}
  {s h t : ℕ} {K x rad v share b : ℝ} {j : ℕ}

lemma paidTail (k1:1≤K) (amp : ∀i,1/2≤a i) (old : EdgeSpan a K s h w)
    (origins : Live tags (seed K/3) s h h w) (before:h<t) (start:s≤h)
    (crop : ∀ (i : ℕ), (s ≤ i) → (i < h) → tags.cost i h+(1-share)≤tags.cost i t)
    (shareLow : 3/4≤share) (shareHigh:share≤1)
    (grain:seed K/3≤x) (xu:x≤seed K) (jn:0<j) (massEq : MixedPilot.mass x j=b)
    (funds:2*v≤16*K*b) (low:a (t-1)/(8*K)≤v) (high:v≤8*K*a (t-1)) :
    let W := w.map (fun v=>(share*v.1,v.2))++Motif.word (raw x) (fun _=>1) 0 j++[(v,rad)]
    sourceEdge a K s t W ∧ Live tags (seed K/3) s t t W ∧ W.length=w.length+j+1 := by
  intro W
  have seedp : 0<seed K/3 := div_pos (width k1).1 (by norm_num)
  refine ⟨old.ramp k1 amp (seedp.trans_le grain) xu jn massEq funds low high shareLow shareHigh,?_,?_⟩
  · have live := origins.crop seedp.le (show 0≤share by linarith only [shareLow]) shareHigh crop
    have res := (live.future seedp.le le_rfl before.le le_rfl).addFresh seedp.le (start.trans_lt before)
      (freshFloor k1 (amp (t-1)) grain low (d:=rad) (t:=j))
    simpa only [W,List.append_assoc] using res
  · simp [W,Motif.word,Nat.add_assoc]

lemma savedTail (k1:1≤K) (amp : ∀i,1/2≤a i) (old : EdgeSpan a K s h w)
    (prior:t≥h) (start:s<t) (origins : Live tags (seed K/3) s h t w)
    (grain:seed K/3≤x) (xu:x≤seed K) (jn:0<j) (massEq : MixedPilot.mass x j=b)
    (funds:2*v≤16*K*b) (low:a (t-1)/(8*K)≤v) (high:v≤8*K*a (t-1)) :
    let W := w++Motif.word (raw x) (fun _=>1) 0 j++[(v,rad)]
    sourceEdge a K s t W ∧ Live tags (seed K/3) s t t W ∧ W.length=w.length+j+1 := by
  intro W
  have seedp : 0<seed K/3 := div_pos (width k1).1 (by norm_num)
  refine ⟨old.uncropped k1 amp (seedp.trans_le grain) xu jn massEq funds low high,?_,?_⟩
  · have res := (origins.future seedp.le le_rfl prior le_rfl).addFresh seedp.le start
      (freshFloor k1 (amp (t-1)) grain low (d:=rad) (t:=j))
    simpa only [W,List.append_assoc] using res
  · simp [W,Motif.word,Nat.add_assoc]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
open PilotFrontier.Frozen (stream actuals originals)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

structure HardwareAt (a : ℕ→ℝ) (pos : ∀i,0<a i) (tags : PriceTags) (K : ℝ)
    (all : List Site) (r : Register) (j : ℕ) : Prop where
  origin : tagged a pos tags (seed K/3) all r j
  edges : datedLaw a pos (sourceEdge a K) all r j

def Finished (tags : PriceTags) (a : ℕ→ℝ) (K : ℝ) (s t : ℕ) (w : List (ℝ×ℝ)) :=
  sourceEdge a K s t w ∧ Live tags (seed K/3) s t t w

lemma cropNumerics {S z q K b y : ℝ} (sp:0<S) (zp:0<z) (k1:1≤K) (qk:q≤K)
    (linear : 64*(S+2*z)≤q*b) (bp : 0<b) (yl : -z/4≤y) (yu:y≤z) :
    z/(8*K)≤z+y ∧ z+y≤8*K*z ∧ 2*(z+y)≤16*K*b :=
  cropLast zp k1 qk bp (by linarith only [linear,sp,zp])
    (by linarith only [yl,zp]) (by linarith only [yu,zp])

lemma Page.cropHardware {sites : List Site} {r : Register} {tags : PriceTags} {K A : ℝ}
    (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (date : boundary sites f.beginning)
    (mem : f∈sites) (old : Aligned pos f.beginning L) (measure : measurable L)
    (ok : HardwareAt a pos tags K sites r f.beginning) (tagEq : tags.cost=spent a A sites)
    (amp : ∀i,1≤a i) (k1:1≤K) (rise : ∀i,a (i+1)≤K*a i)
    {s m j : ℕ} {q h D x rad y : ℝ} (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m)
    (quiet : f.kind=.step) (long : A^330*a (s+m)≤roll a s m)
    (data : AtLast a (fun i=>a i^2) s m q h) (ready : Ready a pos C D f.domain) (dp:2^40≤D)
    (good : sound r L) (qk:q≤K) (grain : seed K/3≤x) (xu:x≤seed K) (jp:0<j)
    (eq : MixedPilot.mass x j=demand (roll a s m) (2*a (s+m)) h q)
    (yl : -a (s+m)/4≤y) (yu : y≤a (s+m)) :
    let b := demand (roll a s m) (2*a (s+m)) h q
    let share := 1-b/blockMass (r.blocks parts.localRows)
    let W := (word (r.blocks parts.localRows)).map (fun u=>(share*u.1,u.2))++
      Motif.word (raw x) (fun _=>1) 0 j++[(a (s+m)+y,rad)]
    7/8≤share → share≤1 →
    Finished tags a K f.domain.s f.domain.stop W ∧ W.length=(word (r.blocks parts.localRows)).length+j+1 := by
  intro b share W low high
  have start : f.domain.s=s := congrArg Span.s dom
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have sp:=roll_pos a pos s data.nonempty
  have src : Ready a pos C D (span s (m+1) q) := dom ▸ ready
  obtain ⟨bp,dq,paid,_⟩:=hardDose data src dp
  have qp:0<q:=by linarith only [dq,dp]
  have endI : f.domain.stop-1=s+m := by omega
  have zpos:=pos (s+m)
  have ⟨ll,hh,ff⟩:=cropNumerics sp zpos k1 qk paid.linear bp yl yu
  have sw:= (p.partEdges k1 rise parts old measure date ok.edges).2
  have seedp : 0≤seed K/3 := div_nonneg (width k1).1.le (by norm_num)
  have live:=(p.oldTags seedp parts old measure date ok.origin).2
  have ww := r.width L good
  have ws : PilotFrontier.Frozen.corridor (r.rows parts.localRows) := by
    intro B hb
    apply ww B
    have split : L=parts.localRows++(parts.older++p.step.rest) := p.step.split.trans (by rw [parts.popped,List.append_assoc])
    have dup := congrArg r.rows split
    rw [r.append] at dup
    exact dup ▸ List.mem_append_left _ hb
  have dollar := (PilotFrontier.Frozen.massBounds _ ws).1
  have pool : originals (r.rows parts.localRows)=stream a pos s [] m := by
    rw [r.original,parts.inner,start,beg,Nat.add_sub_cancel_left]
  rw [pool,(PilotFrontier.Frozen.streamSpan a pos s m).1.totals.1] at dollar
  have fees (i : ℕ) (li : f.domain.s ≤ i) (ui : i < f.beginning) :
      tags.cost i f.beginning+(1-share)≤tags.cost i f.domain.stop := by
    have fee := eligibleCharge (pos:=pos) sites mem A i s m dom quiet ⟨by omega,by omega⟩ sp data.positive qp long
      data.hard.le (show 31*roll a s m/32≤blockMass (r.blocks parts.localRows) by
        change 31*roll a s m≤32*blockMass (r.blocks parts.localRows) at dollar;linarith only [dollar])
    rw [tagEq,beg,stop]
    convert fee using 1
    dsimp only [share,b]
    ring
  have amp' i : 1/2≤a i := by linarith only [amp i]
  have hit:=paidTail (rad:=rad) k1 amp' sw live (by omega : f.beginning<f.domain.stop)
    (by omega : f.domain.s≤f.beginning) fees (by linarith only [low]) high grain xu jp eq ff (by simpa only [endI] using ll) (by simpa only [endI] using hh)
  exact ⟨⟨hit.1,hit.2.1⟩,hit.2.2⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif RawHardware PilotFrontier MixedPilot
open PilotFrontier.Frozen (actuals stream originals)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma smallDemand {A S z q h b : ℝ} (big:2^30≤A) (sp:0<S) (zp:0<z)
    (hp:0<h) (bp:0≤b) (rich:A^880≤q) (near:z≤A^32*S) (far:S≤A^330*z)
    (hard:q*h≤S+2*z) (dose : Dose S (2*z) h q b) :
    b≤S/32 := by
  have bn := (reserve (show 2^20≤A by linarith only [big]) sp zp hp bp rich near far hard dose).1
  have satu : 1/(32*A^32)≤1 := (div_le_one (by positivity)).mpr (by
    have a1 : 1≤A := by linarith only [big]
    linarith only [one_le_pow₀ a1 (n:=32)])
  have amt := (div_le_one (lt_min sp zp)).mp (bn.trans satu)
  change 512*b≤min S z at amt;linarith only [amt,min_le_left S z,bp]

lemma Page.donorHardware {sites : List Site} {r : Register} {tags : PriceTags} {K A : ℝ}
    (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s)
    {s m k j : ℕ} {q h D x rad y v : ℝ} (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m)
    (prior:k≤m) (date : boundary sites (s+k)) (ok : HardwareAt a pos tags K sites r f.beginning)
    (cut : stream a pos 0 [] (s+k)=stream a pos s [] k++stream a pos 0 [] s)
    (keepWidth : PilotFrontier.Frozen.corridor (r.sectionRows a pos s k))
    (short : roll a s k≤roll a s m/3) (good : sound r L)
    (amp : ∀i,1≤a i) (k1:1≤K) (rise : ∀i,a (i+1)≤K*a i)
    (mrk : marked a A s m) (big : 2^30≤A) (rich : A^880≤q)
    (data : AtLast a (fun i=>a i^2) s m q h) (ready : Ready a pos C D f.domain) (dp:2^40≤D)
    (qk:q≤K) (grain : seed K/3≤x) (xu:x≤seed K) (jp:0<j)
    (mp : 0<MixedPilot.mass x j) (slim : MixedPilot.mass x j≤roll a s m/32)
    (ramp : 16*(roll a s m+a (s+m))≤q*MixedPilot.mass x j)
    (yl : 3*a (s+m)/4≤a (s+m)+y) (yu : a (s+m)+y≤2*a (s+m)) :
    let S:=roll a s m
    let z:=a (s+m)
    let b:=demand S (2*z) h q
    let keep:=r.sectionRows a pos s k
    let W:=word (actuals keep)++Motif.word (raw x) (fun _=>1) 0 j++[(v,rad)]
    v=blockMass (r.blocks parts.localRows)+b+(z+y)-min S z/128-blockMass (actuals keep)-MixedPilot.mass x j →
    Finished tags a K f.domain.s f.domain.stop W ∧ W.length=(word (actuals keep)).length+j+1 := by
  intro S z b keep W eq
  have start : f.domain.s=s := congrArg Span.s dom
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have endI : f.domain.stop-1=s+m := by omega
  have sp:0<S:=roll_pos a pos s data.nonempty
  have zp:0<z:=pos _
  obtain ⟨bp,dq,dose,_⟩:=hardDose data (dom ▸ ready) dp
  have ds:=smallDemand big sp zp data.positive bp.le rich mrk.1 mrk.2 data.hard.le dose
  have ws : PilotFrontier.Frozen.corridor (r.rows parts.localRows) := by
    intro B hb;apply r.width L good B
    have eqn : L=parts.localRows++(parts.older++p.step.rest) := p.step.split.trans (by rw [parts.popped,List.append_assoc])
    have h:=congrArg r.rows eqn;rw [r.append] at h;exact h ▸ List.mem_append_left _ hb
  have mass := PilotFrontier.Frozen.massBounds _ ws
  have pool : originals (r.rows parts.localRows)=stream a pos s [] m := by
    rw [r.original,parts.inner,start,beg,Nat.add_sub_cancel_left]
  rw [pool,(PilotFrontier.Frozen.streamSpan a pos s m).1.totals.1] at mass
  change 31*S≤32*blockMass (r.blocks parts.localRows) ∧ 4*blockMass (r.blocks parts.localRows)≤5*S at mass
  obtain ⟨_,_,nn,half⟩:=donorMass data r prior short amp keepWidth
  have fit : S≤K*z := mrk.2.trans (mul_le_mul_of_nonneg_right
    (((pow_le_pow_right₀ (show 1≤A by linarith only [big]) (show 330≤880 by decide)).trans rich).trans qk) zp.le)
  obtain ⟨ll,hh,ff⟩:=sparseProxy sp.le zp k1 qk (by linarith only [mass.1]) (by linarith only [mass.2,sp])
    bp.le ds yl yu (div_nonneg (le_min sp.le zp.le) (by norm_num)) (by linarith only [min_le_left S z,sp] : min S z/128≤S/64)
    nn half mp slim ramp eq fit
  have early:s+k≤f.beginning := by omega
  have seedp := (div_pos (width k1).1 (by norm_num : (0:ℝ)<3)).le
  have origins:=tagSnapshot seedp rfl early date ok.origin cut
  have live:=origins.future seedp le_rfl le_rfl (by omega : f.beginning≤f.domain.stop)
  have edges:=r.snapshotEdges k1 rise s k early date ok.edges cut
  have amp' i : 1/2≤a i := by linarith only [amp i]
  have hit:=savedTail (rad:=rad) k1 amp' edges (by omega : s+k≤f.domain.stop) (by omega : s<f.domain.stop)
    live grain xu jp rfl ff (by simpa only [endI] using ll) (by simpa only [endI] using hh)
  rw [start]
  exact ⟨⟨hit.1,hit.2.1⟩,hit.2.2⟩
end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
noncomputable section
variable {a e : ℕ→ℝ} {tags : PriceTags} {q h Q K x rad y sh : ℝ} {cfg : Sizes}
  {s m j : ℕ}

lemma lowCropHardware (amp : ∀i,1≤a i) (k1:1≤K) (qk:q≤K)
    (base:1/K≤cfg.base) (ratio:cfg.ratio≤K) (ratioPos:0<cfg.ratio) (inner:cfg.jump≤K)
    (pre : Prepared a e s m Q cfg) (mp:0<m)
    (shlo:7/8≤sh) (shhi:sh≤1) (grain : seed K/3≤x) (xu:x≤seed K) (jp:0<j)
    (eq : MixedPilot.mass x j=demand (roll a s m) (2*a (s+m)) h q)
    (lin : 64*(roll a s m+2*a (s+m))≤q*demand (roll a s m) (2*a (s+m)) h q)
    (yl : -a (s+m)/4≤y) (yu : y≤a (s+m)) :
    let w := (word pre.parts).map (fun u=>(sh*u.1,u.2))
    let W := w++Motif.word (raw x) (fun _=>1) 0 j++[(a (s+m)+y,rad)]
    Finished tags a K s (s+(m+1)) W ∧ W.length=(word pre.parts).length+j+1 ∧
      m+j+1≤W.length ∧ W.length≤m*cfg.steps+j+1 := by
  intro w W
  have ap i : 0<a i := by linarith only [amp i]
  have sp:=roll_pos a ap s mp
  have n0:=pre.output.length_min
  have n1:=pre.output.length_max
  obtain ⟨shape,floor⟩:=lowShape k1 (ap s).le (ap (s+(m-1))).le base ratio ratioPos inner
    (show 3/4≤sh by linarith only [shlo]) (show sh≤9/8 by linarith only [shhi])
    (fun x hx=>(pre.output.dose x hx).1) pre.output.edges
  have vpos := (div_pos (width k1).1 (by norm_num : (0:ℝ)<3)).trans_le grain
  have dosePos := eq ▸ (MixedPilot.prices vpos (Nat.zero_le j) jp).1
  have ⟨ll,hh,ff⟩:=cropNumerics sp (ap _) k1 qk lin dosePos yl yu
  have edge : EdgeSpan a K s (s+m) w := Or.inr ⟨by omega,by
    change Anchored K (a s) (a (s+m-1)) w
    simpa only [show s+m-1=s+(m-1) by omega] using shape⟩
  have now:=bornFloor tags (div_nonneg (width k1).1.le (by norm_num)) s (s+m) (s+(m+1))
    (by omega) w floor
  have amp' i : 1/2≤a i := by linarith only [amp i]
  have hit:=savedTail (rad:=rad) k1 amp' edge (by omega : s+m≤s+(m+1)) (by omega : s<s+(m+1))
    now grain xu jp eq ff (by simpa only [show s+(m+1)-1=s+m by omega] using ll)
    (by simpa only [show s+(m+1)-1=s+m by omega] using hh)
  have len : W.length=(word pre.parts).length+j+1 := by simpa only [w,W,List.length_map] using hit.2.2
  exact ⟨⟨hit.1,hit.2.1⟩,len,by omega,by omega⟩

end
end LogisticRenewal.PilotLedger.Snapshot
