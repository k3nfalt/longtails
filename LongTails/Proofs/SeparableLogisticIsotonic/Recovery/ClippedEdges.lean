import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.RestoredEdges
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.RegisteredSelection
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PriceDecision

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware
open PilotFrontier.Frozen (actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma HardwareAt.initial (r : Register) (tags : PriceTags) (K : ℝ) (sites : List Site) :
    HardwareAt a pos tags K sites r 0 := ⟨taggedZero _ _ _ _,datedZero _ _ _⟩

lemma HardwareAt.paste {K : ℝ} {r : Register} {tags : PriceTags} {sites : List Site}
    (k1 : 1≤K) (rise : ∀i,a (i+1)≤K*a i) (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s)
    (old : Aligned pos f.beginning L) (meas : measurable L) (date : boundary sites f.beginning)
    (memo : HardwareAt a pos tags K sites r f.beginning) (time : f.domain.s<f.domain.stop)
    {w core : List (ℝ×ℝ)} (eq : w=word (r.blocks parts.older)++core)
    (coreProof : Finished tags a K f.domain.s f.domain.stop core) :
    Finished tags a K p.step.head.left f.domain.stop w :=
  ⟨p.joinEdge k1 rise parts old meas date memo.edges eq time coreProof.1,
    p.finishTags (div_nonneg (width k1).1.le (by norm_num)) parts old meas date memo.origin eq coreProof.2⟩

lemma HardwareAt.write {tags : PriceTags} {K : ℝ} {r : Register} {sites : List Site} (time : Timed 0 sites n)
    (mem : f∈sites) (p : Page n a C pos f L) (v : Saved p.step.head.block)
    (old : Aligned pos f.beginning L) (meas : measurable L) (memo : HardwareAt a pos tags K sites r f.beginning)
    (out : Finished tags a K p.step.head.left f.domain.stop v.cell.tree.word) :
    HardwareAt a pos tags K sites (r.write p.id p.step.head.block v) f.domain.stop :=
  ⟨taggedAdvance time mem p r v old meas memo.origin out.2,
    datedAdvance time mem p r v old meas memo.edges out.1⟩

lemma HardwareAt.output {r : Register} {tags : PriceTags} {K : ℝ} {sites : List Site}
    (k1 : 1≤K) (rise : ∀i,a (i+1)≤K*a i) (time : Timed 0 sites n) (np : 0<n)
    (old : Aligned pos n L) (meas : measurable L) (memo : HardwareAt a pos tags K sites r n) (fit : sound r L) :
    sourceEdge a K 0 n (word (r.blocks L)) ∧
    ∀v∈word (r.blocks L),7/8*(seed K/3)≤v.1 ∧ v.1≤5/4*roll a 0 n := by
  have endp:=passageEdges k1 rise r old meas time.lastFence memo.edges
  rcases endp with ⟨bad,_⟩|ok
  · omega
  have bp := (div_pos (width k1).1 (by norm_num : (0:ℝ)<3)).le
  exact ⟨ok.2,r.pulseBounds old fit (mul_nonneg (by norm_num) bp)
    (taggedOutput bp r time old meas memo.origin)⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.sourceMass (p : Page n a C pos f L) (old : Aligned pos f.beginning L) (measure : measurable L) :
    let s := p.step.head.left
    let t := f.domain.stop
    s<t ∧ p.step.head.block.tree.mass=roll a s (t-s) := by
  intro s t
  have m:=p.measured old measure
  have date:=p.time
  have er:=p.step.interval.2
  have start : s=sourceCount p.step.rest := m.2.1
  have endo : t=s+p.step.head.block.tree.word.length := by
    have stop : p.step.head.right=sourceCount p.step.rest+p.step.head.block.tree.word.length := m.2.2.1
    rw [start,←stop,er,date]
  have positive:=blockHasRows p.step.head.block
  have st:s<t := by omega
  have eq:= (p.aligned old).nominal.symm
  change stream a pos 0 [] t=[p.step.head.block]++bins p.step.rest at eq
  have rest:=originSuffix a pos 0 t [p.step.head.block] (bins p.step.rest) eq
  change stream a pos 0 [] (sourceCount p.step.rest)=bins p.step.rest at rest
  rw [←start] at rest
  have om := (PilotFrontier.Frozen.streamSpan a pos 0 s).1.totals.1
  rw [rest] at om
  have whole := (PilotFrontier.Frozen.streamSpan a pos 0 t).1.totals.1
  rw [eq] at whole
  change p.step.head.block.tree.mass+blockMass (bins p.step.rest)=roll a 0 t at whole
  have split:=roll_add a 0 s (t-s)
  rw [Nat.add_sub_of_le st.le,Nat.zero_add] at split
  exact ⟨st,by linarith only [om,whole,split]⟩

lemma lastAmount {s t : ℕ} (pos : ∀i,0<a i) (st:s<t) :
    a (t-1)≤roll a s (t-s) ∧ (a (t-1)=roll a s (t-s) → s+1=t) := by
  have endT : s+(t-s-1)=t-1 := by omega
  have eq : roll a s (t-s)=roll a s (t-s-1)+a (t-1) := by
    rw [←endT]
    have add : t-s=t-s-1+1 := by omega
    conv_lhs => rw [add]
    exact Finset.sum_range_succ ..
  have pn : 0≤roll a s (t-s-1) := Finset.sum_nonneg fun i _=>(pos _).le
  refine ⟨by linarith only [eq,pn],?_⟩
  intro same
  by_contra! miss
  have pp:=roll_pos a pos s (show 0<t-s-1 by omega)
  linarith only [same,pp,eq]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware MixedPilot
open PilotFrontier.Frozen (actuals originals stream transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.receiveHardware {sites : List Site} {r : Register} {tags : PriceTags} {K : ℝ}
    (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (date : boundary sites f.beginning)
    (old : Aligned pos f.beginning L) (meas : measurable L) (mem : HardwareAt a pos tags K sites r f.beginning)
    {s m j : ℕ} {q h D x rad y : ℝ} (dom : f.domain=span s (m+1) q) (beg : f.beginning=s+m)
    (data : AtLast a (fun i=>a i^2) s m q h) (ready : Ready a pos C D f.domain)
    (bal : p.Balance) (good : sound r L) (dp:2^40≤D) (amp:∀i,1≤a i)
    (k1:1≤K) (rise:∀i,a (i+1)≤K*a i) (qk:q≤K) (jp:0<j) (grain:seed K/3≤x) (xu:x≤seed K) :
    let S:=roll a s m
    let z:=a (s+m)
    let b:=demand S (2*z) h q
    let W:=word (r.blocks parts.localRows)++Motif.word (raw x) (fun _=>1) 0 j++[(z+y,rad)]
    MixedPilot.mass x j=b → (2*z-p.height)*y=transfer (r.rows p.step.gone) p.height+p.height*b →
    b+y≤z → Finished tags a K f.domain.s f.domain.stop W ∧
      W.length=(word (r.blocks parts.localRows)).length+j+1 := by
  intro S z b W eq sign upper
  have start : f.domain.s=s := congrArg Span.s dom
  have stop : f.domain.stop=s+(m+1) := congrArg Span.stop dom
  have last : f.domain.stop-1=s+m := by omega
  have sp:0<S:=roll_pos a pos s data.nonempty
  have zp:0<z:=pos _
  obtain ⟨bp,dq,dose,_⟩:=hardDose data (dom ▸ ready) dp
  have ⟨mm,hh,_,_⟩:=atSingle p (by omega)
  rw [last] at mm hh
  have limits:=p.weightRoom r bal (p.poppedWidth r good)
  dsimp only at limits;rw [mm,hh] at limits
  have hp : 0<p.height := p.step.head.block.height_pos
  have hz : p.height≤z := bal.slope.trans hh.le
  have yl : -z/4≤y := by
    apply le_of_mul_le_mul_left (a:=2*z-p.height) _ (by linarith only [zp,hz])
    nlinarith only [limits.1,sign,mul_nonneg hp.le bp.le,mul_le_mul_of_nonneg_left hz zp.le,sq_nonneg z]
  obtain ⟨ll,up,ff⟩:=cropNumerics sp zp k1 qk dose.linear bp yl (show y≤z by linarith only [upper,bp])
  have ed:=(p.partEdges k1 rise parts old meas date mem.edges).2
  have fn : 0≤seed K/3 := div_nonneg (width k1).1.le (by norm_num)
  have live:=(p.oldTags fn parts old meas date mem.origin).2
  have adv := live.future fn le_rfl le_rfl (by omega : f.beginning≤f.domain.stop)
  have amp' i : 1/2≤a i := by linarith only [amp i]
  have done:=savedTail (rad:=rad) k1 amp' ed (by omega : f.beginning≤f.domain.stop)
    (by omega : f.domain.s<f.domain.stop) adv grain xu jp eq ff
    (by simpa only [last] using ll) (by simpa only [last] using up)
  exact ⟨⟨done.1,done.2.1⟩,done.2.2⟩

lemma markerHardware {s t : ℕ} {K y d : ℝ} (tags : PriceTags) (k1:1≤K) (amp : ∀i,1≤a i)
    (run : s+1=t) (lo : -a (t-1)/32≤y) (hi : y≤a (t-1)/4) :
    let w:=[(a (t-1)+y,d)]
    Finished tags a K s t w ∧ w.length=1 := by
  intro w
  have id : t-1=s := by omega
  have zp:=amp (t-1)
  have lower : a (t-1)/2≤a (t-1)+y := by linarith only [lo,zp]
  have upper : a (t-1)+y≤2*a (t-1) := by linarith only [hi,zp]
  have head:=plainOne k1 (lt_of_lt_of_le zero_lt_one zp) lower upper (d:=d)
  have edge : sourceEdge a K s t w := by
    change Anchored K (a s) (a (t-1)) w
    simpa only [id,w] using head
  refine ⟨⟨edge,bornFloor tags (div_nonneg (width k1).1.le (by norm_num)) s t t (by omega) w ?_⟩,rfl⟩
  intro v hv;obtain rfl:=List.mem_singleton.mp hv
  change seed K/3≤a (t-1)+y
  linarith only [(width k1).2.2,zp,lower]

lemma restoredHardware {tags : PriceTags} {K sh : ℝ} {s t : ℕ} {w : List (ℝ×ℝ)} {cfg : Sizes}
    (k1 : 1≤K) (amp : ∀i,1≤a i) (len : s<t)
    (base:1/K≤cfg.base) (ratio:cfg.ratio≤K) (rp:0<cfg.ratio) (inner:cfg.jump≤K)
    (out : Output a s (t-s) w cfg) (low : -(1:ℝ)/32≤sh) (hi : sh≤1/8) :
    let result := w.map (fun x=>((1+sh)*x.1,x.2))
    Finished tags a K s t result ∧ t-s≤result.length ∧ result.length≤(t-s)*cfg.steps := by
  intro result
  have pos i : 0≤a i := zero_le_one.trans (amp i)
  obtain ⟨edge,floor⟩:=lowShape k1 (pos _) (pos _) base ratio rp inner
    (show 3/4≤1+sh by linarith only [low]) (show 1+sh≤9/8 by linarith only [hi])
    (fun x hx=>(out.dose x hx).1) out.edges
  have source : s+(t-s-1)=t-1 := by omega
  rw [source] at edge
  exact ⟨⟨edge,bornFloor tags (div_nonneg (width k1).1.le (by norm_num)) s t t len result floor⟩,
    by simpa [result] using out.length_min,by simpa [result] using out.length_max⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif RawHardware PilotFrontier MixedPilot
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.clampHardware (p : Page n a C pos f L) (tags : PriceTags) (old : Aligned pos f.beginning L)
    (measure : measurable L) (bal : p.Balance) (v : Saved p.step.head.block) {R K Y : ℝ} {J : ℕ}
    (k1:1≤K) (rp:0≤R) (rk:R≤K) (ck:C≤K) (amp:∀i,1≤a i)
    (rentBound : p.step.head.block.rent≤C) (sharp : -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤Y) :
    let s:=p.step.head.left
    let t:=f.domain.stop
    let M:=p.step.head.block.tree.mass+min 0 Y
    v.cell.tree.mass=M → ClampWord (a (t-1)) M C R (seed K) J v.cell.tree.word →
    Finished tags a K s t v.cell.tree.word ∧ v.cell.tree.word.length≤J+2 := by
  intro s t M massV out
  let z:=a (t-1)
  let B:=p.step.head.block.tree.mass
  let P:=max C (2*(R+1))
  have src:=p.sourceMass old measure
  change s<t ∧ B=roll a s (t-s) at src
  obtain ⟨st,srcM⟩:=src
  obtain ⟨zB,just⟩:=lastAmount pos st
  rw [←srcM] at zB just
  have floor : -(B-z)/8≤Y := by simpa only [B,z,t,p.step.head.m] using sharp
  have zM : z≤M := by
    change z≤B+min 0 Y
    rcases le_total 0 Y with yPos|yNeg
    · rwa [min_eq_left yPos,add_zero]
    · rw [min_eq_right yNeg];linarith only [floor,zB]
  have capH : B≤C*p.height :=
    (div_le_iff₀ p.step.head.block.height_pos).mp (p.step.head.block.width ▸ rentBound)
  have hh : p.height≤z := bal.slope.trans p.point.last
  have Mz : M≤K*z := by
    dsimp only [M]
    change B+min 0 Y≤K*z
    exact (add_le_of_nonpos_right (min_le_left 0 Y)).trans
      (capH.trans (mul_le_mul ck hh p.step.head.block.height_pos.le (zero_le_one.trans k1)))
  have one : 1≤P := (show 1≤2*(R+1) by linarith only [rp]).trans (le_max_right ..)
  have Psmall : P≤4*K := max_le (by linarith only [ck,k1]) (by linarith only [rk,k1])
  have zp:1/2≤z:=by linarith only [amp (t-1)]
  rcases out with single|⟨x,rad,j,jp,ju,xp,xu,xf,_,_,w,_,_⟩
  · have vMass: v.cell.tree.mass=z := by
      have m:=(recipeTotals v.cell.tree).1
      rw [single] at m
      simpa only [firstMoment,List.map_singleton,List.sum_singleton,z] using m.symm
    have same : z=B := by
      have zm : z=M := vMass.symm.trans massV
      rcases le_total 0 Y with yp|yn
      · change z=B+min 0 Y at zm;simpa only [min_eq_left yp,add_zero] using zm
      · change z=B+min 0 Y at zm;rw [min_eq_right yn] at zm;linarith only [zm,floor,zB]
    have id := just same
    rw [single]
    refine ⟨?_,by simp⟩
    simpa only [add_zero] using (markerHardware (a:=a) (d:=1) tags k1 amp id
      (show -a (t-1)/32≤0 by linarith only [amp (t-1)]) (show 0≤a (t-1)/4 by positivity)).1
  · let dose:=M/(2*P)
    let last:=M-dose
    change v.cell.tree.word=Motif.word (raw x) (fun _=>1) 0 j++[(last,rad)] at w
    have amount : MixedPilot.mass x j=dose := by
      have mv:=(recipeTotals v.cell.tree).1
      rw [w,show firstMoment (Motif.word (raw x) (fun _=>1) 0 j++[(last,rad)])=
        firstMoment (Motif.word (raw x) (fun _=>1) 0 j)+last by simp [firstMoment],(dyadTotals x j).1,massV] at mv
      dsimp only [last] at mv;linarith only [mv]
    have cutDose := clipTarget k1 (zero_lt_one.trans_le one) Psmall zp zM
    have paidSeed : seed K≤dose := startWidth k1 cutDose
    change min (seed K) dose/3≤x at xf
    rw [min_eq_left paidSeed] at xf
    have ⟨ll,hi,ff⟩:=clipLast (pos (t-1)) k1 one Psmall zM Mz (show dose=M/(2*P) from rfl) (show last=M-dose from rfl)
    let empty : List (ℝ×ℝ):=[]
    have initial : EdgeSpan a K s s empty := Or.inl ⟨rfl,rfl⟩
    have live : Live tags (seed K/3) s s t empty := by simp [empty,Live]
    have amp' i : 1/2≤a i := by linarith only [amp i]
    have built := savedTail (rad:=rad) k1 amp' initial st.le st live xf xu jp amount ff ll hi
    rw [w]
    refine ⟨⟨?_,?_⟩,?_⟩
    · exact built.1
    · exact built.2.1
    · simpa [Motif.word] using Nat.add_le_add_right ju 1

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier MixedPilot
open PilotFrontier.Frozen (actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

def Radii (w:List (ℝ×ℝ)) := ∀v∈w,0<v.2 ∧ v.2≤1
abbrev RadiiAt (a:ℕ→ℝ) (pos:∀i,0<a i) (sites:List Site) (r:Register) (t:ℕ) :=
  datedLaw a pos (fun _ _ w=>Radii w) sites r t
lemma Radii.empty : Radii [] := by intro x hx;cases hx
lemma Radii.join {w v:List (ℝ×ℝ)} (h:Radii w) (k:Radii v):Radii (w++v) :=
  fun x hx=>(List.mem_append.mp hx).elim (h x) (k x)
lemma Radii.scale {w:List (ℝ×ℝ)} (h:Radii w) (k:ℝ):Radii (w.map (fun x=>(k*x.1,x.2))) := by
  intro x hx;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx;exact h v hv
lemma Radii.single {v d:ℝ} (dp:0<d) (du:d≤1):Radii [(v,d)]:=by
  intro x hx;obtain rfl:=List.mem_singleton.mp hx;exact ⟨dp,du⟩
lemma Radii.low {a:ℕ→ℝ} {s t:ℕ} {w:List (ℝ×ℝ)} {cfg:Sizes} (h:Output a s t w cfg):Radii w :=
  fun x hx=>(h.dose x hx).2
lemma Radii.ramp (x:ℝ) (t:ℕ):Radii (Motif.word (raw x) (fun _=>1) 0 t):=by
  intro v hv;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv;exact ⟨zero_lt_one,le_rfl⟩
lemma Radii.ramped {w:List (ℝ×ℝ)} (h:Radii w) (x:ℝ) (t:ℕ) {z d:ℝ} (dp:0<d) (du:d≤1):
    Radii (w++Motif.word (raw x) (fun _=>1) 0 t++[(z,d)]) := (h.join (ramp x t)).join (single dp du)
lemma Radii.clamp {w:List (ℝ×ℝ)} {z M C R g:ℝ} {J:ℕ} (c:ClampWord z M C R g J w):Radii w:=by
  rcases c with one|⟨x,d,t,_,_,_,_,_,dp,du,w,_,_⟩
  · rw [one];exact single zero_lt_one le_rfl
  · rw [w];exact (ramp x t).join (single dp du)

lemma Radii.atZero (a:ℕ→ℝ) (pos:∀i,0<a i) (sites:List Site) (r:Register):RadiiAt a pos sites r 0 :=
  datedZero _ _ _
lemma Radii.write {sites:List Site} {r:Register} (tm:Timed 0 sites n) (mem:f∈sites)
    (p:Page n a C pos f L) (v:Saved p.step.head.block) (old:Aligned pos f.beginning L)
    (meas:measurable L) (prev:RadiiAt a pos sites r f.beginning) (now:Radii v.cell.tree.word):
    RadiiAt a pos sites (r.write p.id p.step.head.block v) f.domain.stop :=
  datedAdvance tm mem p r v old meas prev now

private lemma eachWord {ι:Type*} (ls:List ι) (b:ι→Block) (ok:∀v∈ls,Radii (b v).tree.word):
    Radii (word (ls.map b)) := by
  induction ls with
  | nil => exact Radii.empty
  | cons h t ih => exact (ih (fun v hv=>ok v (List.mem_cons_of_mem _ hv))).join (ok _ List.mem_cons_self)

lemma Radii.read {r:Register} {t now:ℕ} {sites:List Site} (prior:t≤now) (date:boundary sites t)
    (law:RadiiAt a pos sites r now) (old:Aligned pos t L) (meas:measurable L)
    (part:List (Slot n a C)) (inc:∀X∈part,X∈L):Radii (word (r.blocks part)) := by
  change Radii (word ((r.rows part).map PilotFrontier.Frozen.Pair.actual))
  apply eachWord
  intro v hv
  obtain ⟨_,key,rfl⟩:=List.mem_map.mp hv
  obtain ⟨X,hX,rfl⟩:=List.mem_map.mp key
  have src:=stampedMember X L (inc X hX) meas
  rw [old.nominal] at src
  exact law t prior date _ src
lemma Page.radiiParts {r:Register} {sites:List Site} (p:Page n a C pos f L) (parts:PartitionAt p f.domain.s)
    (old:Aligned pos f.beginning L) (meas:measurable L) (date:boundary sites f.beginning)
    (law:RadiiAt a pos sites r f.beginning): Radii (word (r.blocks parts.older)) ∧ Radii (word (r.blocks parts.localRows)) := by
  have eq:L=parts.localRows++(parts.older++p.step.rest):=p.step.split.trans (by rw [parts.popped,List.append_assoc])
  exact ⟨Radii.read le_rfl date law old meas _ (fun _ h=>eq ▸ List.mem_append_right _ (List.mem_append_left _ h)),
    Radii.read le_rfl date law old meas _ (fun _ h=>eq ▸ List.mem_append_left _ h)⟩

lemma Register.radiiSnapshot (r:Register) {sites:List Site} {now:ℕ} (s m:ℕ) (early:s+m≤now)
    (date:boundary sites (s+m)) (law:RadiiAt a pos sites r now)
    (cut:stream a pos 0 [] (s+m)=stream a pos s [] m++stream a pos 0 [] s):
    Radii (word (actuals (r.sectionRows a pos s m))) := by
  apply eachWord
  intro v hv
  obtain ⟨key,source,rfl⟩:=List.mem_map.mp hv
  obtain ⟨z,cell,rfl⟩:=List.mem_map.mp source
  let pair:ℕ×Block:=(s+z.1,z.2)
  have atCut:pair∈stamped (stream a pos 0 [] (s+m)):=by
    rw [cut,stampedAppend,sourceLength];exact List.mem_append_left _ (List.mem_map.mpr ⟨z,cell,rfl⟩)
  exact law (s+m) early date pair atCut
end
end LogisticRenewal.PilotLedger.Snapshot
