import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalSplice
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SavedResources

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (Pair actuals originals corridor transfer)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma rollLast (b : ℕ→ℝ) (positive : ∀i,0≤b i) (s t : ℕ) (lt : s<t) :
    b (t-1)≤roll b s (t-s) := by
  let m:=t-1-s
  have len : t-s=m+1 := by dsimp [m];omega
  have last : s+m=t-1 := by dsimp [m];omega
  have nn : 0≤roll b s m := Finset.sum_nonneg fun _ _=>positive _
  rw [len,roll,Finset.sum_range_succ,last]
  change b (t-1)≤roll b s m+b (t-1)
  linarith only [nn]

lemma Page.baseTotals (p : Page n a C pos f L) (bal : p.Balance) :
    blockMass (bins p.step.gone)=p.step.head.root.moment.mass-p.atom.tree.mass ∧
    a (f.domain.stop-1)≤p.atom.tree.mass ∧ (a (f.domain.stop-1))^2≤p.atom.tree.energy := by
  have sums : (∑i,(rootList p.step.gone i).mass)=blockMass (bins p.step.gone) := by
    simp only [rootList,←Slot.m,blockMass,bins,List.map_map,Function.comp_def]
    exact sumGet p.step.gone (fun X=>X.block.tree.mass)
  have v:=bal.volume
  rw [sums] at v
  have lt := p.point.source.length_pos
  refine ⟨by linarith only [v],?_,?_⟩
  · exact (rollLast a (fun i=>(pos i).le) _ _ (by omega)).trans_eq p.point.source.mass.symm
  · exact (rollLast (fun i=>a i^2) (fun i=>sq_nonneg _) _ _ (by omega)).trans_eq p.point.source.energy.symm

lemma Page.linearClipFloor (p : Page n a C pos f L) (bal : p.Balance) (r : Register)
    (soundR : sound r L) {Y err : ℝ} (mix : Y=p.mixChange r+err)
    (debit : -(p.step.head.root.moment.mass-a (f.domain.stop-1))/16≤err) :
    -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤Y := by
  let H := p.step.head.root.moment.mass
  have weights := (p.linear bal).1
  have past (i : Fin p.step.gone.length) :
      -(rootList p.step.gone i).mass/32≤account r p.step.gone i := by
    apply (soundR _ _).1
    exact Eq.mpr (congrArg (fun l=>(p.step.gone.get i)∈l) p.step.split)
      (List.mem_append_left _ (List.get_mem ..))
  have wage := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
    calc
      -((rootList p.step.gone i).mass)/16 ≤ p.factor i*(-((rootList p.step.gone i).mass)/32) := by
        have c : 0≤(rootList p.step.gone i).mass := (p.step.gone.get i).root.valid.mass_pos.le
        nlinarith only [mul_nonneg (sub_nonneg.mpr (weights i).2) c]
      _ ≤ p.factor i*account r p.step.gone i := mul_le_mul_of_nonneg_left (past i) (weights i).1)
  rw [←Finset.sum_div,Finset.sum_neg_distrib] at wage
  change -_ / 16≤p.mixChange r at wage
  linarith only [wage,bal.volume,(p.baseTotals bal).2.1,mix,debit]

lemma Page.scaledClipFloor (p : Page n a C pos f L) (bal : p.Balance) (r : Register)
    (corr : corridor (r.rows p.step.gone)) {t Y : ℝ}
    (scale : -(1:ℝ)/32≤t)
    (equation : p.atom.tree.mass*p.atom.tree.height*((1+t)^2-1)-p.height*p.atom.tree.mass*t=
      transfer (r.rows p.step.gone) p.height)
    (actual : Y=r.delta p.step.gone+p.atom.tree.mass*t) :
    -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤Y := by
  let O := blockMass (bins p.step.gone)
  let B := p.atom.tree.mass
  let h := p.atom.tree.height
  let H := p.height
  let T := transfer (r.rows p.step.gone) H
  have hp : 0<H := p.step.head.block.height_pos
  have bp : 0<B := p.atom.mass_pos
  have rise : H≤h := bal.slope
  have nn : 0≤O := List.sum_nonneg fun x hx=>by obtain ⟨b,_,rfl⟩:=List.mem_map.mp hx;exact b.mass_pos.le
  have energy : 0≤blockEnergy (bins p.step.gone) := List.sum_nonneg fun x hx=>by obtain ⟨b,_,rfl⟩:=List.mem_map.mp hx;exact b.energy_pos.le
  have smallH (X : Pair) (hx : X∈r.rows p.step.gone) : X.original.tree.height≤H := by
    obtain ⟨_,h1,rfl⟩:=List.mem_map.mp hx
    obtain ⟨Z,hZ,rfl⟩:=List.mem_map.mp h1
    obtain ⟨i,eq⟩:=List.mem_iff_get.mp hZ
    have v:=bal.before i
    change Z.block.tree.height≤p.height
    simpa only [rootList,←Slot.h,eq] using v
  have tf := (PilotFrontier.Frozen.transferBounds _ corr smallH).1
  rw [r.original] at tf
  change -(H*O-blockEnergy (bins p.step.gone))/32≤T at tf
  have lo : -(H*O)/32≤T := by linarith only [tf,energy]
  have del := (PilotFrontier.Frozen.massBounds _ corr).1
  rw [PilotFrontier.Frozen.changeMass,r.original] at del
  change 31*O≤32*(O+r.delta p.step.gone) at del
  have eq : B*t*((2*h-H)+h*t)=T := by
    change B*h*((1+t)^2-1)-H*B*t=T at equation
    linarith only [equation,show B*t*(2*h-H+h*t)=B*h*((1+t)^2-1)-H*B*t by ring]
  have below : -O/16≤B*t := by
    by_cases neg : B*t<0
    · have scaleH := mul_nonneg (show 0≤t+1/32 by linarith only [scale]) (show 0≤h by linarith only [hp,rise])
      have den : H/2≤2*h-H+h*t := by linarith only [scaleH,hp,rise]
      have d := mul_le_mul_of_nonpos_left den neg.le
      rw [eq] at d
      apply le_of_mul_le_mul_left (a:=H) _ hp
      nlinarith only [lo,d]
    · linarith only [le_of_not_gt neg,nn]
  have sum : O=p.step.head.root.moment.mass-B := (p.baseTotals bal).1
  change Y=r.delta p.step.gone+B*t at actual
  have last : a (f.domain.stop-1)≤B := (p.baseTotals bal).2.1
  linarith only [below,sum,last,del,nn,actual]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.coinClipFloor (p : Page n a C pos f L) (bal : p.Balance) (parts : PartitionAt p f.domain.s)
    (r : Register) (soundR : sound r L) (w : Entry) (site : f.kind=Kind.coin w ∧ f.domain=w.toSpan)
    {Y err : ℝ} (mix : Y=p.mixChange r+err) (debit : -w.debit a≤err) :
    -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤Y := by
  apply p.linearClipFloor bal r soundR mix
  have sums := (p.baseTotals bal).1
  have beginEq : f.beginning=w.stop-1 := by simp only [Site.beginning,site.1,site.2]
  have base : blockMass (bins parts.localRows)=w.S a := by
    rw [parts.inner,(PilotFrontier.Frozen.streamSpan a pos _ _).1.totals.1]
    change roll a f.domain.s (f.beginning-f.domain.s)=roll a w.s (w.stop-1-w.s)
    rw [beginEq,site.2]
  have total : blockMass (bins p.step.gone)=blockMass (bins parts.localRows)+blockMass (bins parts.older) := by
    rw [parts.popped];simp [blockMass,bins]
  have nn : 0≤blockMass (bins parts.older) :=
    List.sum_nonneg fun z hz=>by obtain ⟨B,_,rfl⟩:=List.mem_map.mp hz;exact B.mass_pos.le
  have ln : w.S a≤p.step.head.root.moment.mass-a (f.domain.stop-1) := by
    linarith only [base,total,nn,sums,(p.baseTotals bal).2.1]
  have nonneg : 0≤w.S a := by unfold Entry.S roll; exact Finset.sum_nonneg (fun i _=>(pos _).le)
  change -(min (w.S a) (w.B a)/128)≤err at debit
  linarith only [debit,ln,min_le_left (w.S a) (w.B a),nonneg]

lemma Page.rootSlice (p : Page n a C pos f L) (old : Aligned pos f.beginning L) :
    ∃s k,s+k=f.domain.stop ∧ Segment a (fun i=>a i^2) s k p.step.head.block := by
  have nominal := (p.aligned old).nominal
  have source := (PilotFrontier.Frozen.streamSpan a pos 0 f.domain.stop).1
  rw [←nominal] at source
  change PilotFrontier.Span a (fun i=>a i^2) 0 (p.step.head.block::bins p.step.rest) f.domain.stop at source
  have get {t : ℕ} {B : Block} {bs : List Block} (sp : PilotFrontier.Span a (fun i=>a i^2) 0 (B::bs) t) : ∃s k,s+k=t ∧ Segment a (fun i=>a i^2) s k B := by
    cases sp with
    | @add _ l k _ _ seg => exact ⟨l,k,rfl,by simpa only [Nat.zero_add] using seg⟩
  exact get source

lemma Page.clipRise (p : Page n a C pos f L) (old : Aligned pos f.beginning L) {R : ℝ}
    (rp : 0≤R) (rise : ∀i,i+1<f.domain.stop → a (i+1)≤R*a i) :
    let z := a (f.domain.stop-1)
    let M := p.step.head.block.tree.mass
    (z=M ∧ p.height=z) ∨ (z<M ∧ z≤R*(M-z)) := by
  intro z M
  obtain ⟨s,k,ends,seg⟩ := p.rootSlice old
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero seg.length_pos.ne'
  cases i with
  | zero =>
    have ix : f.domain.stop-1=s := by omega
    have mass := seg.mass
    have energy := seg.energy
    simp [roll] at mass energy
    have hm : M=z := by simpa only [M,z,ix] using mass
    refine Or.inl ⟨hm.symm,?_⟩
    change p.step.head.block.tree.height=a (f.domain.stop-1)
    rw [ix,p.step.head.block.attained,energy,mass]
    field_simp [(pos s).ne']
  | succ i =>
    let u:=s+i
    have ix : f.domain.stop-1=u+1 := by dsimp [u];omega
    have prev := rollLast a (fun j=>(pos j).le) s (u+1) (by dsimp [u];omega)
    have shifts : (u+1)-s=i+1 := by dsimp [u];omega
    rw [Nat.add_sub_cancel,shifts] at prev
    have m := seg.mass
    rw [roll,Finset.sum_range_succ] at m
    change M=roll a s (i+1)+a (s+(i+1)) at m
    have id : s+(i+1)=u+1 := by dsimp [u];omega
    rw [id] at m
    have dp : 0<roll a s (i+1) := (pos u).trans_le prev
    have last : z=a (u+1) := congrArg a ix
    refine Or.inr ⟨by linarith only [last,m,dp],?_⟩
    have cap := mul_le_mul_of_nonneg_left prev rp
    rw [last,m,add_sub_cancel_right]
    exact (rise u (by dsimp [u];omega)).trans cap

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier Weighted
open PilotFrontier.Frozen (Pair actuals originals drift clipPhysical unitHeight)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.freeClipFloor (p : Page n a C pos f L) (bal : p.Balance) (r : Register)
    (prior : sound r L) {Y err : ℝ} (equation : Y=p.mixChange r+err) (free : 0≤err) :
    -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤Y := by
  have original := p.baseTotals bal
  have nn : 0≤blockMass (bins p.step.gone) := List.sum_nonneg fun x hx=>by
    obtain ⟨B,_,rfl⟩ := List.mem_map.mp hx
    exact B.mass_pos.le
  apply p.linearClipFloor bal r prior equation
  linarith only [original.1,original.2.1,free,nn]

lemma largeClipFloor {M a Y : ℝ} (past : 4*a≤3*M) (sound : -M/32≤Y) : -(M-a)/8≤Y := by
  linarith only [past,sound]

lemma singletonClip (root : Block) (rest : List Pair) {X C D : ℝ} (height : root.tree.height=root.tree.mass)
    (lower : 0≤X) (old : funded (actuals rest) (C+D+520))
    (orig : rent (originals rest)+root.rent≤C) (safe : drift rest≤D) :
    ∃out : Pair,out.original=root ∧ out.delta=min 0 X ∧
      funded (actuals (out::rest)) (C+D+520) ∧ drift (out::rest)≤D ∧
      out.actual.tree.word=[(root.tree.mass,1)] := by
  let A:=PilotFrontier.Frozen.unitBlock root.tree.mass root.mass_pos
  have h : A.tree.height=root.tree.height := (unitHeight root.mass_pos).trans height.symm
  have m : A.tree.mass=root.tree.mass := by simp [A,PilotFrontier.Frozen.unitBlock,lastBlock,Recipe.mass]
  have fr : A.tree.fee=1 := by simp [A,PilotFrontier.Frozen.unitBlock,lastBlock,Recipe.fee]
  have single : root.rent=1 := by rw [root.width,height,div_self root.mass_pos.ne']
  have fres : A.rent=root.rent := by rw [A.width,root.width,m,h]
  let out : Pair := ⟨root,A,h⟩
  have price : rent (actuals rest)+A.tree.fee≤C+D+520 := by
    change rent (actuals rest)-rent (originals rest)≤D at safe
    linarith only [safe,fr,single,orig]
  refine ⟨out,rfl,?_,⟨old,price⟩,?_,rfl⟩
  · change A.tree.mass-root.tree.mass=_
    rw [m,sub_self,min_eq_left lower]
  · change rent (actuals rest)+A.rent-(rent (originals rest)+root.rent)≤D
    rwa [fres,add_sub_add_right_eq_sub]

lemma Page.clampedOutput (p : Page n a C pos f L) (old : Aligned pos f.beginning L)
    (bal : p.Balance) (rest : List Pair) {Y D R previous : ℝ} {J : ℕ}
    (rp : 0≤R) (rise : ∀i,i+1<f.domain.stop → a (i+1)≤R*a i)
    (floor : -(p.step.head.root.moment.mass-a (f.domain.stop-1))/8≤Y)
    (prior : funded (actuals rest) (C+D+520))
    (nom : rent (originals rest)+p.step.head.block.rent≤C) (safe : drift rest≤D)
    (previousPos : 0<previous)
    (steps : (p.step.head.block.tree.mass+min 0 Y)/(2*max C (2*(R+1)))≤previous*((2:ℝ)^(J+1)-1)) :
    let root:=p.step.head.block
    let P := max C (2*(R+1))
    let N := root.tree.mass+min 0 Y
    ∃out : Pair,out.original=root ∧ out.delta=min 0 Y ∧ funded (actuals (out::rest)) (C+D+520) ∧
      drift (out::rest)≤D ∧
      (out.actual.tree.word=[(a (f.domain.stop-1),1)] ∨
       ∃ (x d:ℝ) (t:ℕ), 0<t ∧ t≤J+1 ∧ 0<x ∧ x≤previous ∧ min previous (N/(2*P))/3≤x ∧
         0<d ∧ d≤1 ∧ out.actual.tree.word=Motif.word (MixedPilot.raw x) (fun _=>1) 0 t++[(N-N/(2*P),d)] ∧
         N-N/(2*P)≤4*P*MixedPilot.raw x (t-1) ∧ N/2≤N-N/(2*P)) := by
  intro root P N
  have lo : -(root.tree.mass-a (f.domain.stop-1))/8≤Y := by simpa only [root,p.step.head.m] using floor
  rcases p.clipRise old rp rise with ⟨eq,ht⟩|⟨pre,last⟩
  · have h : root.tree.height=root.tree.mass := ht.trans eq
    have yp : 0≤Y := by rw [eq] at lo;linarith only [lo]
    obtain ⟨x,hx,delta,paid,fee,word⟩ := singletonClip root rest h yp prior nom safe
    exact ⟨x,hx,delta,paid,fee,Or.inl (by rw [word];exact congrArg (fun z : ℝ=>[(z,(1:ℝ))]) eq.symm)⟩
  · have curb : root.tree.mass≤C*root.tree.height := by
      have nn : 0≤rent (originals rest) := by
        generalize originals rest=l
        induction l with
        | nil => exact le_rfl
        | cons B l ih => exact add_nonneg ih (div_nonneg (sq_nonneg _) B.energy_pos.le)
      have lim : root.rent≤C := by linarith only [nom,nn]
      exact (div_le_iff₀ root.height_pos).mp (root.width ▸ lim)
    obtain ⟨x,am,d,t,hx,delta,paid,fee,ts,te,am0,am1,am2,d0,d1,word,rising,fin⟩ :=
      clipPhysical root rest (bal.slope.trans p.point.last) pre last curb lo prior nom safe previousPos steps
    exact ⟨x,hx,delta,paid,fee,Or.inr ⟨am,d,t,ts,te,am0,am1,am2,d0,d1,word,rising,fin⟩⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
open PilotFrontier.Frozen (Pair actuals originals drift driftCons capped capDrift capSuffix)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

def savedBlock (B : Block) {V : Block} (height : B.tree.height=V.tree.height) : Saved V :=
  ⟨B,height,[],Nat.zero_le _⟩

lemma Page.retired (p : Page n a C pos f L) (ok : measurable L) :
    ∀X∈p.step.rest,(X.root.history.top.birth:ℕ)<p.id := by
  have mt := tailMeasure p.step.gone p.step.rest (p.step.split ▸ ok)
  have ticks (l : List (Slot n a C)) (rule : measurable l) : ∀X∈l,(X.root.history.top.birth:ℕ)+1=X.right := by
    induction l with
    | nil => simp
    | cons B l ih =>
      intro X hx;rcases List.mem_cons.mp hx with rfl|tail
      · exact rule.2.2.2
      · exact ih rule.1 _ tail
  intro X hx
  have := ticks _ mt _ hx
  have := p.step.behind X hx
  omega

lemma Page.writeRows (p : Page n a C pos f L) (ok : measurable L) (r : Register) (v : Saved p.step.head.block) :
    (r.write p.id p.step.head.block v).rows p.after=
      (⟨p.step.head.block,v.cell,v.calibrated⟩ : Pair)::r.rows p.step.rest := by
  have top : (p.step.head.root.history.top.birth:ℕ)=(p.id:ℕ) := by rw [p.step.ancestry];rfl
  change (r.write p.id p.step.head.block v).pair p.step.head.root.history.top.birth p.step.head.block::(r.write p.id p.step.head.block v).rows p.step.rest=_
  rw [r.older _ _ _ _ (p.retired ok),top];simp only [Register.pair,r.written]

lemma Forecast.truncate {p : Page n a C pos f L} {r : Register} {book : Fin n→ℝ} {bias Y : ℝ}
    (fcast : Forecast p r book bias Y) : Forecast p r book bias (min 0 Y) :=
  ⟨le_min (by linarith only [p.step.head.root.valid.mass_pos]) fcast.floor,
    (min_le_right ..).trans fcast.ceiling,(min_le_right ..).trans fcast.replay⟩

lemma Page.writeSafe (p : Page n a C pos f L) (r : Register) (v : Saved p.step.head.block)
    (ok : measurable L) (book : Fin n→ℝ) {d U bias Y : ℝ}
    (prior : obeys r L book bias) (width : sound r L)
    (physical : SafePile (r.rows L) d U) (est : Forecast p r book bias Y)
    (value : v.cell.tree.mass-p.step.head.block.tree.mass=Y)
    (fund : funded (v.cell::r.blocks p.step.rest) U) (limit : drift (r.rows p.step.rest)+Y/p.height≤d) :
    let newR := r.write p.id p.step.head.block v
    obeys newR p.after book bias ∧ sound newR p.after ∧ SafePile (newR.rows p.after) d U := by
  intro newR
  let tail := p.step.rest
  let head := p.step.head
  let X : Pair := ⟨head.block,v.cell,v.calibrated⟩
  have bill : PilotFrontier.Frozen.capped (r.rows tail) d := by
    have eq := (congrArg r.rows p.step.split).trans (r.append ..)
    exact capSuffix _ _ (eq ▸ physical.cash)
  have old : ∀B∈tail,(B.root.history.top.birth:ℕ)<p.id := p.retired ok
  have newHead : newR.change head=Y := by
    have key : (head.root.history.top.birth:ℕ)=(p.id:ℕ) := by dsimp only [head];rw [p.step.ancestry];rfl
    simp only [Register.change,Register.pair,Pair.delta,key,newR,head,r.written,value]
  have remain (B : Slot n a C) (hx : B∈tail) : newR.change B=r.change B := by
    simp only [Register.change,Register.pair,Pair.delta,newR,r.previous _ _ _ _ _ (old _ hx)]
  have member (B : Slot n a C) (hx : B∈tail) : B∈L := p.step.split ▸ List.mem_append_right _ hx
  have next : sound newR p.after := by
    intro B mem
    rcases List.mem_cons.mp mem with rfl|earlier
    · change _≤newR.change head ∧ newR.change head≤_;rw [newHead];exact ⟨est.floor,est.ceiling⟩
    · rw [remain _ earlier];exact width B (member B earlier)
  refine ⟨?_,next,?_,?_,newR.width _ next⟩
  · intro B mem
    rcases List.mem_cons.mp mem with rfl|earlier
    · change newR.change head≤_;rw [newHead];exact est.replay
    · rw [remain _ earlier];exact prior B (member _ earlier)
  · rw [show newR.rows p.after=X::r.rows tail from p.writeRows ok r v];exact fund
  · rw [show newR.rows p.after=X::r.rows tail from p.writeRows ok r v]
    refine ⟨bill,?_⟩
    rw [driftCons]
    change drift (r.rows tail)+(v.cell.tree.mass-head.block.tree.mass)/p.height≤d
    rw [show v.cell.tree.mass-head.block.tree.mass=Y from value];exact limit

end
end LogisticRenewal.PilotLedger.Snapshot
