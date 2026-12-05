import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SavedResources
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceRegister

namespace LogisticRenewal.PilotLedger.RawHardware
open Motif Weighted Seal PilotFrontier MixedPilot
noncomputable section

def jump (K:ℝ):ℝ:=64*K^2
abbrev Anchored (K f l:ℝ) (w:List (ℝ×ℝ)) := Edges w (jump K) (2*f) (l/(8*K)) (8*K*l)

lemma jumpHigh {K:ℝ} (k:1≤K) : 16*K≤jump K ∧ 2≤jump K := by
  have v:=mul_le_mul_of_nonneg_right k (zero_le_one.trans k)
  dsimp [jump];constructor <;> nlinarith only [v,k]

lemma relax {w:List (ℝ×ℝ)} {r f l h f' l' h':ℝ} (E:Edges w r f l h)
    (first:f≤f') (low:l'≤l) (high:h≤h') : Edges w r f' l' h' := by
  obtain ⟨c,⟨x,hx,xf⟩,⟨z,hz,zl,zh⟩⟩:=E
  exact ⟨c,⟨x,hx,xf.trans first⟩,⟨z,hz,low.trans zl,zh.trans high⟩⟩

lemma ordinaryJoin {K f last next z:ℝ} {W V:List (ℝ×ℝ)} (k1:1≤K)
    (lastp:0≤last) (source:next≤K*last) (left:Anchored K f last W) (right:Anchored K next z V):
    Anchored K f z (W++V) := by
  have kp:=zero_lt_one.trans_le k1
  apply edgesJoin (by unfold jump;positivity) _ left right
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  dsimp [jump]
  nlinarith only [mul_le_mul_of_nonneg_right source kp.le,mul_nonneg (sq_nonneg K) lastp]

lemma scaledSource {K first last r:ℝ} {W:List (ℝ×ℝ)} (k1:1≤K) (fp:0≤first)
    (lp:0≤last) (rl:3/4≤r) (ru:r≤1) (edge:Anchored K first last W) :
    Edges (W.map (fun t=>(r*t.1,t.2))) (jump K) (2*first) (last/(16*K)) (8*K*last) := by
  have kp:=zero_lt_one.trans_le k1
  have E:=scaled_edges (by linarith only [rl]:0≤r) edge
  apply relax E
  · nlinarith only [mul_le_mul_of_nonneg_right ru fp]
  · rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity:0<16*K) (by positivity:0<8*K)]
    nlinarith only [mul_le_mul_of_nonneg_right rl (mul_nonneg lp kp.le),mul_nonneg lp kp.le]
  · nlinarith only [mul_le_mul_of_nonneg_right ru (mul_nonneg kp.le lp)]

lemma rampPart {K first last x z v d:ℝ} {t:ℕ} (k1:1≤K) (_fp:1/2≤first)
    (_lp:0<last) (xp:0<x) (seeded:x≤seed K) (tp:0<t) (sum:mass x t=z)
    (transfer:2*v≤16*K*z) (lower:last/(8*K)≤v) (upper:v≤8*K*last) :
    Edges (Motif.word (raw x) (fun _=>1) 0 t ++[(v,d)]) (jump K) (seed K)
      (last/(8*K)) (8*K*last) := by
  have kp:=zero_lt_one.trans_le k1
  have bp:0≤z:=sum ▸ nonnegative xp.le t
  have edge:=dyadEdges xp tp (le_refl (2:ℝ))
  rw [sum] at edge
  have enough:v≤jump K*(z/2) := by nlinarith only [transfer,mul_le_mul_of_nonneg_right (jumpHigh k1).1 bp]
  have pos (y) (hy:y∈Motif.word (raw x) (fun _=>1) 0 t):0≤y.1:=by
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hy;change 0≤x*2^_;positivity
  exact relax (last_edges ((by norm_num : 0≤(2:ℝ)).trans (jumpHigh k1).2)
    (jumpHigh k1).2 pos seeded enough edge (d:=d)) le_rfl lower upper

lemma rampAfter {K f l:ℝ} {W V:List (ℝ×ℝ)} (k1:1≤K)
    (right:Edges V (jump K) (seed K) (l/(8*K)) (8*K*l)) (fp:1/2≤f)
    (prev:W=[] ∨ ∃last:ℝ,1/2≤last ∧
      Edges W (jump K) (2*f) (last/(16*K)) (8*K*last)) :
    Anchored K f l (W++V) := by
  rcases prev with rfl|⟨last,lo,left⟩
  · rw [List.nil_append];exact relax right (by linarith only [(width k1).2.2,fp]) le_rfl le_rfl
  · have kp:=zero_lt_one.trans_le k1
    apply edgesJoin (by dsimp [jump];positivity) _ left right
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    have small:seed K*16*K≤1:=by
      have j:=((le_div_iff₀ (by positivity : 0<64*K)).mp (width k1).2.1)
      nlinarith only [j,mul_nonneg (width k1).1.le kp.le]
    have ln:=mul_le_mul_of_nonneg_left lo (sq_nonneg K)
    have k2:=one_le_pow₀ (n:=2) k1
    dsimp [jump];nlinarith only [small,ln,k2]

end
end LogisticRenewal.PilotLedger.RawHardware

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware
open PilotFrontier.Frozen (actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

def cellLaw (rule : ℕ→ℕ→List (ℝ×ℝ)→Prop) (r : Register) (k : ℕ×Block) :=
  rule (k.1+1-k.2.tree.word.length) (k.1+1) (r k.1 k.2).cell.tree.word

def datedLaw (a : ℕ→ℝ) (pos : ∀i,0<a i) (rule : ℕ→ℕ→List (ℝ×ℝ)→Prop)
    (sites : List Site) (r : Register) (now : ℕ) := ∀t≤now,boundary sites t →
    ∀k∈stamped (stream a pos 0 [] t),cellLaw rule r k

lemma datedZero (rule : ℕ→ℕ→List (ℝ×ℝ)→Prop) (sites : List Site) (r : Register) :
    datedLaw a pos rule sites r 0 := by
  intro t endT _
  have eq := Nat.eq_zero_of_le_zero endT
  simp [eq,stream,stamped]

def sourceEdge (a : ℕ→ℝ) (K : ℝ) (s t : ℕ) (word : List (ℝ×ℝ)) :=
  Anchored K (a s) (a (t-1)) word

lemma cellOfSlot (rule : ℕ→ℕ→List (ℝ×ℝ)→Prop) (r : Register) {X : Slot n a C} {L : List (Slot n a C)}
    (mem:X∈L) (m : measurable L) :
    cellLaw rule r ((X.root.history.top.birth:ℕ),X.block) ↔
      rule X.left X.right (r (X.root.history.top.birth:ℕ) X.block).cell.tree.word := by
  obtain ⟨time,left⟩:=slotKey mem m
  simp only [cellLaw,time,left]

lemma datedAdvance {sites : List Site} {rule : ℕ→ℕ→List (ℝ×ℝ)→Prop} (time : Timed 0 sites n)
    {f : Site} (mem:f∈sites) {L : List (Slot n a C)} (p : Page n a C pos f L) (r : Register)
    (v : Saved p.step.head.block) (old : Aligned pos f.beginning L) (m : measurable L)
    (ok : datedLaw a pos rule sites r f.beginning)
    (paid : rule p.step.head.left f.domain.stop v.cell.tree.word) :
    datedLaw a pos rule sites (r.write p.id p.step.head.block v) f.domain.stop := by
  intro t ht date k hk
  have inc := (time.siteBounds.2 f mem).2.1
  rcases ht.lt_or_eq with early|rfl
  · have before : t≤f.beginning := by
      by_contra! h
      rcases date with rfl|⟨g,hg,endg⟩
      · omega
      rcases time.compareSites mem hg with rfl|lt|gt
      · omega
      · have := (time.siteBounds.2 g hg).2.1;omega
      · omega
    have kid := stampedBound _ _ hk
    rw [sourceLength] at kid
    have prev:=ok t before date k hk
    unfold cellLaw at prev ⊢
    rwa [r.previous _ _ _ _ _ (by have := p.time;omega)]
  · have aligned := p.aligned old
    have measured := p.measured old m
    rw [←aligned.nominal,←stamps _ measured] at hk
    obtain ⟨X,hX,rfl⟩:=List.mem_map.mp hk
    apply (cellOfSlot _ _ hX measured).mpr
    rcases List.mem_cons.mp hX with rfl|tail
    · have birth : (p.step.head.root.history.top.birth:ℕ)=(p.id:ℕ) := by rw [p.step.ancestry];rfl
      rw [birth,r.written,p.step.interval.2,p.time]
      exact paid
    · have prior : X∈L := p.step.split ▸ List.mem_append_right _ tail
      have key := stampedMember X L prior m
      rw [old.nominal] at key
      have be := (slotKey prior m).1
      have behind := p.step.behind X tail
      rw [r.previous _ _ _ _ _ (by omega)]
      exact (cellOfSlot _ _ prior m).mp
        (ok _ le_rfl (time.beginFence f mem) _ key)

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware
open PilotFrontier.Frozen (actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

def EdgeSpan (a : ℕ→ℝ) (K : ℝ) (s e : ℕ) (w : List (ℝ×ℝ)) :=
  (s=e ∧ w=[]) ∨ (s<e ∧ sourceEdge a K s e w)

lemma EdgeSpan.join {K : ℝ} (k1 : 1≤K) (nn : ∀i,0≤a i) (rise : ∀i,a (i+1)≤K*a i)
    {s t e : ℕ} {u v : List (ℝ×ℝ)} (left : EdgeSpan a K s t u) (right : EdgeSpan a K t e v) :
    EdgeSpan a K s e (u++v) := by
  rcases left with ⟨rfl,rfl⟩|⟨st,l⟩
  · simpa using right
  rcases right with ⟨rfl,rfl⟩|⟨te,r⟩
  · rw [List.append_nil];exact Or.inr ⟨st,l⟩
  have cross : a t≤K*a (t-1) := by simpa only [show t-1+1=t by omega] using (rise (t-1))
  exact Or.inr ⟨st.trans te,ordinaryJoin k1 (nn _) cross l r⟩

lemma sourceSplit (r : Register) {K : ℝ} (k1:1≤K) (nn : ∀i,0≤a i) (rise : ∀i,a (i+1)≤K*a i)
    (left right : List (Slot n a C)) (m : measurable (left++right))
    (cost : ∀X∈left,sourceEdge a K X.left X.right (r X.root.history.top.birth X.block).cell.tree.word) :
    EdgeSpan a K (sourceCount right) (sourceCount (left++right)) (word (r.blocks left)) := by
  induction left with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons X rest ih =>
    have t:=ih m.1 (fun Y hy=>cost Y (List.mem_cons_of_mem _ hy))
    have h:=cost X List.mem_cons_self
    have start := m.2.1
    change X.left=sourceCount (rest++right) at start
    have stop := m.2.2.1
    change X.right=sourceCount (rest++right)+X.block.tree.word.length at stop
    have positive := blockHasRows X.block
    have endTime : sourceCount ((X::rest)++right)=X.right := by
      change (word (bins (rest++right))++X.block.tree.word).length=X.right
      rw [List.length_append,stop];rfl
    rw [endTime]
    have cell : sourceEdge a K (sourceCount (rest++right)) X.right (r X.root.history.top.birth X.block).cell.tree.word := start ▸ h
    exact t.join k1 nn rise (Or.inr ⟨by omega,cell⟩)

lemma datedSlots {K : ℝ} {r : Register} {xs : List Site} {t now : ℕ}
    (k1:1≤K) (rise : ∀i,a (i+1)≤K*a i) {L : List (Slot n a C)} (old : Aligned pos t L)
    (m : measurable L) (prior:t≤now) (date : boundary xs t)
    (law : datedLaw a pos (sourceEdge a K) xs r now) (left right : List (Slot n a C))
    (valid : measurable (left++right)) (selected : ∀X∈left,X∈L) :
    EdgeSpan a K (sourceCount right) (sourceCount (left++right)) (word (r.blocks left)) := by
  apply sourceSplit r k1 (fun i=>(pos i).le) rise left right valid
  intro X hx
  have inL := selected X hx
  have key := stampedMember X L inL m
  rw [old.nominal] at key
  exact (cellOfSlot _ _ inL m).mp (law t prior date _ key)

def Register.keyBlocks (r : Register) (s : ℕ) (bs : List Block) :=
  actuals ((stampedFrom s bs).map (fun k=>r.pair k.1 k.2))

lemma Register.keyEdges (r : Register) {K : ℝ} (k1 : 1≤K) (nn : ∀i,0≤a i) (rise : ∀i,a (i+1)≤K*a i)
    (s : ℕ) (bs : List Block)
    (law : ∀k∈stampedFrom s bs,cellLaw (sourceEdge a K) r k) :
    EdgeSpan a K s (s+(word bs).length) (word (r.keyBlocks s bs)) := by
  induction bs with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | cons B bs ih =>
    let t := (word bs).length
    let key := (s+(t+B.tree.word.length-1),B)
    have rows : stampedFrom s (B::bs)=key::stampedFrom s bs := rfl
    have ht:=ih (fun k hk=>law k (rows ▸ List.mem_cons_of_mem _ hk))
    have head:=law key (rows ▸ List.mem_cons_self)
    have posB:=blockHasRows B
    change sourceEdge a K ((s+(t+B.tree.word.length-1))+1-B.tree.word.length)
      (s+(t+B.tree.word.length-1)+1) (r key.1 B).cell.tree.word at head
    have exactL : s+(t+B.tree.word.length-1)+1-B.tree.word.length=s+t := by omega
    have exactR : s+(t+B.tree.word.length-1)+1=s+(t+B.tree.word.length) := by omega
    rw [exactL,exactR] at head
    change EdgeSpan a K s (s+(word bs++B.tree.word).length)
      (word (r.keyBlocks s bs)++(r key.1 B).cell.tree.word)
    rw [List.length_append]
    exact ht.join k1 nn rise (Or.inr ⟨by dsimp only [t] at *;omega,head⟩)

lemma Register.snapshotEdges {K : ℝ} (r : Register) (k1:1≤K) (rise : ∀i,a (i+1)≤K*a i)
    {sites : List Site} {now : ℕ} (s m : ℕ) (prior:s+m≤now) (date:boundary sites (s+m))
    (ok : datedLaw a pos (sourceEdge a K) sites r now)
    (cut : stream a pos 0 [] (s+m)=stream a pos s [] m++stream a pos 0 [] s) :
    EdgeSpan a K s (s+m) (word (actuals (r.sectionRows a pos s m))) := by
  have h:= r.keyEdges k1 (fun i=>(pos i).le) rise s (stream a pos s [] m) (by
    intro k hk
    apply ok _ prior date k
    rw [cut,stampedAppend,sourceLength];exact List.mem_append_left _ hk)
  rwa [sourceLength] at h

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware
open PilotFrontier.Frozen (actuals stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.partEdges {K : ℝ} {sites : List Site} {r : Register} (k1:1≤K) (rise : ∀i,a (i+1)≤K*a i)
    (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (old : Aligned pos f.beginning L)
    (m : measurable L) (date : boundary sites f.beginning) (law : datedLaw a pos (sourceEdge a K) sites r f.beginning) :
    EdgeSpan a K p.step.head.left f.domain.s (word (r.blocks parts.older)) ∧
      EdgeSpan a K f.domain.s f.beginning (word (r.blocks parts.localRows)) := by
  have split : L=parts.localRows++(parts.older++p.step.rest) := p.step.split.trans (by rw [parts.popped,List.append_assoc])
  have mid : sourceCount (parts.older++p.step.rest)=f.domain.s := by
    rw [sourceCount,parts.scope,sourceLength]
  have endTime : sourceCount L=f.beginning := by rw [sourceCount,old.nominal,sourceLength]
  have start : sourceCount p.step.rest=p.step.head.left := by
    rw [p.step.interval.1,durationCut _ (tailMeasure _ _ parts.measured)]
  constructor
  · have h:=datedSlots k1 rise old m le_rfl date law parts.older p.step.rest parts.measured
      (fun X hx=>split ▸ List.mem_append_right _ (List.mem_append_left _ hx))
    rwa [start,mid] at h
  · have eh:=datedSlots k1 rise old m le_rfl date law parts.localRows (parts.older++p.step.rest) (split ▸ m)
      (fun X hx=>split ▸ List.mem_append_left _ hx)
    rwa [mid,←split,endTime] at eh

lemma Page.joinEdge {K : ℝ} (k1:1≤K) (rise : ∀i,a (i+1)≤K*a i) {r : Register} {sites : List Site}
    (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (old : Aligned pos f.beginning L)
    (m : measurable L) (date : boundary sites f.beginning) (law : datedLaw a pos (sourceEdge a K) sites r f.beginning)
    {w core : List (ℝ×ℝ)} (eq : w=word (r.blocks parts.older)++core)
    (len : f.domain.s<f.domain.stop) (shape : sourceEdge a K f.domain.s f.domain.stop core) :
    sourceEdge a K p.step.head.left f.domain.stop w := by
  rw [eq]
  have pre := (p.partEdges k1 rise parts old m date law).1
  rcases pre.join k1 (fun i=>(pos i).le) rise (Or.inr ⟨len,shape⟩) with ⟨bad,_⟩|good
  · have := parts.outerStart;omega
  · exact good.2

lemma passageEdges {K : ℝ} (k1:1≤K) (rise : ∀i,a (i+1)≤K*a i) {sites : List Site}
    (r : Register) {t : ℕ} (al : Aligned pos t L) (m : measurable L) (date : boundary sites t)
    (law : datedLaw a pos (sourceEdge a K) sites r t) :
    EdgeSpan a K 0 t (word (r.blocks L)) := by
  have h:=datedSlots k1 rise al m le_rfl date law L [] (by simpa using m) (by simp)
  have out : sourceCount L=t := by rw [sourceCount,al.nominal,sourceLength]
  simpa only [List.append_nil,out,show sourceCount ([] : List (Slot n a C))=0 from rfl] using h

end
end LogisticRenewal.PilotLedger.Snapshot
