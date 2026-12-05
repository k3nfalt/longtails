import LongTails.Proofs.SeparableLogisticIsotonic.SquareLeaf
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.MarkerOffer
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.RegisteredExecution
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.BirthRegister
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalSplice

namespace LogisticRenewal.PilotLedger.RawHardware
open Motif Weighted Seal PilotFrontier MixedPilot
noncomputable section

def seed (K:ℝ) := 1/(2^20 * K^2)

lemma width {K:ℝ} (k1:1≤K) : 0<seed K ∧ seed K≤1/(64*K) ∧ seed K≤1/64 := by
  have kp:=zero_lt_one.trans_le k1
  have s:64*K≤2^20*K^2:=by nlinarith only [mul_le_mul_of_nonneg_right k1 kp.le,k1]
  exact ⟨by unfold seed;positivity,one_div_le_one_div_of_le (by positivity) s,
    one_div_le_one_div_of_le (by norm_num) (by linarith only [k1,s])⟩

lemma lengthRoom {K M:ℝ} (k1:1≤K) (mp:0<M) :
    ∃J:ℕ, M≤seed K*((2:ℝ)^(J+1)-1) ∧
      (J:ℝ)≤2*Real.log (max 512 (2*M/seed K))+1 := by
  let V:=max 512 (2*M/seed K)
  obtain ⟨J,lo,_,len⟩:=Octave.stageDepth (show 512≤V from le_max_left _ _)
  have z:0<seed K:=(width k1).1
  have b:2*M/seed K≤(2:ℝ)^J:=(le_max_right _ _).trans lo
  have pos:1≤(2:ℝ)^J:=one_le_pow₀ (by norm_num)
  have out:= (div_le_iff₀ z).mp b
  refine ⟨J,?_,len⟩
  rw [pow_succ]
  nlinarith only [out,mul_le_mul_of_nonneg_right pos z.le,mp]

lemma startWidth {K x:ℝ} (k1:1≤K) (minTarget:1/(16*K)≤x) :
    seed K≤x := (width k1).2.1.trans
    ((one_div_le_one_div_of_le (by positivity:0<16*K) (by linarith only [k1])).trans minTarget)

lemma funding {K S a q h:ℝ} (k1:1≤K) (qpos:0<q) (cap:q≤K)
    (lo:1/2≤a) (sn:0≤S) :
    1/(16*K)≤demand S (2*a) h q ∧ 1/(16*K)≤64*((S+a)/q) := by
  have kp:=zero_lt_one.trans_le k1
  have frac:1/(16*K)≤(S+a)/q:=by
    rw [div_le_div_iff₀ (by positivity:0<16*K) qpos]
    nlinarith only [cap,mul_le_mul_of_nonneg_right (show 1/2≤S+a by linarith only [sn,lo]) kp.le,kp.le]
  have next:0≤(S+a)/q:=div_nonneg (by linarith only [sn,lo]) qpos.le
  have small:1/(16*K)≤64*((S+a)/q):=by linarith only [frac,next]
  refine ⟨small.trans ?_,small⟩
  apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply div_le_div_of_nonneg_right _ qpos.le
  linarith only [lo]

lemma clipTarget {K N P a:ℝ} (k1:1≤K) (pp:0<P) (upper:P≤4*K)
    (low:1/2≤a) (tail:a≤N) : 1/(16*K)≤N/(2*P) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have kp:=zero_lt_one.trans_le k1
  nlinarith only [upper,mul_le_mul_of_nonneg_right (low.trans tail) kp.le]

lemma fixedDyad {K x total:ℝ} {J:ℕ} (k1:1≤K) (small:1/(16*K)≤x) (ub:x≤total)
    (room:total≤seed K*((2:ℝ)^(J+1)-1)) :
    ∃init:ℝ,∃t:ℕ,0<t ∧ t≤J+1 ∧ seed K/3≤ init ∧ init≤seed K ∧ mass init t=x ∧
      Edges (Motif.word (raw init) (fun _=>1) 0 t) 2 init (x/2) x ∧
      ∀pair∈Motif.word (raw init) (fun _=>1) 0 t,seed K/3≤pair.1 := by
  have low:=startWidth k1 small
  obtain ⟨init,t,tp,tl,ip,hi,lo,sum⟩:=chooseDyad ((width k1).1.trans_le low) (width k1).1 (ub.trans room)
  rw [min_eq_left low] at lo
  refine ⟨init,t,tp,tl,lo,hi,sum,by simpa only [sum] using dyadEdges ip tp (le_refl (2:ℝ)),?_⟩
  intro v hv
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hv
  change seed K/3≤ init*2^(0+(i:ℕ))
  exact lo.trans (le_mul_of_one_le_right ip.le (one_le_pow₀ (by norm_num)))

lemma connector {K g last a r:ℝ} (kp:1≤K) (gn:g≤seed K) (ln:seed K/8≤last)
    (lastRaw:a/K≤last) (input:r≤K*a) :
    g≤8*last ∧ r≤K^2*last := by
  have nn:=zero_lt_one.trans_le kp
  have src: a≤last*K:=(div_le_iff₀ nn).mp lastRaw
  exact ⟨by linarith only [gn,ln],by nlinarith only [input,mul_le_mul_of_nonneg_left src nn.le]⟩

end
end LogisticRenewal.PilotLedger.RawHardware

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier Weighted
open PilotFrontier.Frozen (Pair actuals originals stream index unitBlock stateHeight)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

lemma Page.timeHeight (p : Page n a C pos f L) (old : Aligned pos f.beginning L) :
    p.height=stateHeight a pos (f.domain.stop-1) := by
  have endp := (p.aligned old).nominal
  have len := p.time
  let j := f.domain.stop-1
  have id : f.domain.stop=j+1 := by dsimp only [j];omega
  change p.step.head.block::bins p.step.rest=stream a pos 0 [] f.domain.stop at endp
  have next := endp.trans (congrArg (stream a pos 0 []) id)
  change p.step.head.block::_=(_::_) at next
  simpa only [Nat.zero_add,stateHeight,Page.height,j] using congrArg (fun x : Block=>x.tree.height) (List.cons.inj next).1

lemma pairedOrder (l : List Pair) (original : ordered (originals l)) : ordered (actuals l) := by
  induction l with
  | nil => trivial
  | cons X l ih =>
    refine ⟨ih original.1,?_⟩
    intro B mem
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp mem
    rw [X.height_eq,Y.height_eq]
    exact original.2 Y.original (List.mem_map.mpr ⟨_,hY,rfl⟩)

structure LocalFunds (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s)
    (r : Register) (U : ℝ) : Prop where
  sorted : ordered (r.blocks parts.localRows)
  width : PilotFrontier.Frozen.corridor (r.rows parts.localRows)
  paid : funded (r.blocks parts.localRows) (U-rent (r.blocks (parts.older++p.step.rest)))

lemma Page.localFunds (p : Page n a C pos f L) (parts : PartitionAt p f.domain.s) (r : Register)
    {U : ℝ} (all : sound r L) (paid : funded (r.blocks L) U) : LocalFunds p parts r U := by
  have eq : L=parts.localRows++(parts.older++p.step.rest) := p.step.split.trans (by rw [parts.popped,List.append_assoc])
  have id := (congrArg r.blocks eq).trans (r.parts ..).1
  refine ⟨pairedOrder _ ?_,r.width _ (fun X hx=>all _ (eq ▸ List.mem_append_left _ hx)),PilotFrontier.Frozen.paidSuffix _ _ (id ▸ paid)⟩
  rw [r.original,parts.inner];exact (PilotFrontier.Frozen.streamSpan ..).2

lemma streamFloor (s m : ℕ) (amp : ∀i,1≤a i) :
    ∀B∈stream a pos s [] m,1≤B.tree.height := by
  induction m with
  | zero => simp [stream]
  | succ m ih =>
    let L := stream a pos s [] m
    let add := PilotFrontier.Frozen.unitBlock (a (s+m)) (pos _)
    have one : 1≤add.tree.height := (amp _).trans (PilotFrontier.Frozen.unitHeight (pos (s+m))).symm.le
    have push (l : List Block) (cell : Block) (ch : 1≤cell.tree.height) (low : ∀B∈l,1≤B.tree.height) :
        ∀B∈index l cell,1≤B.tree.height := by
      induction l generalizing cell with
      | nil => simpa [index,PilotFrontier.Frozen.pushAux] using ch
      | cons E l go =>
        by_cases up : E.tree.height<cell.tree.height
        · have en := (PilotFrontier.Frozen.glueRange E cell up.le).1
          have root := (low _ (List.mem_cons_self ..)).trans en
          simpa [index,PilotFrontier.Frozen.pushAux,up] using go (glue E cell up.le) root (fun B hb=>low _ (List.mem_cons_of_mem _ hb))
        · simpa only [index,PilotFrontier.Frozen.pushAux,dite_eq_right up] using
            (show ∀B∈cell::E::l,1≤B.tree.height from by
              intro B hb;rcases List.mem_cons.mp hb with rfl|prior;exact ch;exact low _ prior)
    exact push L add one ih

lemma localHard {s m : ℕ} {q h : ℝ} (data : AtLast a (fun i=>a i^2) s m q h)
    {ls : List Pair} (source : originals ls=stream a pos s [] m) (amp : ∀i,1≤a i)
    {D : ℝ} (ready : Ready a pos C D (span s (m+1) q)) (dp : 0≤D) :
    let S := roll a s m
    blockMass (originals ls)=S ∧ S^2≤q*blockEnergy (originals ls) ∧
      (∀X∈ls,1≤X.original.tree.height ∧ X.original.tree.height≤h) := by
  intro S
  rw [source]
  have pile := PilotFrontier.Frozen.streamSpan a pos s m
  have totals := pile.1.totals
  have rate := pile.1.upper pos pile.2 data.prior
  have orig := ready.source
  simp only [span,Nat.add_sub_cancel_left] at orig
  have price := PilotFrontier.Frozen.streamRent a pos orig
  have en := roll_pos (fun i=>a i^2) (fun i=>sq_pos_of_pos (pos i)) s data.nonempty
  rw [←totals.2] at en
  refine ⟨totals.1,?_,?_⟩
  · dsimp only [S];rw [←totals.1]
    exact (PilotFrontier.Frozen.rentSquare _).trans (mul_le_mul_of_nonneg_right (by linarith only [price,dp]) en.le)
  · intro X hx
    have mem : X.original∈stream a pos s [] m := source ▸ List.mem_map.mpr ⟨_,hx,rfl⟩
    exact ⟨streamFloor s m amp _ mem,rate _ mem⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open PilotFrontier
open PilotFrontier.Frozen (Pair stream actuals)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

def stampedFrom (s : ℕ) (l : List Block) :=
  (stamped l).map (fun k=>(s+k.1,k.2))

lemma stampedAppend (l t : List Block) :
    stamped (l++t)=stampedFrom (word t).length l++stamped t := by
  induction l with
  | nil => simp [stamped,stampedFrom]
  | cons B l ih =>
    have hp := blockHasRows B
    simp only [List.cons_append,stamped,ih,stampedFrom,List.map_cons,List.cons.injEq,
      appendRows,List.length_append,Prod.mk.injEq,and_true]
    omega

def Register.sectionRows (r : Register) (a : ℕ→ℝ) (pos : ∀i,0<a i) (s m : ℕ) : List Pair :=
  (stampedFrom s (stream a pos s [] m)).map (fun k=>r.pair k.1 k.2)

lemma Register.originalSection (r : Register) (s m : ℕ) :
    PilotFrontier.Frozen.originals (r.sectionRows a pos s m)=stream a pos s [] m := by
  unfold Register.sectionRows stampedFrom PilotFrontier.Frozen.originals
  simp only [List.map_map]
  generalize stream a pos s [] m=l
  induction l with
  | nil => rfl
  | cons B l ih => exact congrArg (B::·) ih

lemma Register.sectionSize (r : Register) (s m : ℕ)
    (cut : stream a pos 0 [] (s+m)=stream a pos s [] m++stream a pos 0 [] s) :
    r.rawAt a pos (s+m)=r.rawAt a pos s+(word (actuals (r.sectionRows a pos s m))).length := by
  unfold Register.rawAt Register.dateRows Register.sectionRows
  rw [cut,stampedAppend,sourceLength,List.map_append,List.sum_append,Nat.add_comm]
  congr 1
  generalize stampedFrom s (stream a pos s [] m)=rows
  unfold actuals
  induction rows with
  | nil => rfl
  | cons k l ih =>
    simp only [List.map_cons,List.sum_cons,word,List.length_append,←ih]
    exact Nat.add_comm ..

lemma Register.partStart (r : Register) {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (parts : PartitionAt p f.domain.s) :
    r.rawAt a pos f.domain.s=r.liveSize p.step.rest+r.liveSize parts.older := by
  rw [←r.sizeAppend,Register.rawAt,←parts.scope,Register.liveSize,r.countRows _ parts.measured]

lemma Register.retainedSize (r : Register) {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (parts : PartitionAt p f.domain.s) (old : Aligned pos f.beginning L) (ok : measurable L)
    (v : Saved p.step.head.block) (s m : ℕ) (start : f.domain.s=s)
    (cut : stream a pos 0 [] (s+m)=stream a pos s [] m++stream a pos 0 [] s)
    (room : r.liveSize parts.older+(word (actuals (r.sectionRows a pos s m))).length≤v.cell.tree.word.length) :
    r.rawAt a pos (s+m)≤(r.write p.id p.step.head.block v).rawAt a pos f.domain.stop := by
  rw [r.sectionSize s m cut,r.writeSize p old ok]
  have part := r.partStart p parts
  have id := congrArg (r.rawAt a pos) start
  omega

lemma Register.ordinarySize (r : Register) {f : Site} {L : List (Slot n a C)} (p : Page n a C pos f L)
    (parts : PartitionAt p f.domain.s) (old : Aligned pos f.beginning L) (ok : measurable L)
    (v : Saved p.step.head.block) (core : List (ℝ×ℝ))
    (eq : v.cell.tree.word=word (r.blocks parts.older)++core)
    (enough : r.liveSize parts.localRows+(f.domain.stop-f.beginning)≤core.length) :
    r.rawAt a pos f.beginning+(f.domain.stop-f.beginning)≤
      (r.write p.id p.step.head.block v).rawAt a pos f.domain.stop := by
  apply r.stepSize p old ok
  rw [parts.popped,r.sizeAppend,eq,List.length_append]
  change _≤r.liveSize parts.older+core.length
  omega

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
open PilotFrontier.Frozen (Pair actuals originals corridor capped drift stream)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i} {f : Site} {L : List (Slot n a C)}

def Register.datePairs (r : Register) (a : ℕ→ℝ) (pos : ∀i,0<a i) (t : ℕ) : List Pair :=
  (stamped (stream a pos 0 [] t)).map (fun x=>r.pair x.1 x.2)

lemma Register.dateIs (r : Register) {t : ℕ} (old : Aligned pos t L) (ok : measurable L) :
    r.datePairs a pos t=r.rows L := by
  rw [Register.datePairs,Register.rows,stamps L ok,old.nominal]

lemma Register.olderPairs (r : Register) (j t : ℕ) (B : Block) (v : Saved B) (early : t≤j) :
    (r.write j B v).datePairs a pos t=r.datePairs a pos t := by
  unfold Register.datePairs
  apply List.map_congr_left
  intro x hx
  have date := stampedBound _ _ hx
  rw [sourceLength] at date
  unfold Register.pair
  simp only [r.previous _ _ _ _ _ (date.trans_le early)]

lemma Register.sectionSplit (r : Register) (s m : ℕ)
    (scope : stream a pos 0 [] (s+m)=stream a pos s [] m++stream a pos 0 [] s) :
    r.datePairs a pos (s+m)=r.sectionRows a pos s m++r.datePairs a pos s := by
  simp only [Register.datePairs,scope,stampedAppend,sourceLength,Register.sectionRows,List.map_append]

structure SafePile (rows : List Pair) (d U : ℝ) : Prop where
  paid : funded (actuals rows) U
  cash : capped rows d
  width : corridor rows

def Archived (r : Register) (a : ℕ→ℝ) (pos : ∀i,0<a i) (legal : ℕ→Prop) (t : ℕ) (d U : ℝ) :=
  ∀k≤t,legal k → SafePile (r.datePairs a pos k) d U

lemma Register.makeArchive (r : Register) {i j t : ℕ} (B : Block) (v : Saved B) (legal : ℕ→Prop)
    (early : i≤j) (_ends : j+1=t) {d U : ℝ} (old : Archived r a pos legal i d U)
    (empty : ∀k,legal k → i<k → t≤k) (now : SafePile ((r.write j B v).datePairs a pos t) d U) :
    Archived (r.write j B v) a pos legal t d U := by
  intro k kt can
  by_cases prior : k ≤ i
  · rw [r.olderPairs _ _ _ _ (prior.trans early)];exact old k prior can
  · have eq : k=t := le_antisymm kt (empty k can (by omega))
    exact eq ▸ now

lemma Register.savedResources (r : Register) {s k : ℕ} {d U C : ℝ}
    (scope : stream a pos 0 [] (s+k)=stream a pos s [] k++stream a pos 0 [] s)
    (old : SafePile (r.datePairs a pos (s+k)) d U)
    (cost : rent (stream a pos 0 [] (s+k))≤C) (room : C+d+12≤U) :
    let keep := r.sectionRows a pos s k
    let ext := r.datePairs a pos s
    funded (actuals keep) (U-rent (actuals ext)) ∧ corridor keep ∧
      rent (actuals keep)+12≤U-rent (actuals ext) := by
  intro keep ext
  have cut := r.sectionSplit s k scope
  have paid := old.paid
  rw [cut] at paid
  have funding : funded (actuals keep++actuals ext) U := by simpa only [actuals,List.map_append] using paid
  have driftLim := PilotFrontier.Frozen.capDrift _ old.cash
  have nom : originals (r.datePairs a pos (s+k))=stream a pos 0 [] (s+k) := by
    unfold Register.datePairs originals;rw [List.map_map]
    have all (l : List Block) : (stamped l).map (fun x=>x.2)=l := by
      induction l with
      | nil => rfl
      | cons A l ih => change A::_=A::l;congr 1
    exact all _
  unfold drift at driftLim
  rw [nom,cut] at driftLim
  have m : actuals (r.sectionRows a pos s k++r.datePairs a pos s)=actuals keep++actuals ext := List.map_append
  rw [m,PilotFrontier.Frozen.rentAppend] at driftLim
  exact ⟨PilotFrontier.Frozen.paidSuffix _ _ funding,fun X hx=>old.width X (cut ▸ List.mem_append_left _ hx),
    by linarith only [driftLim,cost,room]⟩

lemma PartitionAt.originalExt {p : Page n a C pos f L} (parts : PartitionAt p f.domain.s) (r : Register) :
    r.rows (parts.older++p.step.rest)=r.datePairs a pos f.domain.s := by
  rw [Register.rows,stamps _ parts.measured,parts.scope,Register.datePairs]

end
end LogisticRenewal.PilotLedger.Snapshot
