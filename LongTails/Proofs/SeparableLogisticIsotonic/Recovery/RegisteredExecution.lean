import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.BirthRegister
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.LocalSplice

namespace LogisticRenewal.PilotLedger.Snapshot
open Switch PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

def noRecord {xs : List Site} (time : Timed 0 xs n) : PagesOf xs :=
  PagesOf.fromActions time (fun _=>none) id
    (by intro f hf _;have := (time.siteBounds.2 f hf).2.1;dsimp;omega)
    (by intro f hf k bad;cases bad)

structure Recovery {J : Type*} {F : List (Slot n a C)} {xs : List Site} (P : Plan pos [] xs F)
    (ws : List Entry) (y : Draws n) (tested : ℕ→Finset J) (test : J→Query (Draws n)) where
  action : Site→Option ℕ
  start : Register
  finish : Register
  journal : Deposit xs action P start finish
  cause : ∀f∈xs,∀k,action f=some k → coveredBy ws y tested test k f.domain.stop

lemma registeredDuration {top : ℕ→ℝ} {A : ℝ}
    {T : Layout a (fun i=>a i^2) (span 0 n C)} {F : List (Slot n a C)}
    (P : Plan pos [] T.sites F) (np : 0<n) (big : 2^20≤A) (cap : C≤2^85*A^894)
    (c1 : 1≤C) (x : Exact a (fun i=>a i^2) top A T)
    (pay : T.Paid (1+A^330) (A^880)) (sep : T.disjoint) (under : ∀i,top i≤a i)
    (prices : ∀j,∀w∈P.tests j,(∀k,0≤w k) ∧ Frozen.square w (fun i=>a i)≤3*C)
    (aligned : Aligned pos n F) (meas : measurable F)
    (logs : ∀X∈F,Real.log X.root.moment.mass≤A^800) :
    let move := lottery a np
    let test (w : Fin n→ℝ) := Frozen.angular T.chronology (clockId np) move Draws.book w (fun i=>a i)
      (by linarith only [big] : 0<A)
    (∀y,Realized (T.chronology.map move) (blank n) y →
      Nonempty (Recovery P T.chronology y (cuts P) test)) →
    ∃y,∃d : Recovery P T.chronology y (cuts P) test,
      Realized (T.chronology.map move) (blank n) y ∧
      (n:ℝ)/2≤(word (PilotFrontier.Frozen.actuals (d.finish.rows F))).length := by
  classical
  intro move test physical
  let run y := Realized (T.chronology.map move) (blank n) y
  have time : Timed 0 T.sites n := by simpa only [span,Nat.zero_add] using (physicalCalendar x).1
  have old : @Aligned n a C pos 0 [] := ⟨rfl,by simp,by simp [separated]⟩
  let selected (y : Draws n) (h : run y) := Classical.choice (physical y h)
  let pages y := if h : run y then (selected y h).journal.pages time old trivial else noRecord time
  have risk i := P.invoice np big cap c1 x pay sep under prices aligned.intervals logs i
  obtain ⟨y,runY,kept⟩ := physicalDuration np big cap x pay sep pos under (cuts P) test
    (fun i _=> (risk i).1) (fun i _=> (risk i).2) pages (by
      intro y hy f hf k act
      have yes : run y := hy
      have result : (selected y yes).action f=some k := by
        change (if h : run y then (selected y h).journal.pages time old trivial else noRecord time).rewind f.domain.stop=some k at act
        simpa only [yes,dite_true,Deposit.pages,PagesOf.fromActions,time.decision _ hf] using act
      exact (selected y yes).cause _ hf k result)
  have yes : run y := runY
  refine ⟨y,selected y yes,runY,?_⟩
  have rowEq : (pages y).rows n=(selected y yes).finish.rawAt a pos n := by
    simp only [pages,yes,dite_true,Deposit.pages,PagesOf.fromActions]
  rw [rowEq,(selected y yes).finish.readDate aligned meas] at kept
  exact kept

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}
variable {L F : List (Slot n a C)} {xs : List Site}

def Located (globalCuts : ℕ→Finset (Fin n→ℝ)) {f : Site} (p : Page n a C pos f L) :=
  ∀ (k : ℕ), p.step.head.left ≤ k → k < f.domain.stop → p.maps ⊆ globalCuts k

def AllLocated (g : ℕ→Finset (Fin n→ℝ)) :
    {L F : List (Slot n a C)} → {xs : List Site} → Plan pos L xs F → Prop
  | _,_,_,.done _ => True
  | _,_,_,.more p rest => Located g p ∧ AllLocated g rest

lemma Plan.located (P : Plan pos L xs F) {s t : ℕ} (time : Timed s xs t) :
    AllLocated (cuts P) P := by
  classical
  let g := cuts P
  have gate (j : Fin n) (_lo : s≤(j:ℕ)) : P.tests j ⊆ P.tests j := fun _ m=>m
  have go {l k : List (Slot n a C)} {fs : List Site} (T : Plan pos l fs k) {x z : ℕ}
      (clock : Timed x fs z) (read : ∀j:Fin n,x≤(j:ℕ) → T.tests j ⊆ P.tests j)
      (keep : ∀i,exposed k i ⊆ exposed F i) : AllLocated g T := by
    induction T generalizing x with
    | done => trivial
    | more p R ih =>
      cases clock with
      | cons fst lst adv later =>
        have id : x≤(p.id:ℕ) := by have := p.time;omega
        constructor
        · intro i low high w mem
          have belongs := (R.cover i).trans (keep i) (p.atRisk i ⟨low,high⟩)
          change w∈(exposed F i).biUnion P.tests
          apply Finset.mem_biUnion.mpr
          exact ⟨p.id,belongs,read p.id id (by simpa only [Plan.tests,ite_self,ite_true] using mem)⟩
        · apply ih later _ keep
          intro j st w mem
          have ne : j≠p.id := by intro e;have := p.time;rw [e] at st;omega
          exact read j (adv.le.trans st) (by simpa only [Plan.tests,ite_eq_right ne] using mem)
  exact go P time gate (fun _ _ ok=>ok)

lemma Located.paid {f : Site} {p : Page n a C pos f L} {g : ℕ→Finset (Fin n→ℝ)}
    (located : Located g p) {A : ℝ} (ap : 0<A) (np : 0<n)
    (ws : List Entry) (y : Draws n) (w : Fin n→ℝ) (mem : w∈p.maps)
    (alarm : A^440/16≤Frozen.dot w y.book) :
    coveredBy ws y g (fun v=>Frozen.angular ws (clockId np) (lottery a np) Draws.book v (fun i=>a i) ap)
      p.step.head.left f.domain.stop := by
  right
  intro i low high
  refine ⟨w,located i low high mem,?_⟩
  have zero : Frozen.dot w (blank n).book=0 := by simp [blank,Frozen.dot]
  simp only [Switch.Query.hit,Frozen.angular,zero,sub_zero,ite_eq_left alarm]
  norm_num

lemma biasRoom {A C : ℝ} (big : 2^110≤A) (rate : C≤2^85*A^894) :
    (2^15/A^456)*C≤A^440/16 := by
  have pos : 0<A := by linarith only [big]
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2^110) big 2
  have room : (2:ℝ)^104≤A^2 := by norm_num at sq ⊢;linarith only [sq]
  have times := mul_le_mul_of_nonneg_right room (pow_nonneg pos.le 894)
  have mult : A^2*A^894=A^440*A^456 := by rw [←pow_add,←pow_add]
  have pp := pow_pos pos 456
  rw [div_mul_eq_mul_div,div_le_div_iff₀ pp (by norm_num : (0:ℝ)<16)]
  rw [←mult]
  linarith only [times,mul_le_mul_of_nonneg_left rate (show 0≤(2:ℝ)^19 by positivity)]

end
end LogisticRenewal.PilotLedger.Snapshot
