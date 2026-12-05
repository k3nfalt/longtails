import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.ClippedEdges
import LongTails.Proofs.SeparableLogisticIsotonic.LogisticPilotSource

namespace LogisticRenewal.PilotLedger.Snapshot
open Switch PilotFrontier
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

lemma registeredProgram {top : ℕ→ℝ} {A : ℝ}
    {T : Layout a (fun i=>a i^2) (span 0 n C)} {F : List (Slot n a C)}
    (tags : PriceTags) {K : ℝ} (k1:1≤K) (rise:∀i,a (i+1)≤K*a i) (M : ℕ) (U : ℝ) (P : Plan pos [] T.sites F) (np : 0<n) (big : 2^20≤A) (cap : C≤2^85*A^894)
    (c1 : 1≤C) (x : Exact a (fun i=>a i^2) top A T)
    (pay : T.Paid (1+A^330) (A^880)) (sep : T.disjoint) (under : ∀i,top i≤a i)
    (prices : ∀j,∀w∈P.tests j,(∀k,0≤w k) ∧ Frozen.square w (fun i=>a i)≤3*C)
    (aligned : Aligned pos n F) (meas : measurable F)
    (logs : ∀X∈F,Real.log X.root.moment.mass≤A^800) :
    let move := lottery a np
    let test (w : Fin n→ℝ) := Frozen.angular T.chronology (clockId np) move Draws.book w (fun i=>a i)
      (by linarith only [big] : 0<A)
    (∀y,Realized (T.chronology.map move) (blank n) y →
      ∃ d : Recovery P T.chronology y (cuts P) test, HardwareAt a pos tags K T.sites d.finish n ∧
        underClock a pos T.sites d.finish M n ∧ sound d.finish F ∧ PilotFrontier.funded (d.finish.blocks F) U) →
    ∃y,∃d : Recovery P T.chronology y (cuts P) test,
      Realized (T.chronology.map move) (blank n) y ∧
      (n:ℝ)/2≤(word (d.finish.blocks F)).length ∧
      (word (d.finish.blocks F)).length≤M*n ∧ PilotFrontier.funded (d.finish.blocks F) U ∧
      sourceEdge a K 0 n (word (d.finish.blocks F)) ∧
      ∀v∈word (d.finish.blocks F),7/8*(RawHardware.seed K/3)≤v.1 ∧ v.1≤5/4*Motif.roll a 0 n := by
  intro move test physical
  have time : Timed 0 T.sites n := by simpa only [span,Nat.zero_add] using (physicalCalendar x).1
  obtain ⟨y,d,hy,⟨hardware,meter,valid,funded⟩,lower⟩:=registeredSelection P np big cap c1 x pay sep under
    prices aligned meas logs (fun y d=>HardwareAt a pos tags K T.sites d.finish n ∧
      underClock a pos T.sites d.finish M n ∧ sound d.finish F ∧ PilotFrontier.funded (d.finish.blocks F) U) physical
  have cover:=meter n le_rfl time.lastFence
  rw [d.finish.readDate aligned meas] at cover
  exact ⟨y,d,hy,lower,cover,funded,hardware.output k1 rise time np aligned meas valid⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier PilotFrontier.Frozen
noncomputable section

private lemma avgLower {p e:ℕ→ℝ} {s n:ℕ} {L:List Block} (S:PilotFrontier.Span p e s L n)
    (h:ℝ) (low:∀X∈L,h≤X.tree.height) : h*roll p s n≤roll e s n:=by
  induction S with
  | empty => simp [roll]
  | @add tail m k B before more ih =>
    have hi:=low B (List.mem_cons_self ..)
    have prior:=ih (fun X mem=>low X (List.mem_cons_of_mem _ mem))
    rw [roll_add,roll_add,mul_add,←more.mass,←more.energy]
    exact add_le_add prior ((mul_le_mul_of_nonneg_right hi B.mass_pos.le).trans_eq
      (by rw [B.attained,div_mul_cancel₀ _ B.mass_pos.ne']))

private lemma singleFrom {p e:ℕ→ℝ} {s n:ℕ} {L:List Block} (S:PilotFrontier.Span p e s L n)
    (O:ordered L) (H:ℝ) (pre:∀m<n,roll e s m≤H*roll p s m)
    (pos:∀i,0<p i) (win:H*roll p s n<roll e s n) : ∃B,L=[B]:=by
  cases S with
  | empty => simp [roll] at win
  | @add tail m k B before more =>
    cases tail with
    | nil => exact ⟨B,rfl⟩
    | cons D L =>
      exfalso
      have mp:0<m:=by cases before with | add _ seg => have := seg.length_pos;omega
      have sum:=pre m (by have := more.length_pos;omega)
      have bound: B.tree.height≤H:=le_of_not_gt fun bad=>
        (not_lt_of_ge sum) ((mul_lt_mul_of_pos_right bad (roll_pos p pos s mp)).trans_le (avgLower before _ O.2))
      have en:B.tree.energy≤H*B.tree.mass:=by
        have same:B.tree.height*B.tree.mass=B.tree.energy:=by rw [B.attained,div_mul_cancel₀ _ B.mass_pos.ne']
        exact same ▸ mul_le_mul_of_nonneg_right bound B.mass_pos.le
      rw [roll_add,roll_add,mul_add,←more.energy,←more.mass] at win
      exact (not_lt_of_ge (add_le_add sum en)) win

lemma majorityCollapse (a:ℕ→ℝ) (pos:∀i,0<a i) (N:ℕ) (h:2*roll a 0 N≤a N):
    ∃B,stream a pos 0 [] (N+1)=[B] := by
  let S:=roll a 0 N
  have sn:0≤S:=Finset.sum_nonneg (fun _ _=>(pos _).le)
  have e:0≤roll (fun i=>a i^2) 0 N:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have am:a N>S:=by linarith only [h,(pos N),show S=roll a 0 N from rfl]
  have cap:S*(S+a N)<a N^2:=by
    have sq:=mul_lt_mul_of_pos_right am (pos N)
    have below:=mul_le_mul_of_nonneg_right h sn
    have more:=mul_le_mul_of_nonneg_right h (pos N).le
    change 2*S*S≤_ at below
    change 2*S*a N≤_ at more
    by_cases z:S=0
    · rw [z,zero_mul];exact sq_pos_of_pos (pos N)
    · nlinarith only [sq,below,more,mul_pos (lt_of_le_of_ne sn (Ne.symm z)) (pos N)]
  have rows:=streamSpan a pos 0 (N+1)
  apply singleFrom rows.1 rows.2 S _ pos
  · simp only [roll,Nat.zero_add,Finset.sum_range_succ] at *
    dsimp only [S] at cap ⊢
    simp only [roll,Nat.zero_add] at cap ⊢
    linarith only [cap,e]
  · intro m hm
    rw [show roll (fun i=>a i^2) 0 m=∑i∈Finset.range m,a i^2 by simp [roll],
      show roll a 0 m=∑i∈Finset.range m,a i by simp [roll],Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hs:a i≤S:=by
      dsimp only [S,roll];simp only [Nat.zero_add]
      exact Finset.single_le_sum (fun j _=>(pos j).le) (Finset.mem_range.mpr (by have :=Finset.mem_range.mp hi;omega))
    nlinarith only [mul_le_mul_of_nonneg_right hs (pos i).le]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware
open PilotFrontier.Frozen (stream massBounds)
noncomputable section
variable {n : ℕ} {a : ℕ→ℝ} {C : ℝ} {pos : ∀i,0<a i}

lemma singleProgram {N:ℕ} {L:List (Slot n a C)} (r:Register) (old:Aligned pos (N+1) L)
    (good:sound r L) (strong:2*roll a 0 N≤a N) {U:ℝ} (cash:funded (r.blocks L) U):
    ∃B:Block, r.blocks L=[B] ∧ B.tree.fee≤U ∧
      31*roll a 0 (N+1)≤32*B.tree.mass ∧ 4*B.tree.mass≤5*roll a 0 (N+1) := by
  obtain ⟨B,eq⟩:=majorityCollapse a pos N strong
  have sz:=congrArg List.length (old.nominal.trans eq)
  have shape:L.length=1:=by simpa only [bins,List.length_map,List.length_cons,List.length_nil] using sz
  obtain ⟨X,id⟩:=List.length_eq_one_iff.mp shape
  subst L
  let R:Block:=(r X.root.history.top.birth X.block).cell
  have cells:r.blocks [X]=[R]:=rfl
  obtain ⟨lo,hi⟩:=massBounds (r.rows [X]) (r.width [X] good)
  change 31*blockMass _≤32*blockMass (r.blocks [X]) at lo
  change 4*blockMass (r.blocks [X])≤5*blockMass _ at hi
  rw [r.original,old.nominal,(PilotFrontier.Frozen.streamSpan a pos 0 (N+1)).1.totals.1,cells] at lo hi
  rw [cells] at cash
  refine ⟨R,cells,?_,?_,?_⟩
  · simpa only [rent,zero_add] using cash.2
  · simpa [blockMass] using lo
  · simpa [blockMass] using hi
end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware Seal
open LogisticRenewal.Thermal LogisticRenewal.Isotonic LongTails.Proofs.SeparableLogisticIsotonic CalendarSource
attribute [local instance] Piece.ng Piece.ip
noncomputable section
lemma supplyPiece {A u K Z g F phys nominal last first price:ℝ} {n j m:ℕ} {B:Block}
    (z0:10000000000≤Z) (a1:1≤A) (cn:0≤u) (uc:u≤Z^2) (gp:0<g) (k1:1≤K)
    (am:A≤F) (cap:F≤(u+1)*A) (sm:g*nominal=4*F) (sl:2*F≤g*last)
    (mass:B.tree.mass=phys) (lo:31*nominal≤32*phys) (hi:4*phys≤5*nominal)
    (len:2*envelope A u+1≤n) (ret:(n:ℝ)/2≤B.tree.word.length)
    (cm:n≤2*((envelope A u+2)*(j+1))) (du:B.tree.word.length≤m*n)
    (days:2*(j+1)*m≤⌈Z^6⌉₊) (jumpBound:jump K≤2*Z^10) (endPay:60*K≤Z^10)
    (edge:Anchored K first last B.tree.word) (rad:Radii B.tree.word)
    (floor:∀x∈B.tree.word,7/8*(seed K/3)≤x.1)
    (rails:1/2≤Z^16*(g*(7/8*(seed K/3)))) (cost:B.tree.fee+1≤price)
    (pn:0≤price) (pc:price≤2*Z^2):
    ∃E:Piece A u (Z^32) (Z^7),‖E.trace.axis‖^2≤price+1:=by
  let R:=scale g B.tree
  have NN:0≤7/8*(seed K/3):=by have :=(width k1).1;positivity
  have nonneg (x) (hx:x∈B.tree.word):0≤x.1:=NN.trans (floor x hx)
  have widened:Edges B.tree.word (2*Z^10) (2*first) (last/(8*K)) (8*K*last):=
    ⟨edge.chain.imp_of_mem_imp (fun x _ hx _ h=>h.trans (mul_le_mul_of_nonneg_right jumpBound (nonneg x hx))),
      edge.first,edge.last⟩
  have Fp:0≤F:=(zero_le_one.trans a1).trans am
  have fin:3*(g*phys)≤2*Z^10*(g*(last/(8*K))):=by
    have small:=mul_le_mul_of_nonneg_left hi gp.le
    have spare:=mul_le_mul_of_nonneg_right endPay Fp
    have gain:=mul_le_mul_of_nonneg_left sl (pow_nonneg (by linarith only [z0] : 0≤Z) 10)
    have kp:0<K:=zero_lt_one.trans_le k1
    have price:3*(g*phys)≤15*F:=by nlinarith only [small,sm]
    rw [mul_div_assoc',mul_div_assoc',le_div_iff₀ (by positivity)]
    calc
      3*(g*phys)*(8*K) ≤ (15*F)*(8*K):=mul_le_mul_of_nonneg_right price (by positivity)
      _ = 2*(60*K*F):=by ring
      _ ≤ 2*(Z^10*F):=mul_le_mul_of_nonneg_left spare (by norm_num)
      _ ≤ 2*Z^10*(g*last):=by nlinarith only [gain,mul_nonneg (pow_nonneg (by linarith only [z0]:0≤Z) 10) Fp]
  have f:m*n≤(envelope A u+2)*⌈Z^6⌉₊:=calc
    _≤m*(2*((envelope A u+2)*(j+1))):=Nat.mul_le_mul_left _ cm
    _=(envelope A u+2)*(2*(j+1)*m):=by ring
    _≤_:=Nat.mul_le_mul_left _ days
  have nr:envelope A u≤B.tree.word.length:=by
    have hi:(n:ℝ)≤2*B.tree.word.length:=by linarith only [ret]
    have nn:n≤2*B.tree.word.length:=by exact_mod_cast hi
    omega
  have size:B.tree.word.length+1≤(envelope A u+2)*(⌈Z^6⌉₊+1):=by rw [Nat.mul_succ];omega
  have mEq:R.mass=g*phys:=by dsimp only [R];rw [Seal.sm,mass]
  have hmin:A≤g*phys:=by nlinarith only [mul_le_mul_of_nonneg_left lo gp.le,sm,am,Fp]
  have hmax:g*phys≤8*(u+1)*A:=by nlinarith only [mul_le_mul_of_nonneg_left hi gp.le,sm,cap,Fp]
  refine PilotBridge.pieces (head:=g*(2*first)) (top:=g*(8*K*last)) z0 a1 cn uc hmin hmax R (sv gp B.tree B.valid) ?_ ?_ mEq ?_ fin ?_ ?_ pn pc
  · simpa only [R,sw,List.length_map] using nr
  · simpa only [R,sw,List.length_map] using size
  · simpa only [R,sw] using scaled_edges gp.le widened
  · intro x hx
    rw [show R.word=B.tree.word.map (fun u=>(g*u.1,u.2)) from sw ..] at hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    exact ⟨rails.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (floor y hy) gp.le)
      (pow_nonneg (by linarith only [z0]:0≤Z) _)),rad y hy⟩
  · simpa only [R,sf gp] using cost
end
end LogisticRenewal.PilotLedger.Snapshot
