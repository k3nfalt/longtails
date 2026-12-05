import LongTails.Proofs.SeparableLogisticTower.Geometry
import LongTails.Proofs.SeparableLogisticNestedLifts.Inactive

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

def blocks (C:ℕ) (J:ℕ→ℕ):ℕ→ℕ
| 0=>C
| r+1=>blocks C J r*(2*J r)

def clock (f:ℕ→ℕ) (J:ℕ→ℕ):ℕ→ℕ→ℕ
| 0=>f
| r+1=>StackClock.next (clock f J r) (2*J r)

def weights {n:ℕ} (C:ℕ) (f:ℕ→ℕ) (J:ℕ→ℕ) (D:ℕ→Schedule) (w:ℕ→Fin n→ℝ):
    (r:ℕ)→ℕ→Fin (countRows n r)→ℝ
| 0=>w
| r+1=>extended (clock f J r) (blocks C J r) (D r) (weights C f J D w r)

def tags {n:ℕ} (C:ℕ) (f:ℕ→ℕ) (J:ℕ→ℕ) (tag₀:ℕ→Fin n→Option Bool):
    (r:ℕ)→ℕ→Fin (countRows n r)→Option Bool
| 0=>tag₀
| r+1=>Nine.tag (clock f J r) (blocks C J r) (J r) (tags C f J tag₀ r)

lemma ordered {f:ℕ→ℕ} (M:StrictMono f) (J:ℕ→ℕ) (r:ℕ):StrictMono (clock f J r):=by
  induction r with
  | zero=>exact M
  | succ r ih=>
    intro i j lt'
    exact Nat.add_lt_add_of_le_of_lt (ih.monotone (Nat.div_le_div_right lt'.le)) lt'

lemma origin (f J:ℕ→ℕ) (r:ℕ):clock f J r 0=f 0:=by
  induction r with
  | zero=>rfl
  | succ r ih=>simpa only [clock,StackClock.next,Nat.zero_div,Nat.add_zero] using ih

lemma billing {n C:ℕ} {f J:ℕ→ℕ} {D:ℕ→Schedule} {w:ℕ→Fin n→ℝ} (M:StrictMono f)
    (seed:∀h<C,(D 0).weight (C-1-h)=cumulative w (f (h+1))-cumulative w (f h))
    (r:ℕ) (length:∀j<r,(D j).length=J j) (positive:∀j<r,0<J j)
    (fund:∀j<r,∀h<blocks C J (j+1),(D (j+1)).weight h=flat (D j) h):
    ∀h<blocks C J r,(D r).weight (blocks C J r-1-h)=
      cumulative (weights C f J D w r) (clock f J r (h+1))-cumulative (weights C f J D w r) (clock f J r h):=by
  induction r with
  | zero=>exact seed
  | succ r ih=>
    have prev:=ih (fun j jc=>length j (by omega)) (fun j jc=>positive j (by omega)) (fun j jc=>fund j (by omega))
    let K:=2*J r
    let G:=clock f J r
    let c:=blocks C J r
    have len:2*(D r).length=K:=by rw [length r (by omega)]
    have kp:0<K:=by have:=positive r (by omega);dsimp only [K];omega
    have M':StrictMono G:=ordered M J r
    let w':=weights C f J D w r
    let A:=ledger G c (D r) w' M' prev
    intro h hc
    change h<c*K at hc
    let v:=c*K-1-h
    have vc:v<c*K:=by dsimp only [v];omega
    have vh:c*K-1-v=h:=by dsimp only [v];omega
    have ic:v%K<2*(D r).length:=by rw [len];exact Nat.mod_lt _ kp
    have x:=A.payment M'.monotone ((Nat.div_lt_iff_lt_mul kp).mpr vc) ic
    dsimp only at x
    rw [len,Nat.div_add_mod'] at x
    rw [reversePayment,vh] at x
    change (D (r+1)).weight v=_
    rw [fund r (by omega) v vc]
    unfold flat
    rw [len]
    exact x.symm

lemma paid {n C:ℕ} {f J:ℕ→ℕ} {D:ℕ→Schedule} {w:ℕ→Fin n→ℝ} {m:ℕ}
    {P:ℝ} (pp:1≤P) (M:StrictMono f) (fp:0<f 0)
    (seed:∀t<f C,∃i,1/P^m≤w t i)
    (r:ℕ) (length:∀j<r,(D j).length=J j) (positive:∀j<r,0<J j)
    (receipts:∀j<r,∀h<blocks C J j,∀v<(D j).length,∀b,1/P^(m+4*(j+1))≤(D j).amount h v b):
    ∀t<clock f J r (blocks C J r),∃i,1/P^(m+4*r)≤weights C f J D w r t i:=by
  induction r with
  | zero=>simpa only [Nat.mul_zero,Nat.add_zero,weights,clock,blocks,countRows] using seed
  | succ r ih=>
    have prev:=ih (fun j h=>length j (by omega)) (fun j h=>positive j (by omega)) (fun j h=>receipts j (by omega))
    intro t live
    let f':=clock f J r
    let c:=blocks C J r
    let D':=D r
    let w':=weights C f J D w r
    have mono:=ordered M J r
    have start:0<f' 0:=by rw [show f' 0=f 0 from origin ..];exact fp
    have len:(D r).length=J r:=length r (by omega)
    have kp:0<2*J r:=by have:=positive r (by omega);omega
    change t<StackClock.next f' (2*J r) (c*(2*J r)) at live
    rw [boundary _ _ _ kp,←len] at live
    rcases Nine.clock_split mono c (D r).length live with ⟨s,sc,rfl⟩|⟨h,hc,j,jc,b,rfl⟩
    · obtain ⟨i,hit⟩:=prev s sc
      refine ⟨i.succ.succ,?_⟩
      have W:=(Nine.stamped_actions mono c D' w' (fun _ _=>none) sc start).1
      change _≤extended f' c D' w' _ i.succ.succ
      rw [W]
      have fee:1/P^(m+4*(r+1))≤1/P^(m+4*r):=one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le pp) _)
        (pow_le_pow_right₀ pp (by omega))
      exact fee.trans hit
    · refine ⟨Nine.row b,?_⟩
      have W:=(Nine.proper_actions mono c D' w' (fun _ _=>none) hc jc b).1
      change _≤extended f' c D' w' _ _
      rw [W,Nine.pick,ite_eq_left rfl]
      exact receipts r (by omega) h hc j jc b

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock Envelope SeparableLogisticNestedPair
noncomputable section

def inherited (C:ℕ) (f J:ℕ→ℕ) (t:ℕ):ℕ→ℕ
| 0=>t
| r+1=>stamp (clock f J r) (blocks C J r) (2*J r) (inherited C f J t r)

def index {n:ℕ} (i:Fin n):(r:ℕ)→Fin (countRows n r)
| 0=>i
| r+1=>(index i r).succ.succ

def address (C:ℕ) (f J:ℕ→ℕ) (t r:ℕ):=blocks C J r-1-oldBlock (clock f J r) (blocks C J r) (inherited C f J t r)

def shift {n:ℕ} (C:ℕ) (f J:ℕ→ℕ) (D:ℕ→Schedule) (w:ℕ→Fin n→ℝ) (u:ℕ→Tilt) (k:ℕ→ℝ) (t r:ℕ):=
  let z:=oldState (clock f J r) (blocks C J r) (D r) (k r) (weights C f J D w r) (inherited C f J t r)
  (u r).correction (k r) z.p z.m

lemma live {C t:ℕ} {f J:ℕ→ℕ} (tc:t<f C) (r:ℕ) (positive:∀j<r,0<J j):
    inherited C f J t r<clock f J r (blocks C J r):=by
  induction r with
  | zero=>exact tc
  | succ r ih=>
    have prev:=ih (fun j h=>positive j (by omega))
    change _<StackClock.next _ (2*J r) (blocks C J r*(2*J r))
    rw [boundary _ _ _ (by have:=positive r (by omega);omega)]
    exact (Nine.stamp_bounds (2*J r) prev).2

lemma after {C t:ℕ} {f J:ℕ→ℕ} (first:f 0≤t) (r:ℕ):clock f J r 0≤ inherited C f J t r:=by
  rw [origin]
  induction r with
  | zero=>exact first
  | succ r ih=>
    change f 0≤stamp _ _ _ _
    dsimp only [stamp];split <;> omega

lemma digit_zero {C t:ℕ} {f J:ℕ→ℕ} (M:StrictMono f) (first:f 0≤t) (tc:t<f C)
    (r:ℕ) (positive:∀j≤r,0<J j):
    address C f J t (r+1)=address C f J t r*(2*J r):=by
  exact inherited_group (ordered M J r) (ordered M J (r+1))
    (by have:=positive r le_rfl;omega) (after first r) (live tc r (fun j h=>positive j h.le))

lemma replay {n C t:ℕ} {f J:ℕ→ℕ} (D:ℕ→Schedule) (w:ℕ→Fin n→ℝ) (u:ℕ→Tilt) (k:ℕ→ℝ)
    (G:Fin n→Fin n→ℝ) (i:Fin n) (tc:t<f C) (r:ℕ) (length:∀j<r,(D j).length=J j)
    (stage:∀j<r,Layer (clock f J j) (blocks C J j) (D j) (weights C f J D w j) (u j) (k j)):
    orbit (grams G u k r) (weights C f J D w r) (inherited C f J t r) (index i r)=
      compose (fun j=>(u j).unit (k j)) (shift C f J D w u k t) (orbit G w t i) r:=by
  induction r with
  | zero=>rfl
  | succ r ih=>
    have old:=ih (fun j h=>length j (by omega)) (fun j h=>stage j (by omega))
    let L:=stage r (by omega)
    have vc:=live (J:=J) tc r (fun j h=>by rw [←length j (by omega)];exact (stage j (by omega)).length)
    have eq:=(L.stamped (grams G u k r) vc).1
    have read:=congrFun eq (index i r).succ.succ
    change orbit _ _ (stamp _ _ (2*(D r).length) _) _=
      (u r).unit (k r)*(orbit (grams G u k r) (weights C f J D w r) (inherited C f J t r) (index i r))+shift C f J D w u k t r at read
    rw [length r (by omega),old] at read
    exact read

end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
