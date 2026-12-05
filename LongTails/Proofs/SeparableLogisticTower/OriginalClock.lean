import LongTails.Proofs.SeparableLogisticTower.Transport
import LongTails.Proofs.SeparableLogisticTower.OriginalScores

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock
def massFactor (J:ℕ→ℕ) (r:ℕ):=blocks 1 J r
def extraDays (J:ℕ→ℕ):ℕ→ℕ
| 0=>0
| j+1=>extraDays J j+massFactor J (j+1)
lemma factor_succ (J:ℕ→ℕ) (r:ℕ):massFactor J (r+1)=massFactor J r*(2*J r):=rfl
lemma blocks_eq (C:ℕ) (J:ℕ→ℕ) (r:ℕ):blocks C J r=C*massFactor J r:=by
  induction r with
  | zero=>simp [blocks,massFactor]
  | succ r ih=>rw [blocks,ih,factor_succ,Nat.mul_assoc]

lemma root_boundary (f J:ℕ→ℕ) (h r:ℕ) (jp:∀j<r,0<J j):
    clock f J r (h*massFactor J r)=f h+h*extraDays J r:=by
  induction r with
  | zero=>simp [clock,massFactor,blocks,extraDays]
  | succ r ih=>
    have pos:0<2*J r:=by have:=jp r (by omega);omega
    rw [clock,factor_succ,←Nat.mul_assoc,boundary _ _ _ pos,edge,ih (fun j hj=>jp j (by omega)),extraDays,factor_succ]
    ring

lemma root_range (f J:ℕ→ℕ) (h r t:ℕ) (jp:∀j<r,0<J j)
    (lo:h*massFactor J r≤t) (hi:t<(h+1)*massFactor J r):
    clock f J r t≤f h+(h+1)*extraDays J r:=by
  induction r generalizing t with
  | zero=>
    simp only [massFactor,blocks,Nat.mul_one] at lo hi
    have t':t=h:=by omega
    simp [t',clock,extraDays]
  | succ r ih=>
    let K:=2*J r
    have kp:0<K:=by dsimp [K];have:=jp r (by omega);omega
    have lo':(h*massFactor J r)*K≤t:=by simpa only [factor_succ,Nat.mul_assoc,K] using lo
    have hi':t<((h+1)*massFactor J r)*K:=by simpa only [factor_succ,Nat.mul_assoc,K] using hi
    have prev:=ih (t/K) (fun j hj=>jp j (by omega)) ((Nat.le_div_iff_mul_le kp).mpr lo') ((Nat.div_lt_iff_lt_mul kp).mpr hi')
    change clock f J r (t/K)+t≤_
    rw [extraDays,Nat.mul_add,←Nat.add_assoc]
    exact Nat.add_le_add prev hi.le

lemma factor_pos {J:ℕ→ℕ} (r:ℕ) (jp:∀j<r,0<J j):0<massFactor J r:=by
  induction r with
  | zero=>exact Nat.zero_lt_one
  | succ r ih=>rw [factor_succ];exact Nat.mul_pos (ih (fun j hj=>jp j (by omega))) (by have:=jp r (by omega);omega)

lemma root_date {f J:ℕ→ℕ} {C h t:ℕ} (inc:StrictMono f) (hc:h<C)
    (start:f h≤t) (stop:t<f (h+1)) (r:ℕ) (jp:∀j<r,0<J j):
    inherited C f J t r=t+(h+1)*extraDays J r:=by
  induction r with
  | zero=>simp [inherited,extraDays]
  | succ r ih=>
    let M:=massFactor J r
    let g:=clock f J r
    let C':=blocks C J r
    let s:=inherited C f J t r
    have prev:∀j<r,0<J j:=fun j hj=>jp j (by omega)
    have sp:s=t+(h+1)*extraDays J r:=ih prev
    have mp:0<M:=factor_pos r prev
    have hm:h*M+M=(h+1)*M:=by ring
    let v:=(h+1)*M-1
    have v0:h*M≤v:=by dsimp [v];omega
    have v1:v<(h+1)*M:=by dsimp [v];omega
    have vs:v+1=(h+1)*M:=by omega
    have left:g v≤s:=by
      have a:=root_range f J h r v prev v0 v1
      change g v≤f h+(h+1)*extraDays J r at a
      omega
    have right:s<g (v+1):=by rw [vs];change s<clock f J r ((h+1)*massFactor J r);rw [root_boundary f J _ _ prev];omega
    have O:StrictMono g:=ordered inc J r
    have cp:(h+1)*M≤C':=by rw [show C'=C*M from blocks_eq ..];exact Nat.mul_le_mul_right M hc
    have early:g 0≤s:=(O.monotone (Nat.zero_le v)).trans left
    have live:s<g C':=right.trans_le (O.monotone (by omega))
    obtain ⟨_,sl,sr⟩:=group early live
    let b:=oldBlock g C' s
    change g b≤s at sl
    change s<g (b+1) at sr
    have eq:b=v:=by
      apply le_antisymm
      · by_contra! opp
        have a:=O.monotone (show v+1≤b by omega)
        omega
      · by_contra! opp
        have a:=O.monotone (show b+1≤v by omega)
        omega
    change stamp g C' (2*J r) s=_
    rw [stamp,ite_eq_right (by omega)]
    change s+(b+1)*(2*J r)=_
    rw [eq,vs,sp,extraDays,factor_succ]
    dsimp only [M];ring

end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock
def rootStart (f:ℕ→ℕ) (d h:ℕ):=f h+h*d
def rootStop (f:ℕ→ℕ) (d h:ℕ):=f h+(h+1)*d

lemma root_increasing {f:ℕ→ℕ} (M:StrictMono f) (d:ℕ):StrictMono (rootStart f d):=by
  intro h j hj
  exact Nat.add_lt_add_of_lt_of_le (M hj) (Nat.mul_le_mul_right d hj.le)

lemma root_division {C r t:ℕ} {f J:ℕ→ℕ} (M:StrictMono f) (jp:∀j<r,0<J j)
    (live:t<clock f J r (blocks C J r)):
    (∃s<f C,inherited C f J s r=t) ∨
    (∃h<C,rootStart f (extraDays J r) h≤t ∧ t<rootStop f (extraDays J r) h):=by
  let d:=extraDays J r
  have stop:clock f J r (blocks C J r)=rootStart f d C:=by rw [blocks_eq,root_boundary f J C r jp];rfl
  by_cases early:t<f 0
  · exact Or.inl ⟨t,early.trans_le (M.monotone (Nat.zero_le _)),before early _⟩
  have lo:rootStart f d 0≤t:=by simpa [rootStart] using Nat.le_of_not_gt early
  have hi:t<rootStart f d C:=by rwa [←stop]
  obtain ⟨hc,le,lt⟩:=group lo hi
  let h:=oldBlock (rootStart f d) C t
  change h<C at hc
  change rootStart f d h≤t at le
  change t<rootStart f d (h+1) at lt
  by_cases inserted:t<rootStop f d h
  · exact Or.inr ⟨h,hc,le,inserted⟩
  let s:=t-(h+1)*d
  have span:f h+(h+1)*d≤t:=Nat.le_of_not_gt inserted
  have eq:s+(h+1)*d=t:=Nat.sub_add_cancel (by omega)
  have a:f h≤s:=by omega
  have b:s<f (h+1):=by change t<f (h+1)+(h+1)*d at lt;omega
  exact Or.inl ⟨s,b.trans_le (M.monotone hc),(root_date M hc a b r jp).trans eq⟩

lemma root_disjoint {C r h s:ℕ} {f J:ℕ→ℕ} (M:StrictMono f) (jp:∀j<r,0<J j)
    (sc:s<f C):
    ¬ (rootStart f (extraDays J r) h≤ inherited C f J s r ∧ inherited C f J s r<rootStop f (extraDays J r) h):=by
  let d:=extraDays J r
  intro ⟨lo,hi⟩
  by_cases early:s<f 0
  · rw [before early] at lo
    change f h+h*d≤s at lo
    have:=M.monotone (Nat.zero_le h);omega
  obtain ⟨jc,left,right⟩:=group (Nat.le_of_not_gt early) sc
  let j:=oldBlock f C s
  have eq:=root_date M jc left right r jp
  change inherited C f J s r=s+(j+1)*d at eq
  rw [eq] at lo hi
  change f j≤s at left
  change s<f (j+1) at right
  by_cases jh:j<h
  · have before':s+(j+1)*d<rootStart f d (j+1):=Nat.add_lt_add_right right _
    exact (before'.trans_le ((root_increasing M d).monotone jh)).not_ge lo
  · have fj:=M.monotone (Nat.le_of_not_gt jh)
    have dj:=Nat.mul_le_mul_right d (Nat.succ_le_succ (Nat.le_of_not_gt jh))
    change s+(j+1)*d<f h+(h+1)*d at hi
    exact (Nat.add_le_add (fj.trans left) dj).not_gt hi

end LongTails.Proofs.SeparableLogisticPairExtension.Tower

namespace LongTails.Proofs.SeparableLogisticPairExtension.Tower
open StackClock SeparableLogisticNestedPair
noncomputable section
variable {n C:ℕ} {f J:ℕ→ℕ} {D:ℕ→Schedule} {w:ℕ→Fin n→ℝ} {bits:ℕ→Fin n→Option Bool}

lemma native_action {r s:ℕ} (M:StrictMono f) (fp:0<f 0) (len:∀j<r,(D j).length=J j)
    (jp:∀j<r,0<J j) (sc:s<f C) (i:Fin n):
    weights C f J D w r (inherited C f J s r) (index i r)=w s i ∧
      tags C f J bits r (inherited C f J s r) (index i r)=bits s i:=by
  induction r with
  | zero=>exact ⟨rfl,rfl⟩
  | succ r ih=>
    let W:=weights C f J D w r
    let B:=tags C f J bits r
    let t:=inherited C f J s r
    let u:=index i r
    have live':=live sc r (fun j hj=>jp j (by omega))
    have pos:0<clock f J r 0:=by rw [origin];exact fp
    have a:=Nine.stamped_actions (ordered M J r) (blocks C J r) (D r) W B live' pos
    obtain ⟨w',b'⟩:=ih (fun j hj=>len j (by omega)) (fun j hj=>jp j (by omega))
    have eq:=len r (by omega)
    rw [eq] at a
    exact ⟨(congrFun a.1 u.succ.succ).trans w',(congrFun a.2 u.succ.succ).trans b'⟩

lemma inserted_action {r t:ℕ} (M:StrictMono f) (fp:0<f 0) (len:∀j<r,(D j).length=J j)
    (jp:∀j<r,0<J j) (tc:t<clock f J r (blocks C J r))
    (unused:∀s<f C,inherited C f J s r≠t) (i:Fin n):
    weights C f J D w r t (index i r)=0 ∧ tags C f J bits r t (index i r)=some false:=by
  induction r generalizing t with
  | zero=>exact (unused t tc rfl).elim
  | succ r ih=>
    let G:=clock f J r
    let K:=blocks C J r
    let W:=weights C f J D w r
    let B:=tags C f J bits r
    let u:=index i r
    have eq:=len r (by omega)
    have pos:0<G 0:=by rw [show G 0=f 0 from origin ..];exact fp
    have p:=jp r (by omega)
    change t<StackClock.next G (2*J r) (K*(2*J r)) at tc
    rw [boundary _ _ _ (by omega),←eq] at tc
    rcases Nine.clock_split (ordered M J r) K (D r).length tc with ⟨s,sc,time⟩|⟨h,hc,j,jc,b,time⟩
    · have ex(v:ℕ)(vc:v<f C):inherited C f J v r≠s:=by
        intro same
        apply unused v vc
        rw [inherited,same,←eq];exact time.symm
      have w':=ih (fun j hj=>len j (by omega)) (fun j hj=>jp j (by omega)) sc ex
      have a:=Nine.stamped_actions (ordered M J r) K (D r) W B sc pos
      rw [time]
      change extended G K (D r) W _ u.succ.succ=0 ∧ Nine.tag G K (J r) B _ u.succ.succ=_
      rw [←eq,a.1,a.2]
      exact w'
    · have a:=Nine.proper_actions (ordered M J r) K (D r) W B hc jc b
      rw [time]
      change extended G K (D r) W _ u.succ.succ=0 ∧ Nine.tag G K (J r) B _ u.succ.succ=_
      rw [←eq,a.1,a.2]
      cases b <;> exact ⟨rfl,rfl⟩
end
end LongTails.Proofs.SeparableLogisticPairExtension.Tower
