import LongTails.Proofs.SeparableLogisticIsotonic.CalendarFour
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource
noncomputable section
open CalendarLeaf CalendarTrace LogisticRenewal.Thermal
open scoped RealInnerProductSpace

inductive PriceTree : ℕ → Type
  | atom (c:ℝ) : PriceTree 0
  | branch {d:ℕ} (left right:PriceTree d) : PriceTree (d+1)

namespace PriceTree

def sumWith (f:ℝ→ℝ) : {d:ℕ}→PriceTree d→ℝ
  | _,.atom c=>f c
  | _,.branch l r=>l.sumWith f+r.sumWith f

def lengthAt (V:ℝ) : {d:ℕ}→PriceTree d→ℕ
  | _,.atom c=>envelope V c
  | _,.branch l r=>l.lengthAt V*r.lengthAt V

def admissible (P:ℝ→Prop) : {d:ℕ}→PriceTree d→Prop
  | _,.atom c=>P c
  | _,.branch l r=>l.admissible P ∧ r.admissible P

structure Realization (V w K u:ℝ) where
  I : Type
  [ft:Fintype I]
  [di:DecidableEq I]
  E : Type
  [ng:NormedAddCommGroup E]
  [ip:InnerProductSpace ℝ E]
  [fd:FiniteDimensional ℝ E]
  trace : Trace I E
  valid : Shape trace V w K (1/2) u

attribute [local instance] Realization.ft Realization.di Realization.ng Realization.ip Realization.fd Piece.ng Piece.ip Piece.fd

lemma realize {V K R r:ℝ} {d:ℕ} (T:PriceTree d) (v1:1≤V) (k64:64≤K)
    (r1:1≤R) (rk:R≤K) (P:ℝ→Prop) (bill:ℝ→ℝ)
    (supply:∀c,P c→∃B:Piece V c K r,‖B.trace.axis‖^2≤bill c)
    (ok:T.admissible P) (steps:(d:ℝ)/R≤4/r):
    ∃B:Realization V (V^(2^d:ℕ)) (K^(10^d:ℕ)) (1-4/r+d/R),
      T.lengthAt V≤B.trace.length ∧ ‖B.trace.axis‖^2≤T.sumWith bill:=by
  induction T with
  | atom c=>
    obtain ⟨B,pay⟩:=supply c ok
    exact ⟨⟨_,_,B.trace,by simpa using B.valid⟩,B.len,pay⟩
  | @branch d L T left right=>
    have rp:=zero_lt_one.trans_le r1
    have next:(d:ℝ)/R≤(d+1:ℕ)/R:=div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ d) rp.le
    have room:=next.trans steps
    obtain ⟨A,al,ap⟩:=left ok.1 room
    obtain ⟨B,bl,bp⟩:=right ok.2 room
    have kp:K≤K^(10^d:ℕ):=by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1≤K by linarith only [k64]) (Nat.one_le_pow d 10 (by decide))
    have vp:V≤V^(2^d:ℕ):=by
      simpa only [pow_one] using pow_le_pow_right₀ v1 (Nat.one_le_pow d 2 (by decide))
    obtain ⟨D,h,len,price⟩:=pairExactRadius A.trace B.trace A.valid B.valid (k64.trans kp) r1 (rk.trans kp) v1 vp (by linarith only [room])
    rw [←pow_mul,←pow_mul,←pow_succ,←pow_succ] at h
    rw [show 1-4/r+d/R+1/R=1-4/r+(d+1:ℕ)/R by push_cast;ring] at h
    refine ⟨⟨_,_,D,h⟩,?_,?_⟩
    · change L.lengthAt V*T.lengthAt V≤D.length
      rw [len];exact Nat.mul_le_mul (al.trans (Nat.le_succ _)) bl
    · change ‖D.axis‖^2≤_
      rw [price];exact add_le_add ap bp

end PriceTree
end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource
