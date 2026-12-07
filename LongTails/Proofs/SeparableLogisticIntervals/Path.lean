import LongTails.Proofs.SeparableLogisticIntervals.Calendar
import LongTails.Proofs.SeparableLogisticIntervals.Counting
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace Classical
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section
namespace Run
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
variable (R:Run E I)

def counting : DateCount where
  n:=Fintype.card I
  T:=R.T
  m:=R.m
  C:=5/R.g^2
  dates:=R.dates
  total:=total R.x R.B
  price:=R.price
  rank:=fun A=>(R.rows A).card
  mp:=R.mp
  mono:=total_mono R.x R.B
  nonneg:=fun t=>Finset.sum_nonneg fun i _=>coeff_nonneg R.x R.B t i
  member:=fun h=>(R.member h).1.le
  live:=R.dose_min
  price_one:=R.price_one
  rankCap:=fun _=>Finset.card_le_univ _
  skip:=R.skip
  trace:=by
    intro a k t ht _ early fa decay
    have time: t≤R.T:=(R.member ht).1.le
    have h:=totalPrices R.x R.bp R.u R.un.le R.gp R.rad R.sep a k t (fun i ik=>(early i ik).le)
      (fun i ik=>(R.member (fa i ik)).2) (fun j jt=>R.heat j (jt.trans_le time))
      (fun i ik=>R.mp.trans_le (R.dose_min (early i ik) time)) decay
    apply (le_div_iff₀ (sq_pos_of_pos R.gp)).mpr
    rw [mul_comm]
    exact h

def anchor (t i:ℕ):ℕ:=start R.key R.dates t i

def word (t i:ℕ):Label:=(record R.key R.dates t i).getD ⟨0,0,0⟩

lemma done {t:ℕ}(ht:t∈R.dates):R.anchor t (Fintype.card I)=t:=by
  exact R.counting.done ht

lemma read {t:ℕ}(i:ℕ)(ne:R.anchor t i≠t):R.word t i=R.key (R.anchor t i) t:=by
  exact R.counting.read i ne

lemma blank {t:ℕ}(i:ℕ)(eq:R.anchor t i=t):R.word t i=⟨0,0,0⟩:=by
  exact R.counting.blank i eq

lemma nextSmall {t:ℕ}(ht:t∈R.dates)(i:ℕ)(active:R.anchor t i<t):
    32*((R.key (R.anchor t i) t).fee:ℝ)*R.dose (R.anchor t (i+1)) t≤R.dose (R.anchor t i) t:=by
  exact R.counting.nextSmall ht i active

lemma prices {t:ℕ}(ht:t∈R.dates){k:ℕ}(active:∀i<k,R.anchor t i<t):
    R.g^2*∑i∈Finset.range k,R.price (R.anchor t i) t≤5:=by
  have h:=R.counting.prices ht active
  rw [mul_comm]
  exact (le_div_iff₀ (sq_pos_of_pos R.gp)).mp h
end Run
end
end LongTails.Proofs.SeparableLogisticIntervals
