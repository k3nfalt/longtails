import LongTails.Proofs.SeparableLogisticIntervals.Path
open LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace Classical
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section
namespace Run
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
variable (R:Run E I)

lemma fees {t:ℕ}(ht:t∈R.dates):
    ∑i∈Finset.range (Fintype.card I),(R.word t i).fee≤⌈10/R.g^2⌉₊:=by
  have h:=R.counting.fees ht
  change _≤⌈2*(5/R.g^2)⌉₊ at h
  rwa [show 2*(5/R.g^2)=10/R.g^2 by ring] at h

lemma slots {t:ℕ}(ht:t∈R.dates)(i:ℕ):(R.word t i).slot≤64*(R.word t i).fee:=by
  exact R.counting.slots ht i

lemma unprice {t:ℕ}(ht:t∈R.dates)(i:ℕ):recoverFee (R.word t i).slot=(R.word t i).fee:=by
  exact R.counting.unprice ht i

def K:ℕ:=level R.m (total R.x R.B R.T)

lemma levelAt {t:ℕ}(i:ℕ):(R.word t i).level=level R.m (R.dose (R.anchor t i) t):=by
  exact R.counting.levelAt i

lemma levels {t:ℕ}(ht:t∈R.dates):Antitone (fun i=>(R.word t i).level):=by
  exact R.counting.levels ht

lemma top {t:ℕ}(ht:t∈R.dates):(R.word t 0).level≤R.K:=by
  exact R.counting.top ht

def prior (t i:ℕ):ℕ:=R.counting.prior t i

def gap (t i:ℕ):ℕ:=R.prior t i-(R.word t i).level

lemma le_prior {t:ℕ}(ht:t∈R.dates)(i:ℕ):(R.word t i).level≤R.prior t i:=R.counting.le_prior ht i

lemma gaps {t:ℕ}(ht:t∈R.dates)(k:ℕ):
    (∑i∈Finset.range k,R.gap t i)+R.prior t k=R.K:=R.counting.gaps ht k
end Run
end
end LongTails.Proofs.SeparableLogisticIntervals
