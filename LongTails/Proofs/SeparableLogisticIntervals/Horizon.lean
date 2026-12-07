import LongTails.Proofs.SeparableLogisticIntervals.Words
import LongTails.Proofs.SeparableLogisticIntervals.Packing
open scoped Classical
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section

namespace Run
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
variable (R:Run E I)

lemma decode {t:ℕ}(ht:t∈R.dates)(i:ℕ): record R.key R.dates t i=
    if (R.word t i).fee=0 then none else some (R.word t i):=by
  exact R.counting.decode ht i

lemma cost {t v:ℕ}(ht:t∈R.dates)(hv:v∈R.dates){n:ℕ}
    (sameGap:∀i<n,R.gap t i=R.gap v i)
    (sameFee:∀i<n,(R.word t i).fee=(R.word v i).fee)
    (sameSlot:∀i<n,(R.word t i).slot=(R.word v i).slot):
    ∀i<n,record R.key R.dates t i=record R.key R.dates v i:=R.counting.cost ht hv sameGap sameFee sameSlot

lemma horizon :
    let n:=Fintype.card I
    R.dates.card≤(n+R.K).choose n*(n+64*⌈10/R.g^2⌉₊).choose n:=by
  have h:=R.counting.horizon
  change R.dates.card≤(_+R.K).choose _*(_+64*⌈2*(5/R.g^2)⌉₊).choose _ at h
  rwa [show 2*(5/R.g^2)=10/R.g^2 by ring] at h
end Run
end
end LongTails.Proofs.SeparableLogisticIntervals
