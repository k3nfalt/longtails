import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.BooleanAlgebra

namespace LongTails.Algorithms.BatchedOrderTournament

def victories {ι : Type*} [Fintype ι] (win : ι → ι → Bool) (i : ι) : Finset ι :=
  Finset.univ.filter fun j => win i j

noncomputable def winner {ι : Type*} [Fintype ι] [Nonempty ι] (win : ι → ι → Bool) : ι :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => (victories win i).card)
    Finset.univ_nonempty)

end LongTails.Algorithms.BatchedOrderTournament
