import LongTails.Algorithms.SeparableLogisticPrecisionRates

namespace LogisticRenewal.Isotonic
def contact (x : ℝ) := 1-(x-1)^2
end LogisticRenewal.Isotonic

namespace LongTails.Theorems.SeparableLogisticContact
open LogisticRenewal.Isotonic
def admissible (A c : ℝ) (T : ℕ) : Prop :=
  ∃a : ℕ→ℝ, (∀i<T,1≤a i ∧ a i≤A) ∧
    ∀l≤T,∀v : ℕ→ℝ,(∀i,0<v i) → Monotone v →
    ∑i∈Finset.range l,contact (a i*v i) ≤ c

end LongTails.Theorems.SeparableLogisticContact

namespace LogisticRenewal.Thermal
export LongTails.Theorems.SeparableLogisticContact (admissible)

noncomputable def envelope (A c : ℝ) : ℕ := by
  classical
  exact (Finset.range (⌊A*c⌋₊+1)).sup (fun k=>if admissible A c k then k else 0)

end LogisticRenewal.Thermal

namespace LongTails.Algorithms.SeparableLogisticContactStep

open LongTails.Setups.SeparableLogisticLossGD LogisticRenewal.Thermal
open scoped Classical

noncomputable def cutoff (n C ε:ℝ) : ℕ := by
  classical
  let K:=⌈C/(n*ε)⌉₊
  let s:=fun k:ℕ=>(2:ℝ)^k*n
  exact (Finset.range (K+1)).inf' ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    (fun k=>if C≤s k*ε*(envelope (131072*s k) C:ℝ) then k else K)

noncomputable def scale (n C ε:ℝ) := (2:ℝ)^(cutoff n C ε)*n

noncomputable def choice (n C ε:ℝ) := max n (scale n C ε/2)

def band (z C ε:ℝ) := 10000000000≤z ∧ 2147483648*z≤C ∧ C≤2*z^4 ∧
  5*z≤2*(-Real.log ε) ∧ 2*(-Real.log ε)≤7*z

noncomputable def count (p:Params) : ℕ :=
  let C:=(p.R/p.γ)^2
  ⌈137438953472*C/(scale p.n C p.ε*p.ε)⌉₊

def useContact (p:Params) : Prop :=
  band (Real.log (p.n:ℝ)) ((p.R/p.γ)^2) p.ε ∧
    count p<min (SeparableLogisticUniformRates.horizon p) (SeparableLogisticPrecisionRates.target p)

noncomputable def rate (p:Params) : ℝ :=
  if useContact p then choice p.n ((p.R/p.γ)^2) p.ε/p.R^2 else SeparableLogisticPrecisionRates.rate p

noncomputable def algorithm (p:Params) := gd p (rate p)

end LongTails.Algorithms.SeparableLogisticContactStep
