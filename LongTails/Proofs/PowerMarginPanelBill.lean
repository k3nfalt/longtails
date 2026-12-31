import LongTails.Proofs.PowerMarginPanelEndpoint

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

variable [NeZero k] [Fintype α] [Nonempty α] (S : Session k d α)
    {P : Memory k d} {x : Point d} {X : Set (Fin k → α)}
    {m : ℕ} {B : ℝ} {f : (Fin k → α) → ℝ}
    {g : Memory k d → (Fin k → α) → ℝ}

variable {ι : Type} [Fintype ι]

noncomputable def bill (P : Memory k d) (a : ι → ℝ) (xs : ι → List (Point d))
    (z : Fin k → α) := ∑ i, a i * S.cost z P (xs i)

omit [NeZero k] [Fintype α] [Nonempty α] in
lemma bill_pos {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (xs : ι → List (Point d)) (z : Fin k → α) :
    0 ≤ S.bill P a xs z :=
  sum_nonneg fun i _ => mul_nonneg (ha i) (S.cost_pos z P (xs i))

omit [NeZero k] [Fintype α] [Nonempty α] in
lemma bill_step (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ht : ∑ i, a i = 1)
    (xs : ι → List (Point d)) (z : Fin k → α)
    {F J : Finset (Fin k)} {e : Entry k d} (hf : F = S.failures P x z)
    (hp : e.P = store P x F) (he : e.fits S.L S.wallet.α x (S.raw z))
    (hj : (S.B,S.raw z) ∈ permit S.wallet.D (e.nextMem x) x J S.wallet.r) :
    let q := mark S.δ J.card
    let Q := e.nextMem x
    mix q (S.bill (store Q x J) a xs z + 36*S.L*J.card)
      (S.bill Q a xs z + q) + 38*S.L*(F.card+(e.J.card:ℝ)) ≤
      S.bill P a (fun i => x::xs i) z := by
  intro q Q
  let C := 38*S.L*(F.card+(e.J.card:ℝ))
  let D := 36*S.L*J.card
  have hh (i : ι) :
      q*(a i*S.cost z (store Q x J) (xs i)) + (1-q)*(a i*S.cost z Q (xs i)) +
        a i*(q*D+(1-q)*q+C) ≤ a i*S.cost z P (x::xs i) := by
    have hv : mix q (S.cost z (store Q x J) (xs i)+D) (S.cost z Q (xs i)+q) + C ≤
        S.cost z P (x::xs i) :=
      Wallet.allot (W:=S.wallet) (xs i) he hp.symm (S.fail_cost P x z hf) hj
    apply le_trans _ (mul_le_mul_of_nonneg_left hv (ha i))
    unfold mix
    exact le_of_eq (by ring)
  have hu := sum_le_sum (s:=univ) fun i _ => hh i
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,ht,one_mul,←mul_sum,←mul_sum] at hu
  unfold mix bill
  dsimp only [C,D] at hu
  linarith only [hu]

end Session

end LongTails.Proofs.PowerMarginPanel
