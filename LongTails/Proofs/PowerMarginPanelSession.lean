import LongTails.Proofs.PowerMarginPanelAllowed
import LongTails.Proofs.PowerMarginPanelLimit
import LongTails.Proofs.PowerMarginPanelAllot
import LongTails.Proofs.PowerMarginPanelPrecision

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

structure Session (k d : ℕ) (α : Type) where
  L : ℝ
  w : Width
  σ : ℝ
  s : ℝ
  δ : ℝ
  A : Grid k d
  B : Grid k d
  row : Fin k → α → Point d
  hL : 2^10 ≤ L
  hσ : 0 < σ
  hs : σ ≤ s
  hδ : 0 ≤ δ
  hq : w.q ≤ σ*L^2*w.τ
  hu : ∀ G : Fin k → α, w.τ*‖(WithLp.toLp 2 (fun i => row i (G i)) : Grid k d)‖ ≤ w.u
  ht : 32 ≤ w.τ*exp (8*L)
  bound : ∀ G : Fin k → α,
    ‖(WithLp.toLp 2 (fun i => row i (G i)) : Grid k d)‖ + 4*w.u + 14*(s*L^2) ≤ exp (2*L)

namespace Session

variable {α : Type} (S : Session k d α) (z : Fin k → α)

noncomputable def raw : Grid k d := WithLp.toLp 2 (fun i => S.row i (z i))

@[simp] lemma raw_row (i : Fin k) : S.raw z i = S.row i (z i) := rfl

lemma Lpos : 0 < S.L := by linarith [S.hL]

lemma spos : 0 < S.s := S.hσ.trans_le S.hs

lemma upos : 0 < S.w.u := by linarith [S.w.slack,S.w.pos]

lemma limited : ‖S.raw z‖ ≤ exp (2*S.L) := by
  have h : ‖S.raw z‖ + 4*S.w.u + 14*(S.s*S.L^2) ≤ exp (2*S.L) := S.bound z
  linarith [S.upos,mul_nonneg S.spos.le (sq_nonneg S.L)]

noncomputable def wallet : Wallet k d where
  D := S.w.decoder (S.s*S.L^2) 5 S.L k d
  L := S.L
  hL := S.hL
  α := 28*(S.s*S.L^2)
  r := 14*(S.σ*S.L^2)
  δ := S.δ
  B := S.B

noncomputable def aux (C : Grid k d) (a : ℝ) := a⁻¹ • (S.raw z - C)

noncomputable def cost (P : Memory k d) (xs : List (Point d)) :=
  S.wallet.balance (S.raw z) (S.aux z S.A S.σ) (S.aux z S.B S.s) P xs

lemma cost_pos (P : Memory k d) (xs : List (Point d)) : 0 ≤ S.cost z P xs :=
  Wallet.pos _ _ _ _ _ _

def knows (X : Set (Fin k → α)) (P : Memory k d) (m : ℕ) :=
  ∀ a ∈ X, ∀ b ∈ X, precision P (S.raw a) (S.raw b) (m*exp (-10*S.L))

lemma knows_mono {X Y : Set (Fin k → α)} {P : Memory k d} {m : ℕ} (h : S.knows X P m)
    (hy : Y ⊆ X) : S.knows Y P m :=
  fun a ha b hb => h a (hy ha) b (hy hb)

lemma knows_empty : S.knows Set.univ ⊥ 0 := by
  intro a _ b _ i y hy
  have he : y = 0 := (Submodule.mem_bot ℝ).mp hy
  simp [he]

end Session

end LongTails.Proofs.PowerMarginPanel
