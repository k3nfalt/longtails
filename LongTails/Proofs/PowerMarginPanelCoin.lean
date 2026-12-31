import LongTails.Proofs.PowerMarginPanelSensor
import LongTails.Proofs.PowerMarginPanelWithdraw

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

noncomputable def chance (R : S.Sensor) (x y : Point d) (z : Fin k → α) :=
  R.p (peak x (S.raw z)) (peak y (S.raw z))

lemma coin (R : S.Sensor) {y : Point d} {I J : Finset (Fin k)}
    (hx : S.Ready X x I) (hy : S.Ready X y J)
    (F : Bool → (Fin k → α) → ℝ) (hn : ∀ o z, F o z ≤ 0) (hf : ∀ o, Fund B X (F o)) :
    Fund B X (fun z =>
      (1+4*R.η)*mix (S.chance R x y z) (F true z) (F false z) - 8*S.δ^2 -
        mark S.δ I.card - mark S.δ J.card) := by
  obtain ⟨hi,a,u,hu,hd,ha⟩ := hx
  obtain ⟨hj,b,v,hv,he,hb⟩ := hy
  let p z := R.p (u z) (v z)
  have h (z z' : Fin k → α) (hz : ∀ j ∈ I ∪ J, z j = z' j) : p z = p z' := by
    unfold p
    rw [hd z z' (fun j h => hz j (mem_union_left _ h)),
      he z z' (fun j h => hz j (mem_union_right _ h))]
  have hall : Fund B X (fun z => mix (p z) (F true z) (F false z) - 8*S.δ^2 -
      mark S.δ I.card - mark S.δ J.card) := by
    by_cases hδ : S.δ ≤ 1/4
    · obtain ⟨ht,hl⟩ := S.union_bound hδ hi hj
      refine (Fund.test (I ∪ J) (p:=p) (R.range a b) S.hδ
        (fun z => R.vary _ _ _ _ (hu z) (hv z)) h ht (hf true) (hf false)).mono ?_
      intro z _
      linarith only [hl]
    have hem (A : Finset (Fin k)) (hm : mark S.δ A.card < 1) : A = ∅ := by
      by_contra hA
      have hc := card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hA)
      rw [mark,ite_eq_right hc,min_lt_iff] at hm
      have ht := hm.resolve_left (by norm_num)
      have hu' : (2:ℝ)^18 ≤ (2^18)^A.card := le_self_pow₀ (by norm_num) hc
      nlinarith [mul_le_mul_of_nonneg_left hu' (sq_nonneg S.δ)]
    rw [hem I hi,hem J hj,union_empty] at h
    let z₀ : Fin k → α := fun _ => Classical.arbitrary α
    have hr : p z₀ ∈ Set.Icc (0:ℝ) 1 := by
      obtain ⟨h₁,h₂⟩ := R.range (u z₀) (v z₀)
      unfold p
      constructor <;> linarith
    refine (Fund.random hr (hf true) (hf false)).mono ?_
    intro z _
    rw [h z z₀ (by simp)]
    linarith only [(mark_mem S.δ I.card).1,(mark_mem S.δ J.card).1,sq_nonneg S.δ]
  refine hall.mono ?_
  intro z hz
  have hh : |p z - S.chance R x y z| ≤ R.η := R.stable _ _ _ _ (ha z hz) (hb z hz)
  have hr : S.chance R x y z ∈ Set.Icc (1/4:ℝ) (3/4) := R.range _ _
  linarith only [perturb hr R.pos hh (hn true z) (hn false z)]

end Session

end LongTails.Proofs.PowerMarginPanel
