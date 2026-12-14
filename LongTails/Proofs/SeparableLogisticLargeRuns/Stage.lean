import LongTails.Proofs.SeparableLogisticLargeRuns.Reset
import LongTails.Proofs.SeparableLogisticPairRuns.Crossing

namespace LongTails.Proofs.SeparableLogisticLargeRuns.Par

open Real Set SeparableLogisticPairRuns

variable {F : Par} {θ θ' : ℝ} {w w' : St}

variable (F) in
noncomputable def orb (t : ℕ) (θ : ℝ) : St := (F.next θ)^[t] ⟨0, 0, 0⟩

lemma orb_succ (t : ℕ) (θ : ℝ) : F.orb (t + 1) θ = F.next θ (F.orb t θ) :=
  Function.iterate_succ_apply' _ _ _

@[fun_prop]
lemma wt_cont : Continuous wt := by
  unfold wt
  exact continuous_const.div (continuous_const.add continuous_exp) fun x => by positivity

lemma orb_continuous (t : ℕ) : Continuous (fun θ => (F.orb t θ).v) ∧
    Continuous (fun θ => (F.orb t θ).Z) ∧ Continuous (fun θ => (F.orb t θ).h) := by
  induction t with
  | zero => exact ⟨continuous_const, continuous_const, continuous_const⟩
  | succ t ih =>
    obtain ⟨hv, hZ, hh⟩ := ih
    simp only [orb_succ, next, p, q, r, x, y, S]
    refine ⟨?_, ?_, ?_⟩ <;> fun_prop

variable (F) in
def tested (b : Bool) (w : St) : ℝ := if b then F.x w else w.v

lemma tested_continuous (b : Bool) (t : ℕ) : Continuous (fun θ => F.tested b (F.orb t θ)) := by
  obtain ⟨hv, hZ, _⟩ := F.orb_continuous t
  cases b
  · exact hv
  · simp only [tested, x, ↓reduceIte]; fun_prop

def Flip (F : Par) (a b : ℝ) : Prop := (F.On a ∧ F.Off b) ∨ (F.Off a ∧ F.On b)

structure Tight (δ θ θ' a a' : ℝ) (w w' : St) : Prop where
  Z : |w.Z - w'.Z| ≤ 2 * δ * |a - a'|
  h : |w.h - w'.h| ≤ |a - a'|
  θ : |θ - θ'| ≤ |a - a'|

structure Stage (F : Par) (t : ℕ) (b : Bool) (l r : ℝ) : Prop where
  sub : Icc l r ⊆ F.Range
  order : l ≤ r
  flip : Flip F (F.tested b (F.orb t l)) (F.tested b (F.orb t r))
  tight : ∀ θ ∈ Icc l r, ∀ θ' ∈ Icc l r, Tight F.δ θ θ' (F.tested b (F.orb t θ))
    (F.tested b (F.orb t θ')) (F.orb t θ) (F.orb t θ')
  past : ∀ θ ∈ Icc l r, ∀ i < t, F.Alive θ (F.orb i θ)

structure Cut (F : Par) (t : ℕ) (b : Bool) (α β l r : ℝ) : Prop where
  cross : Crossing (fun θ => wt (F.B * F.tested b (F.orb t θ))) l r α β
  small : ∀ θ ∈ Icc l r, |F.tested b (F.orb t θ)| ≤ F.δ / 10^5
  grow : ∀ θ ∈ Icc l r, ∀ θ' ∈ Icc l r,
    10^4 * |F.tested b (F.orb t θ) - F.tested b (F.orb t θ')| ≤
      |wt (F.B * F.tested b (F.orb t θ)) - wt (F.B * F.tested b (F.orb t θ'))|

lemma Stage.cut {t : ℕ} {b : Bool} {l r α β : ℝ} (A : Stage F t b l r)
    (h0 : F.δ / 100 ≤ α) (h : α ≤ β) (h1 : β ≤ 1 - F.δ / 100) :
    ∃ l' r', Icc l' r' ⊆ Icc l r ∧ Cut F t b α β l' r' := by
  have n := F.ν_δ
  have d := F.δ_pos
  have hi {a : ℝ} (k : F.On a) : β ≤ wt (F.B * a) := by
    linarith [(abs_le.mp (hot k)).1]
  have lo {a : ℝ} (k : F.Off a) : wt (F.B * a) ≤ α := by
    linarith [(abs_le.mp (cold k)).2]
  have c := F.tested_continuous b t
  obtain ⟨l', r', s, C⟩ := trim (α := α) (β := β) A.order
    (by fun_prop : Continuous (fun θ => wt (F.B * F.tested b (F.orb t θ)))).continuousOn h (by
      rcases A.flip with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inr ⟨hi x, lo y⟩
      · exact Or.inl ⟨lo x, hi y⟩)
  have win : ∀ θ ∈ Icc l' r', wt (F.B * F.tested b (F.orb t θ)) ∈
      Icc (F.δ / 100) (1 - F.δ / 100) := fun θ m =>
    ⟨h0.trans (C.inside θ m).1, (C.inside θ m).2.trans h1⟩
  exact ⟨l', r', s, C, fun θ m => tested_small (win θ m),
    fun θ m θ' m' => tested_spread (win θ m) (win θ' m')⟩

lemma Stage.close {t : ℕ} {b : Bool} {l r α β l' r' : ℝ} (A : Stage F t b l r)
    (s : Icc l' r' ⊆ Icc l r) (C : Cut F t b α β l' r') (m : θ ∈ Icc l' r') (m' : θ' ∈ Icc l' r') :
    let D := |wt (F.B * F.tested b (F.orb t θ)) - wt (F.B * F.tested b (F.orb t θ'))|
    Close (D / 10^3) θ θ' (F.orb t θ) (F.orb t θ') ∧
      |(F.orb t θ).Z - (F.orb t θ').Z| ≤ F.δ * (D / 10^3) ∧
      |(F.orb t θ).Z - (F.orb t θ').Z| ≤ F.δ^2 / 10^4 := by
  intro D
  have T := A.tight θ (s m) θ' (s m')
  have g := C.grow θ m θ' m'
  have d0 := F.δ_pos
  have d1 := F.δ_le
  norm_num at d1
  have small := abs_sub (F.tested b (F.orb t θ)) (F.tested b (F.orb t θ'))
  have s1 := C.small θ m
  have s2 := C.small θ' m'
  change 10^4 * _ ≤ D at g
  obtain ⟨a, ha⟩ : ∃ a, a = |F.tested b (F.orb t θ) - F.tested b (F.orb t θ')| := ⟨_, rfl⟩
  obtain ⟨TZ, Th, Tθ⟩ := T
  rw [← ha] at TZ Th Tθ g small
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have Z1 : |(F.orb t θ).Z - (F.orb t θ').Z| ≤ F.δ * (D / 10^3) := by
    refine TZ.trans ?_
    nlinarith
  have Z2 : |(F.orb t θ).Z - (F.orb t θ').Z| ≤ a := by nlinarith
  refine ⟨⟨?_, by linarith, by linarith, by linarith⟩, Z1, ?_⟩
  · cases b
    · change |F.tested false _ - F.tested false _| ≤ _
      rw [← ha]; linarith
    · have e : (1 - F.δ) * ((F.orb t θ).v - (F.orb t θ').v) =
          (2 - F.δ) * ((F.orb t θ).Z - (F.orb t θ').Z) -
          (F.tested true (F.orb t θ) - F.tested true (F.orb t θ')) := by
        simp only [tested, x, ↓reduceIte]; ring
      have e1 : |(2 - F.δ) * ((F.orb t θ).Z - (F.orb t θ').Z)| ≤ 2 * a := by
        rw [abs_mul, abs_of_pos (by linarith)]
        exact mul_le_mul (by linarith) Z2 (abs_nonneg _) (by norm_num)
      have e2 : (1 - F.δ) * |(F.orb t θ).v - (F.orb t θ').v| ≤ 3 * a := by
        rw [← abs_of_pos (by linarith : 0 < 1 - F.δ), ← abs_mul, e]
        exact (abs_sub _ _).trans (by rw [← ha]; linarith)
      have := abs_nonneg ((F.orb t θ).v - (F.orb t θ').v)
      nlinarith
  · refine TZ.trans ?_
    nlinarith

variable (F) in
noncomputable def ω (t : ℕ) (b : Bool) (θ : ℝ) : ℝ := wt (F.B * F.tested b (F.orb t θ))

lemma Stage.advance {t m : ℕ} {b b' : Bool} {l r α β l' r' : ℝ} (A : Stage F t b l r)
    (s : Icc l' r' ⊆ Icc l r) (C : Cut F t b α β l' r')
    (turn : (∀ θ ∈ Icc l' r', (F.ω t b θ = α → F.On (F.tested b' (F.orb (t + m) θ))) ∧
        (F.ω t b θ = β → F.Off (F.tested b' (F.orb (t + m) θ)))) ∨
      (∀ θ ∈ Icc l' r', (F.ω t b θ = α → F.Off (F.tested b' (F.orb (t + m) θ))) ∧
        (F.ω t b θ = β → F.On (F.tested b' (F.orb (t + m) θ)))))
    (est : ∀ θ ∈ Icc l' r', ∀ θ' ∈ Icc l' r',
      9/10 * |F.ω t b θ - F.ω t b θ'| ≤
        |F.tested b' (F.orb (t + m) θ) - F.tested b' (F.orb (t + m) θ')| ∧
      |(F.orb (t + m) θ).Z - (F.orb (t + m) θ').Z| ≤
        11/10 * F.δ * |F.ω t b θ - F.ω t b θ'| ∧
      |(F.orb (t + m) θ).h - (F.orb (t + m) θ').h| ≤ |F.ω t b θ - F.ω t b θ'| / 10)
    (live : ∀ θ ∈ Icc l' r', ∀ i < m, F.Alive θ (F.orb (t + i) θ)) :
    Stage F (t + m) b' l' r' := by
  have lm : l' ∈ Icc l' r' := ⟨le_rfl, C.cross.order⟩
  have rm : r' ∈ Icc l' r' := ⟨C.cross.order, le_rfl⟩
  refine ⟨s.trans A.sub, C.cross.order, ?_, fun θ p θ' p' => ?_, fun θ p i hi => ?_⟩
  · rcases C.cross.ends with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases turn with T | T
    · exact Or.inl ⟨(T _ lm).1 x, (T _ rm).2 y⟩
    · exact Or.inr ⟨(T _ lm).1 x, (T _ rm).2 y⟩
    · exact Or.inr ⟨(T _ lm).2 x, (T _ rm).1 y⟩
    · exact Or.inl ⟨(T _ lm).2 x, (T _ rm).1 y⟩
  · obtain ⟨e1, e2, e3⟩ := est θ p θ' p'
    have c := (A.close s C p p').1.θ
    change |θ - θ'| ≤ |F.ω t b θ - F.ω t b θ'| / 10^3 at c
    have d := F.δ_pos
    have D0 := abs_nonneg (F.ω t b θ - F.ω t b θ')
    refine ⟨e2.trans ?_, by linarith, by linarith⟩
    nlinarith
  · by_cases early : i < t
    · exact A.past θ (s p) i early
    · have := live θ p (i - t) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this

end LongTails.Proofs.SeparableLogisticLargeRuns.Par
