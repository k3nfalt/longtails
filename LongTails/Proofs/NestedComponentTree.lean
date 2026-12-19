import LongTails.Proofs.NestedComponentGeometry
import LongTails.Proofs.NestedComponentSearch

namespace LongTails.Proofs.NestedComponentTree

open scoped Topology
open NestedComponentGeometry NestedComponentSearch RelativeHessianOracle

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {n : ℕ}

noncomputable def answer (f : Fin n → E → ℝ) (q : Fin n × E) := jet (f q.1) q.2

noncomputable def lastRadius (B r : ℝ) (k : ℕ) := (shrink B)^[k] r

lemma radius_le {r B : ℝ} (hr : 0 < r) (hb : r ≤ B) (k : ℕ) :
    0 < lastRadius B r k ∧ lastRadius B r k ≤ r := by
  induction k with
  | zero => exact ⟨hr, le_rfl⟩
  | succ k ih =>
    have h := shrink_bounds ih.1 (ih.2.trans hb)
    rw [lastRadius, Function.iterate_succ_apply']
    exact ⟨h.1, (show shrink B (lastRadius B r k) ≤ lastRadius B r k by linarith [h.2, h.1]).trans ih.2⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma triangle (x y z : E) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma choices {t : ℝ} (ht : 0 < t) (c e : E) (he : ‖e‖ = 1) :
    ∃ z : Bool → E, (∀ b, ‖z b-c‖ = 8*t) ∧ ∀ x, ∃ b, 2*t < ‖x-z b‖ := by
  let a := (8*t) • e
  have ha : ‖a‖ = 8*t := by simp [a, norm_smul, he, abs_of_pos ht]
  refine ⟨fun b => if b then c+a else c-a, fun b => ?_, fun x => ?_⟩
  · cases b <;> simp [ha]
  · by_cases h : 2*t < ‖x-(c+a)‖
    · exact ⟨true, h⟩
    · refine ⟨false, ?_⟩
      change 2*t < ‖x-(c-a)‖
      have htri := triangle (c+a) x (c-a)
      rw [norm_sub_rev (c+a) x, show c+a-(c-a) = (2:ℝ) • a by module,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ha] at htri
      linarith

lemma tree {μ H : ℝ} (hm : 0 < μ) (hH : 0 < H) (e : E) (he : ‖e‖ = 1)
    (k : ℕ) {c : E} {r : ℝ} (hr : 0 < r) (hb : r ≤ scale n μ H)
    {f : Fin n → E → ℝ} (h : Ready μ H c r f) :
    ∃ (F : Word n k → Fin n → E → ℝ) (y : Word n k → E),
    (∀ w, Ready μ H (y w) (lastRadius (scale n μ H) r k) (F w)) ∧
    (∀ w, ‖y w-c‖ ≤ r) ∧
    (∀ w (q : Fin n × E), 2*r < ‖q.2-c‖ → answer (F w) q = answer f q) ∧
    Hidden n k (answer f) (fun w => answer (F w))
      (fun w x => ‖x-y w‖ ≤ lastRadius (scale n μ H) r k) := by
  induction k generalizing c r f with
  | zero =>
    refine ⟨fun _ => f, fun _ => c, fun _ => h, fun _ => by simpa using hr.le,
      fun _ _ _ => rfl, ?_⟩
    rw [Hidden]
    exact fun _ _ => rfl
  | succ k ih =>
    let B := scale n μ H
    let t := shrink B r
    have hd : 0 < t ∧ 32*t ≤ r := shrink_bounds hr hb
    have ht : t ≤ B := (show t ≤ r by linarith [hd.2, hd.1]).trans hb
    obtain ⟨z, hz, sep⟩ := choices hd.1 c e he
    let g := fun i b => moved f μ r c (z b) i
    have hnext (i b) : Ready μ H (z b) t (g i b) := move h hm hH hr hb i (hz b)
    choose F y hs hy ho hi using fun (i : Fin n) (b : Bool) => ih hd.1 ht (hnext i b)
    have heq : lastRadius (scale n μ H) r (k+1) = lastRadius B t k :=
      Function.iterate_succ_apply _ _ _
    rw [heq]
    refine ⟨fun w => F w.1 w.2.1 w.2.2, fun w => y w.1 w.2.1 w.2.2, ?_, ?_, ?_, ?_⟩
    · exact fun w => hs _ _ _
    · rintro ⟨i,b,w⟩
      exact (triangle (y i b w) (z b) c).trans (by linarith [hy i b w, hz b, hd.2, hd.1])
    · rintro ⟨i,b,w⟩ q hq
      have hx : 2*t < ‖q.2 - z b‖ := by
        linarith [triangle q.2 (z b) c, hz b, hd.2, hd.1]
      change answer (F i b w) q = answer f q
      rw [ho i b w q hx]
      have hl : g i b q.1 =ᶠ[𝓝 q.2] f q.1 := by
        filter_upwards [NestedComponentBump.outside hr c
          (if q.1 = i then ((n : ℝ)*(2*μ)) • (c-z b) else 0) hq] with x hx
        exact (congrArg (f q.1 x + ·) hx).trans (add_zero _)
      simp only [answer, jet, hl.eq_of_nhds, hl.gradient_eq, hl.gradient.fderiv_eq]
    · rw [Hidden]
      refine ⟨fun i b => answer (g i b), hi, fun q => ⟨q.1, fun i hij b => ?_⟩, ?_, ?_⟩
      · dsimp only [answer, g]
        rw [unchanged f μ r c _ (Ne.symm hij)]
      · intro q
        obtain ⟨b, hq⟩ := sep q.2
        exact ⟨b, fun i w => ho i b w q hq⟩
      · intro x
        obtain ⟨b, hx⟩ := sep x
        refine ⟨b, fun i w hw => ?_⟩
        change ‖x-y i b w‖ ≤ lastRadius B t k at hw
        linarith [triangle x (y i b w) (z b), hy i b w, (radius_le hd.1 ht k).2]

end LongTails.Proofs.NestedComponentTree
