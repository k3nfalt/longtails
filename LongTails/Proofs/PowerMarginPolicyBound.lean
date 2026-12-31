import LongTails.Proofs.PowerMarginCompare

open MeasureTheory OracleTemplate Finset Real
open scoped unitInterval RealInnerProductSpace
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPolicy

open PowerMarginPrefix PowerMarginLink PowerMarginPayout PowerMarginExecution
  DuelingTestingExecution DuelingBinaryTesting

variable {d n : ℕ} {p : Params}

def Hard (p : Params) (hψ : Transfer p (power p)) (n : ℕ) :=
  ∀ (α : Type) [Fintype α] (T : α → Tree n p.d) (w : α → ℝ),
    (∀ j, 0 ≤ w j) → ∑ j, w j = 1 →
    ∃ f : Point p.d → ℝ, ConvexOn ℝ (Ball p.d) f ∧ LipschitzOnWith p.G f (Ball p.d) ∧
      Span p f ∧ ∀ u : Ball p.d, IsMinOn f (Ball p.d) u.val →
        2*p.ε < ∑ j, w j*gain (T j) (chance hψ f) (loss f u)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma Hard.fail (hp : parameterRange p) (hψ : Transfer p (power p)) (hh : Hard p hψ n)
    (A : Proc p.d) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => n) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  classical
  obtain ⟨r,hr,hε⟩ := tolerance hp n
  obtain ⟨S,hf,hS⟩ := cover p.d n hr
  let : Fintype S := hf.fintype
  choose snap hs he using hS
  let y (s : A.Seed) := (⟨snap (tree A n s),hs _⟩ : S)
  obtain ⟨w,hw,hw',h⟩ := mixture (A.law : Measure A.Seed) y
  obtain ⟨f,hc,hl,hf,hg⟩ := hh S Subtype.val w hw hw'
  refine ⟨f,oracle (chance hψ f),admissible hψ hc hl,?_⟩
  let P := (A.law : Measure A.Seed).prod (uniforms : Measure (ℕ → I))
  let out (s : A.Seed × (ℕ → I)) :=
    execute (oracle (chance hψ f)) A (fun _ => n) s.1 s.2
  rintro ⟨hm,u,hu,hi,hloss⟩
  let F := fun s => loss f u (out s)
  change Measurable out at hm
  change Integrable F P at hi
  change (∫ s, F s ∂P) ≤ p.ε at hloss
  have hm' : Measurable F := (hl.continuousOn.domRestrict.measurable.comp hm).sub_const _
  let v (j : S) := gain j.val (chance hψ f) (loss f u)
  have hb (s : A.Seed) : v (y s)-p.ε ≤ ∫ ξ, F (s,ξ) ∂(uniforms : Measure _) := by
    rw [show (∫ ξ, F (s,ξ) ∂(uniforms : Measure _)) =
      gain (tree A n s) (chance hψ f) (loss f u) from integral A _ _ (fun x => hf x u) s]
    exact sub_le_iff_le_add.mpr (compare hp hψ hl hf (he _) hε u)
  have ht := h _ hi.integral_prod_left hm'.stronglyMeasurable.integral_prod_right'.measurable
    (fun j => v j-p.ε) hb
  rw [← integral_prod _ hi] at ht
  simp only [mul_sub,sum_sub_distrib,←sum_mul,hw',one_mul] at ht
  exact (not_lt.mpr (by linarith only [ht,hloss] : ∑ j, w j*v j ≤ 2*p.ε)) (hg u hu)

end LongTails.Proofs.PowerMarginPolicy
