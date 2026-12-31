import LongTails.Proofs.PowerMarginPolicy

open MeasureTheory OracleTemplate Finset Real
open scoped unitInterval RealInnerProductSpace
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPolicy

open PowerMarginPrefix PowerMarginLink PowerMarginPayout PowerMarginExecution
  DuelingTestingExecution DuelingBinaryTesting

variable {d n : ℕ} {p : Params}

def Close (T U : Tree n d) (r : ℝ) :=
  (∀ i t, dist (T.ask i t).1.val (U.ask i t).1.val ≤ r ∧
    dist (T.ask i t).2.val (U.ask i t).2.val ≤ r) ∧
  ∀ t, dist (T.out t).val (U.out t).val ≤ r

lemma cover (d n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ S : Set (Tree n d), S.Finite ∧ ∀ T, ∃ U ∈ S, Close U T r := by
  classical
  obtain ⟨K,hK,hf,hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Point d) 1) hr
  have hh (x : Ball d) : ∃ y : K, dist y.val x.val ≤ r := by
    obtain ⟨y,hk,hy⟩ := Set.mem_iUnion₂.mp (hc x.property)
    exact ⟨⟨y,hk⟩,(dist_comm _ _).trans_le (Metric.mem_ball.mp hy).le⟩
  choose f ha using hh
  let toBall := fun z : K => (⟨z.val,hK z.property⟩ : Ball d)
  let snap (T : Tree n d) : Tree n d := {
    ask := fun i t => (toBall (f (T.ask i t).1),toBall (f (T.ask i t).2))
    online := fun i t u he => by dsimp only; rw [T.online i t u he]
    out := fun t => toBall (f (T.out t)) }
  refine ⟨Set.range snap,?_,fun T => ⟨snap T,⟨T,rfl⟩,fun i t => ⟨ha _,ha _⟩,fun t => ha _⟩⟩
  let : Fintype K := hf.fintype
  let code (T : Tree n d) :=
    ((fun i t => (f (T.ask i t).1,f (T.ask i t).2)), fun t => f (T.out t))
  have he : ∀ x y, code x = code y → snap x = snap y := by
    intro x y he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    have hq : (snap x).ask = (snap y).ask := by
      funext i t
      exact congrArg (Prod.map toBall toBall) (congrFun (congrFun ha i) t)
    have ho : (snap x).out = (snap y).out :=
      funext fun t => congrArg toBall (congrFun hb t)
    exact (by generalize snap x = u at *; generalize snap y = v at *
              cases u; cases v; congr)
  let z : Ball d := ⟨0,by simp [Ball]⟩
  let : Nonempty (Tree n d) := ⟨⟨fun _ _ => (z,z),fun _ _ _ _ => rfl,fun _ => z⟩⟩
  choose! inv hi using show ∀ z ∈ Set.range code, ∃ x, code x = z from fun _ h => h
  exact (Set.finite_range (snap ∘ inv)).subset (by
    rintro _ ⟨x,rfl⟩
    exact ⟨code x,he _ x (hi _ (Set.mem_range_self _))⟩)

lemma tolerance (hp : parameterRange p) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧
      2*(p.κ*(2*(p.G:ℝ)*r)^min p.β 1)*n*p.ρ + p.G*r ≤ p.ε := by
  have h := hp.2.1.1
  let f (r : ℝ) := 2*(p.κ*(2*(p.G:ℝ)*r)^min p.β 1)*n*p.ρ + p.G*r
  have hf : Continuous f := by unfold f; fun_prop (disch := positivity)
  have he : f 0 < p.ε := by simp [f,Real.zero_rpow (show min p.β 1 ≠ 0 by positivity),
    hp.2.2.2.2.2.2]
  obtain ⟨r,hr,hh⟩ := (Metric.continuousAt_iff.mp (hf.continuousAt (x:=0))) _
    (sub_pos.mpr he)
  have ht := hh (x:=r/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  rw [Real.dist_eq] at ht
  exact ⟨r/2,by positivity,show f (r/2) ≤ p.ε by linarith [(abs_lt.mp ht).2]⟩

end LongTails.Proofs.PowerMarginPolicy
