import LongTails.Setups.RandomizedGdSchedule
import LongTails.Proofs.Execution

import Mathlib.MeasureTheory.Integral.Prod
import LongTails.Proofs.SignedMix

open MeasureTheory OracleTemplate LongTails.Setups.RandomizedGdSchedule

noncomputable section

namespace LongTails.Proofs.SignedExecution

open SignedRelay SignedGate

def step (p : Problem) (s : State) : State :=
  ⟨s.h, s.k + 1, s.z - (s.h s.k / p.L) • (p.reply s.z).grad⟩

def gd (p : Problem) (h : Schedule) : ℕ → Space p.d
  | 0 => p.x0
  | k + 1 => gd p h k - (h k / p.L) • gradient p.f (gd p h k)

lemma point_step (p : Problem) (s : State) :
    p.point (step p s).z = p.point s.z - (s.h s.k / p.L) • gradient p.f (p.point s.z) := by
  ext i
  simp [step, Problem.point, Problem.reply, add_sub_assoc]

lemma invariant (p : Problem) (h : Schedule) (k : ℕ) :
    let s := (step p)^[k] ⟨h, 0, 0⟩
    s.h = h ∧ s.k = k ∧ p.point s.z = gd p h k := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    ext i
    simp [Problem.point, gd]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1, congrArg Nat.succ ih.2.1, ?_⟩
    rw [point_step, ih.1, ih.2.1, ih.2.2, gd]

theorem exact_iterate (p : Problem) (law : ProbabilityMeasure Schedule)
    (O : Oracle Displacement Reply 1)
    (ho : ∀ history z seed, O.answer history (0, z) seed = p.reply z)
    (n : ℕ) (h : Schedule) (ξ : (k : ℕ) → O.Seed k) :
    p.point (execute O (descent law) (fun _ => n) h ξ) = gd p h n := by
  have he : execute O (descent law) (fun _ => n) h ξ = ((step p)^[n] ⟨h, 0, 0⟩).z :=
    (execute_eq_of_answer_eq O p.reply ho (descent law) n h ξ).trans
      (execute_iterate p.reply (descent law) n h)
  exact (congrArg p.point he).trans (invariant p h n).2.2

def meets (q : Params) (p : Problem) (law : ProbabilityMeasure Schedule) (n : ℕ) : Prop :=
  Integrable (fun h => p.f (gd p h n) - p.f p.xstar) (law : Measure _) ∧
  (∫ h, p.f (gd p h n) - p.f p.xstar ∂(law : Measure _)) ≤
    q.ε * (p.L / 2) * ‖p.x0 - p.xstar‖ ^ 2

lemma ignore_seed {Ω : Type} [MeasurableSpace Ω] (μ : Measure Schedule) (ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : Schedule → ℝ) (c : ℝ) :
    (Integrable (fun z => f z.1) (μ.prod ν) ∧ (∫ z, f z.1 ∂μ.prod ν) ≤ c) ↔
      (Integrable f μ ∧ (∫ h, f h ∂μ) ≤ c) := by
  rw [Integrable.comp_fst_iff (show ν ≠ 0 from NeZero.ne _), integral_fun_fst]
  simp

lemma success_iff (q : Params) (p : Problem) (law : ProbabilityMeasure Schedule)
    (O : Oracle Displacement Reply 1)
    (ho : ∀ history z seed, O.answer history (0, z) seed = p.reply z)
    (b : Fin 1 → ℕ) :
    spec.successful q p
      (fun z : Schedule × ((k : ℕ) → O.Seed k) => execute O (descent law) b z.1 z.2)
      ⟨(law : Measure _).prod (O.law : Measure _), inferInstance⟩ ↔ meets q p law (b 0) := by
  have hb : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [hb]
  simp only [spec, Problem.gap, exact_iterate p law O ho, meets]
  exact ignore_seed law.toMeasure O.law.toMeasure (fun h => p.f (gd p h (b 0)) - p.f p.xstar) _

def canonical (p : Problem) : Oracle Displacement Reply 1 where
  answer _ query _ := p.reply query.2

theorem lower_iff (B : Params → Fin 1 → ℕ) :
    NonConvergence spec B ↔
    ∀ q : Params, 0 < q.ε → ∀ law : ProbabilityMeasure Schedule, ∀ n : ℕ, n < B q 0 →
      ∃ p : Problem, p.Valid ∧ ¬ meets q p law n := by
  constructor
  · intro H q hq law n hn
    obtain ⟨p, O, hp, fail⟩ := H q hq (descent law) ⟨law, rfl⟩ (fun _ => n)
      (fun i => by rw [Subsingleton.elim i 0]; exact hn)
    exact ⟨p, hp.1, fun h => fail ((success_iff q p law O hp.2 (fun _ => n)).mpr h)⟩
  · rintro H q hq A ⟨law, rfl⟩ b hb
    obtain ⟨p, hp, fail⟩ := H q hq law (b 0) (hb 0)
    exact ⟨p, canonical p, ⟨hp, fun _ _ _ => rfl⟩,
      fun h => fail ((success_iff q p law (canonical p) (fun _ _ _ => rfl) b).mp h)⟩

def steps (h : Schedule) (n : ℕ) := (List.range n).map h

lemma obstruction {v : List ℝ → ℝ} {a : ℝ} (hc : provides v a) (n : ℕ)
    (hv : ∀ l, l.length = n → 1 ≤ v l) :
    ∃ p : Problem, p.Valid ∧ p.L = 1 ∧ ‖p.x0 - p.xstar‖^2 ≤ a ∧
      ∀ h : Schedule, 1 ≤ p.f (gd p h n) - p.f p.xstar := by
  obtain ⟨E,i,j,k,f,g,x,hf,h0,hn,hb,hw⟩ := hc
  let d := Module.finrank ℝ E
  let e : E ≃ₗᵢ[ℝ] Space d := (stdOrthonormalBasis ℝ E).repr
  let F (z : Space d) := f (e.symm z)
  let G (z : Space d) := e (g (e.symm z))
  have hi : Lower.Cvx F G 1 := by
    constructor
    · intro u v
      have hh := hf.sub (e.symm u) (e.symm v)
      rw [← map_sub, ← e.inner_map_map, e.apply_symm_apply] at hh
      exact hh
    · intro u v
      unfold G
      rw [← map_sub, e.norm_map]
      simpa only [← map_sub, e.symm.norm_map] using hf.lip (e.symm u) (e.symm v)
  have hz : F 0 = 0 := by simp [F, h0]
  have hmin (z : Space d) : F 0 ≤ F z := hz.le.trans (hn _)
  obtain ⟨hs,hg⟩ := hi.smooth hmin
  let p : Problem := ⟨d,1,F,e x,0⟩
  have hp : p.Valid := by
    refine ⟨zero_lt_one,hs.convex,hs.diff,?_,fun z _ => hmin z⟩
    change ∀ y z, ‖gradient F y - gradient F z‖ ≤ 1 * ‖y-z‖
    rw [hg]
    exact hi.lip
  refine ⟨p,hp,rfl,?_,?_⟩
  · change ‖e x - 0‖^2 ≤ a
    rwa [sub_zero, e.norm_map]
  intro h
  have he (m : ℕ) : gd p h m = e (evalSteps g x (steps h m)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [gd, ih, show steps h (m+1) = steps h m ++ [h m] by simp [steps, List.range_succ],
        eval_append, evalSteps, evalSteps, map_sub, map_smul]
      change _ - (h m / (1:ℝ)) • gradient F _ = _
      rw [div_one, hg]
      simp only [G, LinearIsometryEquiv.symm_apply_apply]
  rw [he]
  change 1 ≤ F (e _) - F 0
  rw [hz, sub_zero]
  unfold F
  rw [e.symm_apply_apply]
  exact (hv _ (by simp [steps])).trans (hw _)

lemma failure {v : List ℝ → ℝ} {a : ℝ} (hc : provides v a) (n : ℕ)
    (hv : ∀ l, l.length = n → 1 ≤ v l) (q : Params) (hq : 0 < q.ε)
    (ha : q.ε * a < 2) (law : ProbabilityMeasure Schedule) :
    ∃ p : Problem, p.Valid ∧ ¬ meets q p law n := by
  obtain ⟨p,hp,hl,hr,he⟩ := obstruction hc n hv
  refine ⟨p,hp,?_⟩
  rintro ⟨hi,hu⟩
  have hh := integral_mono (integrable_const (1:ℝ)) hi he
  rw [integral_const, probReal_univ, one_smul] at hh
  rw [hl] at hu
  linarith [mul_le_mul_of_nonneg_left hr hq.le]

end LongTails.Proofs.SignedExecution
