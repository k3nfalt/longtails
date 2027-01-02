import LongTails.Proofs.AcceleratedMarkovRun
import LongTails.Proofs.AdviceBatch
import LongTails.Proofs.Execution

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

variable {q : Data}

lemma play_congr {G H : Tape q} (k j : ℕ)
    (he : ∀ i < k + j, ∀ r, G i r = H i r) : play G k j = play H k j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : avg G k j = avg H k j := by
      unfold avg
      congr 1
      exact Finset.sum_congr rfl fun r _ => he (k+j) (by omega) _
    simp only [play, ih (fun i hi => he i (by omega)), h]

abbrev History (q : Data) := List ((Fin 1 × Point q) × Reply q)

variable {Ω : Type} [MeasurableSpace Ω] (p : Params)
    (μ : MeasureTheory.ProbabilityMeasure Ω)
    (g : Point p.data → Ω → Point p.data) (z : ℕ → Ω)

def drive (s : State p.data × History p.data) : State p.data × History p.data :=
  let x := probe s.1.2.2 s.1.2.1
  let a := (delayedOracle p μ g).answer s.2 (0,x) (z s.2.length)
  (advance s.1 a, s.2 ++ [((0,x),a)])

def traj (t : ℕ) := (drive p μ g z)^[t] ((0,start,0),[])

def tape (t : ℕ) := (traj p μ g z t).1.2.2

def ask (t : ℕ) := probe (tape p μ g z t) (clock p t)

lemma traj_succ (t : ℕ) : traj p μ g z (t+1) = drive p μ g z (traj p μ g z t) :=
  Function.iterate_succ_apply' _ _ _

lemma traj_info (t : ℕ) :
    (traj p μ g z t).1.1 = t ∧
    (traj p μ g z t).1.2.1 = clock p t ∧
    (traj p μ g z t).2.length = t := by
  induction t with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    rw [traj_succ, clock_succ]
    simp only [drive, advance, delayedOracle, ih.1, ih.2.1, ih.2.2, List.length_append,
      List.length_cons, List.length_nil, zero_add]
    rw [ih.2.2]
    exact ⟨trivial, rfl, trivial⟩

lemma output_eq (T : ℕ) (s : (method p.data).Seed) :
    execute (delayedOracle p μ g) (method p.data) (fun _ => T) s z =
      report (tape p μ g z T) (clock p T) := by
  refine (execute_indexed (delayedOracle p μ g) (method p.data) T s z).trans ?_
  change report (tape p μ g z T) (traj p μ g z T).1.2.1 = _
  rw [(traj_info p μ g z T).2.1]

def points (t : ℕ) := (traj p μ g z t).2.map (fun entry => entry.1.2)

lemma points_succ (t : ℕ) :
    points p μ g z (t+1) = points p μ g z t ++ [ask p μ g z t] := by
  simp only [points, traj_succ, drive, List.map_append, List.map_cons, List.map_nil,
    ask, tape, (traj_info p μ g z t).2.1]

lemma points_index (t i : ℕ) (hi : i < t) (x : Point p.data) :
    (points p μ g z t).getD i x = ask p μ g z i := by
  induction t with
  | zero => omega
  | succ t ih =>
    have he : (points p μ g z t).length = t := by
      rw [points, List.length_map, (traj_info p μ g z t).2.2]
    rw [points_succ, List.getD_eq_getElem?_getD]
    by_cases h : i < t
    · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
      exact ih h
    · have h' : i = t := by omega
      subst i
      rw [List.getElem?_append_right (by omega), he, Nat.sub_self]
      rfl

lemma tape_step (t i r : ℕ) :
    tape p μ g z (t+1) i r =
      if usable p t ∧ stepNo (clock p t) = i ∧ (clock p t).r = r then
        g (ask p μ g z (t - (p.delay t).val)) (z t)
      else tape p μ g z t i r := by
  have he := points_index p μ g z (t+1) (t - (p.delay t).val) (by omega) (ask p μ g z t)
  rw [points_succ] at he
  simp only [tape, traj_succ, drive, advance, record, delayedOracle, (traj_info p μ g z t).1,
    (traj_info p μ g z t).2.1, (traj_info p μ g z t).2.2, usable, stepNo]
  simp only [points, ask, tape] at he
  rw [(traj_info p μ g z t).2.2, he]
  rfl

lemma tape_early {s t : ℕ} (h : s ≤ t) (i : ℕ) (hi : i < stepNo (clock p s)) (r : ℕ) :
    tape p μ g z t i r = tape p μ g z s i r := by
  induction t, h using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    rw [tape_step, ite_eq_right, ih]
    exact fun a => ((hi.trans_le (step_mono p h)).ne a.2.1.symm)

lemma recorded {t T : ℕ} (ht : t < T) (hu : usable p t) :
    let c := clock p t
    tape p μ g z T (stepNo c) c.r = g (probe (tape p μ g z T) c) (z t) := by
  dsimp only
  have frozen : tape p μ g z T (stepNo (clock p t)) (clock p t).r =
      g (ask p μ g z (t - (p.delay t).val)) (z t) := by
    induction T, ht using Nat.le_induction with
    | base => rw [tape_step, ite_eq_left ⟨hu, rfl, rfl⟩]
    | succ u h ih =>
      rw [tape_step, ite_eq_right, ih]
      intro a
      exact (used_before p h hu a.2.1.symm).ne a.2.2.symm
  rw [frozen]
  have hs := Nat.sub_le t (p.delay t).val
  have he := born_same p hs hu
  obtain ⟨_,hk,hj,_⟩ := unchanged p hs he
  unfold ask probe
  rw [hk, hj, play_congr _ _ (H := tape p μ g z T) (G := tape p μ g z (t - (p.delay t).val))]
  intro i hi r
  exact (tape_early p μ g z (hs.trans ht.le) i (he.symm ▸ hi) r).symm

section
open MeasureTheory StochasticGradient
open LongTails.Setups.StochasticSmoothAndConvex (IsStochasticGradient)

variable {p : Params}

omit [MeasurableSpace Ω] in
lemma play_run {G : Tape q} {g : Point q → Ω → Point q} {k : ℕ}
    (ξ : Fin k → Fin (size q k) → Ω)
    (he : ∀ i : Fin k, avg G k i =
      batch g (size q k) (Gradient.acceleratedQuery (i.val, play G k i)) (ξ i)) :
    play G k k = acceleratedRun (batch g (size q k)) (2*q.L) k 0 q.x0 q.x0 ξ := by
  suffices hh : ∀ n j : ℕ, j+n=k →
      ∀ η : Fin n → Fin (size q k) → Ω,
      (∀ a : Fin n, ∀ b : Fin k, b.val = j + a.val → η a = ξ b) →
      play G k k = acceleratedRun (batch g (size q k)) (2*q.L) n j
        (play G k j).1 (play G k j).2 η by
    exact hh k 0 (Nat.zero_add _) ξ (fun a b e => congrArg ξ (Fin.ext (by omega)))
  intro n
  induction n with
  | zero =>
    intro j h η _
    simp only [Nat.add_zero] at h
    subst j
    rfl
  | succ n ih =>
    intro j h η hη
    have hj : j < k := by omega
    have hg : avg G k j = batch g (size q k) (Gradient.acceleratedQuery (j, play G k j))
        (η 0) := by
      rw [hη 0 ⟨j,hj⟩ (by simp)]
      exact he ⟨j,hj⟩
    have hh := ih (j+1) (by omega) (fun i => η i.succ)
      (fun a b e => hη a.succ b (by simp only [Fin.val_succ]; omega))
    simp only [play, hg] at hh
    exact hh

lemma playback (μ : ProbabilityMeasure Ω) (g : Point p.data → Ω → Point p.data)
    (T k : ℕ) (hk : k = (clock p T).k / 2) (hb : ¬ (clock p T).k ≤ 6) :
    ∃ ix : Fin k × Fin (size p.data k) → ℕ, Function.Injective ix ∧
      ∀ z : ℕ → Ω, ∀ s : (method p.data).Seed,
      execute (delayedOracle p μ g) (method p.data) (fun _ => T) s z =
        (acceleratedRun (batch g (size p.data k)) (2*p.data.L) k 0 p.data.x0
          p.data.x0 (fun i r => z (ix (i,r)))).1 := by
  have hc : Controls p T k k := hk.symm ▸ (controls p T).1
  have hi (a : Fin k × Fin (size p.data k)) := hc a.1 a.1.isLt a.2 a.2.isLt
  choose ix H using hi
  refine ⟨ix, ?_, ?_⟩
  · intro a b e
    have ha := H a
    rw [e] at ha
    exact Prod.ext (Fin.ext (ha.2.2.2.1.symm.trans (H b).2.2.2.1))
      (Fin.ext (ha.2.2.2.2.symm.trans (H b).2.2.2.2))
  intro z s
  refine (output_eq p μ g z T s).trans ?_
  rw [report, ite_eq_right hb, ← hk]
  apply congrArg Prod.fst
  refine play_run _ ?_
  intro i
  unfold avg batch
  rw [one_div]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨ht,hu,hk',hj,hr⟩ := H (i,r)
  have he := recorded p μ g z ht hu
  simp only [stepNo, probe, hk', hj, hr] at he
  exact he

lemma epoch_risk (p : Params) (T : ℕ) {μ : ProbabilityMeasure Ω}
    {f : Point p.data → ℝ} {g : Point p.data → Ω → Point p.data}
    (hg : IsStochasticGradient _ _ (μ : Measure Ω) f g p.data.σ)
    (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hl : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.data.L * ‖x - y‖)
    (hL : 0 < p.data.L) {u : Point p.data} (hm : IsMinOn f Set.univ u)
    (hr : ‖p.data.x0 - u‖ ≤ p.data.R) (hR : 0 < p.data.R)
    (k : ℕ) (he : k = (clock p T).k / 2) (hk : 0 < k) (hb : ¬ (clock p T).k ≤ 6) :
    let A := method p.data
    let O := delayedOracle p μ g
    riskAtMost f (fun w : A.Seed × ((i : ℕ) → O.Seed i) =>
      execute O A (fun _ => T) w.1 w.2)
      ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩
      (5 * p.data.L * p.data.R ^ 2 / (k : ℝ) ^ 2) := by
  obtain ⟨ix, hinj, hrun⟩ := playback (p := p) μ g T k he hb
  let n := size p.data k
  let P := Measure.infinitePi fun _ : ℕ => (μ : Measure Ω)
  let Y := Fin k → Fin n → Ω
  let m := Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin n => (μ : Measure Ω)
  let out : Y → Point p.data := fun w =>
    (acceleratedRun (batch g n) (2*p.data.L) k 0 p.data.x0 p.data.x0 w).1
  let select := fun w : Unit × (ℕ → Ω) => fun i r => w.2 (ix (i,r))
  have hs : MeasurePreserving select ((Measure.dirac ()).prod P) m :=
    (block_law (μ : Measure Ω) ix hinj).comp
      (measurePreserving_snd (μ := Measure.dirac ()) (ν := P))
  have hout : Measurable out := by
    have hb := batch_valid hg n (size_pos p.data k)
    exact ((measurable_acceleratedRun hb.measurable (2*p.data.L) k 0).comp
      (measurable_const.prodMk measurable_id :
        Measurable (fun w : Y => ((p.data.x0, p.data.x0), w)))).fst
  let X := fun w : Unit × (ℕ → Ω) =>
    execute (delayedOracle p μ g) (method p.data) (fun _ => T) w.1 w.2
  change Measurable X ∧ ∃ xstar, IsMinOn f Set.univ xstar ∧
    Integrable (fun w => f (X w) - f xstar) ((Measure.dirac ()).prod P) ∧
    (∫ w, f (X w) - f xstar ∂(Measure.dirac ()).prod P) ≤ _
  rw [show X = fun w => out (select w) from funext fun w => hrun w.2 w.1]
  have hv := epoch_bound hg hc hd hl hL hm hr hR k hk
  refine ⟨hout.comp hs.measurable, u, hm, hs.integrable_comp_of_integrable hv.1, ?_⟩
  have hmout : Measurable (fun w => f (out w) - f u) :=
    (hd.continuous.measurable.comp hout).sub_const _
  rw [← integral_map hs.measurable.aemeasurable hmout.aestronglyMeasurable, hs.map_eq]
  exact hv.2

def ceiling (p : Params) (T : ℕ) :=
  min (p.data.L / 2 * p.data.R ^ 2) (20 * p.data.L * p.data.R ^ 2 / ((clock p T).k : ℝ) ^ 2)

def achieves (p : Params) (T : ℕ) (A : Method p.data) (r : ℝ) : Prop :=
  ∀ f O, admissible p f O →
    riskAtMost f (fun w : A.Seed × ((i : ℕ) → O.Seed i) =>
      execute O A (fun _ => T) w.1 w.2)
      ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ r

lemma risk_mono {f : Point q → ℝ} {X : Ω → Point q} {P : ProbabilityMeasure Ω}
    {r s : ℝ} (h : riskAtMost f X P r) (hrs : r ≤ s) : riskAtMost f X P s := by
  obtain ⟨hX,u,hm,hi,he⟩ := h
  exact ⟨hX,u,hm,hi,he.trans hrs⟩

lemma constant_risk (P : ProbabilityMeasure Ω) {f : Point q → ℝ} {X : Ω → Point q}
    (hx : ∀ w, X w = q.x0) (hd : Differentiable ℝ f)
    (hl : ∀ x y, ‖gradient f x - gradient f y‖ ≤ q.L * ‖x - y‖)
    (hL : 0 < q.L) {u : Point q} (hm : IsMinOn f Set.univ u) (hr : ‖q.x0 - u‖ ≤ q.R) :
    riskAtMost f X P (q.L / 2 * q.R ^ 2) := by
  have hg := fun x => (hd x).hasGradientAt
  have hz := HeavyTailedMarkovGradient.gradient_minimizer_zero hL hg hl hm
  have hs := Gradient.smooth_upper_bound hg hl u q.x0
  rw [hz, inner_zero_left, add_zero] at hs
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2)
    (show 0 ≤ q.L / 2 by positivity)
  rw [show X = fun _ => q.x0 from funext hx]
  refine ⟨measurable_const, u, hm, integrable_const _, ?_⟩
  rw [integral_const, probReal_univ, one_smul]
  linarith

lemma blind_upper (p : Params) (T : ℕ) (hL : 0 < p.data.L) (hR : 0 < p.data.R) :
    achieves p T (method p.data) (ceiling p T) := by
  intro f O h
  obtain ⟨hc,hd,hl,⟨u,hm,hr⟩,Ω,m,μ,g,hg,rfl⟩ := h
  have hj := (sound p T).stage
  have hn : (0 : ℝ) < (clock p T).k := by exact_mod_cast (show 0 < (clock p T).k by omega)
  have hc0 := mul_nonneg hL.le (sq_nonneg p.data.R)
  by_cases hb : (clock p T).k ≤ 6
  · refine risk_mono (constant_risk _ ?_ hd hl hL hm hr) (le_min le_rfl ?_)
    · intro w
      exact (output_eq p μ g w.2 T w.1).trans (by rw [report, ite_eq_left hb])
    · apply (le_div_iff₀ (by positivity)).mpr
      have h6 : ((clock p T).k : ℝ) ≤ 6 := by exact_mod_cast hb
      have hh : ((clock p T).k : ℝ)^2 ≤ 40 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left hh hc0]
  · have he : (clock p T).k = 2 * ((clock p T).k / 2) := by
      rcases (sound p T).phase with h | h <;> omega
    refine risk_mono (epoch_risk p T hg hc hd hl hL hm hr hR _ rfl (by omega) hb) ?_
    have heq : 5 * p.data.L * p.data.R ^ 2 / (((clock p T).k / 2 : ℕ) : ℝ)^2 =
        20 * p.data.L * p.data.R ^ 2 / ((clock p T).k : ℝ)^2 := by
      conv_rhs => rw [he]
      push_cast
      ring
    rw [heq]
    apply le_min _ le_rfl
    apply (div_le_iff₀ (by positivity)).mpr
    have h7 : (7 : ℝ) ≤ (clock p T).k := by exact_mod_cast (show 7 ≤ (clock p T).k by omega)
    have hh : (40 : ℝ) ≤ ((clock p T).k : ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh hc0]

end

end

end LongTails.Proofs.ScheduleAdvice
