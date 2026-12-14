import LongTails.Proofs.AgingChainHardLip
import LongTails.Proofs.AbcHardOracle
import LongTails.Proofs.Execution

open OracleTemplate
open scoped BigOperators RealInnerProductSpace Topology

namespace LongTails.Proofs.AgingChainSimulation

open LongTails.Proofs.AgingChainProfiles (ifPos ifNeg)
open LongTails.Proofs.AgingChainField LongTails.Proofs.AgingChainWall
open LongTails.Proofs.AgingChainHard
open LongTails.Proofs.EllSmoothChain (Chain trunc trunc_apply trunc_congr)
open LongTails.Proofs.EllSmoothHard (Space)
open LongTails.Proofs.AbcHardFunction (sel sel_apply sel_norm sel_opNorm sel_adjoint adjoint_norm
  adjoint_congr)
open LongTails.Proofs.AbcHardOracle (Scale toUnit toUnit_hasFDerivAt)

variable {d n : ℕ} {R : ℝ}

noncomputable def visibleField (r : ℕ) (u : Chain n) : Chain n :=
  WithLp.toLp 2 (fun k => if k.val < r then fgrad (trunc r u) k else 0)

lemma visibleField_congr (r : ℕ) (u v : Chain n)
    (h : ∀ i : Fin (n + 1), i.val < r → u i = v i) : visibleField r u = visibleField r v := by
  simp only [visibleField, trunc_congr r u v h]

lemma visibleField_eq (m : ℕ) (u : Chain n)
    (hs : ∀ i : Fin (n + 1), m ≤ i.val → |u i| ≤ 1 / 128) :
    visibleField (m + 1) u = fgrad u := by
  ext k
  simp only [visibleField]
  by_cases hk : k.val < m + 1
  · rw [ifPos hk, fgrad_trunc m u hs]
  · rw [ifNeg hk, fgrad_zero_beyond m u hs k (by omega)]

noncomputable def pval (R : ℝ) (π : Fin (n + 1) ↪ Fin d) (r : ℕ) (w : Space d) : ℝ :=
  cutR R (‖w‖ ^ 2) * fC (trunc r (sel π w)) + 16 * R * Vw (‖w‖ ^ 2 / R ^ 2)

noncomputable def pgradv (R : ℝ) (π : Fin (n + 1) ↪ Fin d) (r : ℕ) (w : Space d) : Space d :=
  cutR R (‖w‖ ^ 2) • (sel π).adjoint (visibleField r (sel π w)) +
    (2 * dcutR R (‖w‖ ^ 2) * fC (trunc r (sel π w)) + wco R w) • w

lemma pval_prefix (π ρ : Fin (n + 1) ↪ Fin d) (r : ℕ) (w : Space d)
    (h : ∀ i : Fin (n + 1), i.val < r → π i = ρ i) : pval R π r w = pval R ρ r w := by
  have hs : ∀ i : Fin (n + 1), i.val < r → sel π w i = sel ρ w i := by
    intro i hi; rw [sel_apply, sel_apply, h i hi]
  unfold pval
  rw [trunc_congr r _ _ hs]

lemma pgradv_prefix (π ρ : Fin (n + 1) ↪ Fin d) (r : ℕ) (w : Space d)
    (h : ∀ i : Fin (n + 1), i.val < r → π i = ρ i) : pgradv R π r w = pgradv R ρ r w := by
  have hs : ∀ i : Fin (n + 1), i.val < r → sel π w i = sel ρ w i := by
    intro i hi; rw [sel_apply, sel_apply, h i hi]
  have hv := visibleField_congr r _ _ hs
  have hsupp : ∀ k : Fin (n + 1), r ≤ k.val → visibleField r (sel ρ w) k = 0 := by
    intro k hk
    simp only [visibleField]
    rw [ifNeg (by omega)]
  unfold pgradv
  rw [trunc_congr r _ _ hs, hv, adjoint_congr π ρ _ r hsupp h]

lemma far_sq (hR : 0 < R) {w : Space d} (hw : ¬ ‖w‖ ≤ 4 * R) : 16 * R ^ 2 ≤ ‖w‖ ^ 2 := by
  push Not at hw
  nlinarith

lemma pval_exact (hR : 0 < R) (π : Fin (n + 1) ↪ Fin d) (r : ℕ) (w : Space d)
    (h : ‖w‖ ≤ 4 * R → ∀ i : Fin (n + 1), r ≤ i.val → |sel π w i| ≤ 1 / 128) :
    pval R π (r + 1) w = hval R π w := by
  unfold pval hval
  by_cases hw : ‖w‖ ≤ 4 * R
  · rw [fC_trunc r _ (h hw)]
  · rw [cutR_of_ge hR (far_sq hR hw), zero_mul, zero_mul]

lemma pgradv_exact (hR : 0 < R) (π : Fin (n + 1) ↪ Fin d) (r : ℕ) (w : Space d)
    (h : ‖w‖ ≤ 4 * R → ∀ i : Fin (n + 1), r ≤ i.val → |sel π w i| ≤ 1 / 128) :
    pgradv R π (r + 1) w = hgrad R π w := by
  unfold pgradv hgrad bco vfield
  by_cases hw : ‖w‖ ≤ 4 * R
  · rw [fC_trunc r _ (h hw), visibleField_eq r _ (h hw)]
  · rw [cutR_of_ge hR (far_sq hR hw), dcutR_of_ge hR (far_sq hR hw)]
    simp

noncomputable def objective (R : ℝ) (Sc : Scale) (π : Fin (n + 1) ↪ Fin d) (x0 x : Space d) : ℝ :=
  Sc.a * hval R π (toUnit Sc x0 x)

noncomputable def objGrad (R : ℝ) (Sc : Scale) (π : Fin (n + 1) ↪ Fin d) (x0 x : Space d) :
    Space d :=
  (Sc.a / Sc.lam) • hgrad R π (toUnit Sc x0 x)

lemma objective_hasGradientAt (hR : 0 < R) (Sc : Scale) (π : Fin (n + 1) ↪ Fin d)
    (x0 x : Space d) : HasGradientAt (objective R Sc π x0) (objGrad R Sc π x0 x) x := by
  have hd := ((hval_hasGradientAt hR π (toUnit Sc x0 x)).hasFDerivAt.comp x
    (toUnit_hasFDerivAt Sc x0 x)).const_mul Sc.a
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hd.congr_fderiv ?_
  ext v
  simp only [objGrad, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.map_smul]
  have := Sc.hlam
  field_simp

lemma objective_gradient (hR : 0 < R) (Sc : Scale) (π : Fin (n + 1) ↪ Fin d) (x0 x : Space d) :
    gradient (objective R Sc π x0) x = objGrad R Sc π x0 x :=
  (objective_hasGradientAt hR Sc π x0 x).gradient

abbrev Method (d : ℕ) := Algorithm (Space d) (ℝ × Space d) (Space d)

noncomputable def partialReply (R : ℝ) (Sc : Scale) (π : Fin (n + 1) ↪ Fin d) (r : ℕ)
    (x0 x : Space d) : ℝ × Space d :=
  (Sc.a * pval R π r (toUnit Sc x0 x), (Sc.a / Sc.lam) • pgradv R π r (toUnit Sc x0 x))

lemma partial_prefix (Sc : Scale) (π ρ : Fin (n + 1) ↪ Fin d) (r : ℕ) (x0 x : Space d)
    (h : ∀ i : Fin (n + 1), i.val < r → π i = ρ i) :
    partialReply R Sc π r x0 x = partialReply R Sc ρ r x0 x := by
  simp only [partialReply, pval_prefix π ρ r _ h, pgradv_prefix π ρ r _ h]

lemma partial_exact (hR : 0 < R) (Sc : Scale) (π : Fin (n + 1) ↪ Fin d) (r : ℕ) (x0 x : Space d)
    (h : ‖toUnit Sc x0 x‖ ≤ 4 * R →
      ∀ i : Fin (n + 1), r ≤ i.val → |sel π (toUnit Sc x0 x) i| ≤ 1 / 128) :
    partialReply R Sc π (r + 1) x0 x = (objective R Sc π x0 x, objGrad R Sc π x0 x) := by
  simp only [partialReply, objective, objGrad, pval_exact hR π r _ h, pgradv_exact hR π r _ h]

noncomputable def simulated (R : ℝ) (A : Method d) (s : A.State) (Sc : Scale) (x0 : Space d)
    (π : Fin (n + 1) ↪ Fin d) : ℕ → A.State
  | 0 => s
  | j + 1 =>
    let st := simulated R A s Sc x0 π j
    A.update st (partialReply R Sc π (j + 1) x0 (A.query st).2)

lemma simulated_prefix (A : Method d) (s : A.State) (Sc : Scale) (x0 : Space d)
    (π ρ : Fin (n + 1) ↪ Fin d) (j : ℕ) (h : ∀ i : Fin (n + 1), i.val < j → π i = ρ i) :
    simulated R A s Sc x0 π j = simulated R A s Sc x0 ρ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [simulated, ih (fun i hi => h i (by omega)), partial_prefix Sc π ρ _ _ _ h]

noncomputable def observation (R : ℝ) (A : Method d) (s : A.State) (Sc : Scale) (x0 : Space d)
    (j : Fin (n + 1)) (π : Fin (n + 1) ↪ Fin d) : Space d :=
  let st := simulated R A s Sc x0 π j.val
  toUnit Sc x0 (if j.val < n then (A.query st).2 else A.output st)

lemma observation_prefix (A : Method d) (s : A.State) (Sc : Scale) (x0 : Space d)
    (j : Fin (n + 1)) (π ρ : Fin (n + 1) ↪ Fin d)
    (h : ∀ i : Fin (n + 1), i.val < j → π i = ρ i) :
    observation R A s Sc x0 j π = observation R A s Sc x0 j ρ := by
  simp only [observation, simulated_prefix A s Sc x0 π ρ j.val h]

noncomputable def realStep (R : ℝ) (A : Method d) (Sc : Scale) (x0 : Space d)
    (π : Fin (n + 1) ↪ Fin d) (st : A.State) : A.State :=
  let x := (A.query st).2
  A.update st (objective R Sc π x0 x, objGrad R Sc π x0 x)

lemma hard_output (hR : 0 < R) (glow : ℝ)
    (hlow : ∀ (π : Fin (n + 1) ↪ Fin d) (w : Space d),
      (‖w‖ ≤ 4 * R → |sel π w (Fin.last n)| ≤ 1 / 128) → glow ≤ ‖hgrad R π w‖)
    (A : Method d) (s : A.State) (Sc : Scale) (x0 : Space d)
    (π : Fin (n + 1) ↪ Fin d) (h : ∀ j : Fin (n + 1),
      ‖observation R A s Sc x0 j π‖ ≤ 4 * R →
      ∀ i : Fin (n + 1), j.val ≤ i.val → |sel π (observation R A s Sc x0 j π) i| ≤ 1 / 128) :
    Sc.a / Sc.lam * glow ≤ ‖objGrad R Sc π x0 (A.output ((realStep R A Sc x0 π)^[n] s))‖ := by
  have eqsim (j : ℕ) (hj : j ≤ n) :
      (realStep R A Sc x0 π)^[j] s = simulated R A s Sc x0 π j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hlt : j < n := by omega
      have hh := h ⟨j, by omega⟩
      simp only [observation, hlt, ↓reduceIte] at hh
      rw [Function.iterate_succ_apply', ih (by omega), simulated, partial_exact hR _ _ _ _ _ hh]
      rfl
  rw [eqsim n le_rfl]
  let w := toUnit Sc x0 (A.output (simulated R A s Sc x0 π n))
  change Sc.a / Sc.lam * glow ≤ ‖(Sc.a / Sc.lam) • hgrad R π w‖
  have hpos := div_pos Sc.ha Sc.hlam
  rw [norm_smul, Real.norm_of_nonneg hpos.le]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  apply hlow
  intro hw4
  have hh := h (Fin.last n)
  simp only [observation, Fin.val_last, lt_self_iff_false, ↓reduceIte] at hh
  exact hh hw4 (Fin.last n) le_rfl

noncomputable def oracle (f : Space d → ℝ) : Oracle (Space d) (ℝ × Space d) where
  answer _ q _ := (f q.2, gradient f q.2)

lemma exact_output (hR : 0 < R) (A : Method d) (seed : A.Seed) (x0 : Space d) (Sc : Scale)
    (π : Fin (n + 1) ↪ Fin d) (ξ : (k : ℕ) → (oracle (objective R Sc π x0)).Seed k) :
    execute (oracle (objective R Sc π x0)) A (fun _ => n) seed ξ =
      A.output ((realStep R A Sc x0 π)^[n] (A.initial seed)) := by
  let f := objective R Sc π x0
  let resp := fun (_ : ℕ) (q : Fin 1 × Space d) => ((f q.2, gradient f q.2) : ℝ × Space d)
  let step := fun z : A.State × ℕ => (A.update z.1 (resp z.2 (A.query z.1)), z.2 + 1)
  rw [execute_indexed_of_answer _ A n seed ξ resp (fun _ _ => rfl)]
  change A.output ((step^[n]) (A.initial seed, 0)).1 = _
  have hpost (j : ℕ) :
      (step^[j]) (A.initial seed, 0) = ((realStep R A Sc x0 π)^[j] (A.initial seed), j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      simp [step, realStep, resp, f, objective_gradient hR]
  rw [hpost]

end LongTails.Proofs.AgingChainSimulation
