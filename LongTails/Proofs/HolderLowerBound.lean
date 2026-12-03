import LongTails.Setups.HighDimensionalHolderSmoothNonconvex
import LongTails.Proofs.AgingChainSimulation
import LongTails.Proofs.HolderLowerScale
import LongTails.Proofs.CorruptedFirstOrderLowerBound
import LongTails.Proofs.EllSmoothLowerBound
import LongTails.TemplateLowerBound

open MeasureTheory OracleTemplate
open scoped BigOperators ENNReal RealInnerProductSpace

namespace LongTails.Proofs.HolderHiding

open LongTails.Proofs.AgingChainSimulation LongTails.Proofs.AgingChainHard
open LongTails.Proofs.EllSmoothHard (Space)
open LongTails.Proofs.AbcHardFunction (sel sel_apply)
open LongTails.Proofs.AbcHardOracle (Scale toUnit)
open LongTails.Proofs.SmoothConvexFiniteHiding
open LongTails.Proofs.FiniteSumNondualLowerHiding LongTails.Proofs.FiniteSumNondualLowerExposure
open LongTails.Proofs.FiniteSumNondualLowerAveraging LongTails.Proofs.FiniteSumNondualLowerBound

open Classical

variable {d n : ℕ} {R : ℝ}

def Hit (R : ℝ) (A : Method d) (s : A.State) (Sc : Scale) (x0 : Space d)
    (w : List (Fin d)) : Prop :=
  ∃ j : Fin (n + 1), ∃ π : Fin (n + 1) ↪ Fin d, List.ofFn π = w ∧
    0 < hits (largeSet (4 * R) (1 / 128) (observation R A s Sc x0 j π)) (w.drop j.val)

lemma few_hits (hR : 0 < R) (A : Method d) (s : A.State) (Sc : Scale) (x0 : Space d)
    (hd : 2 ^ 21 * ((n : ℝ) + 1) ^ 2 * R ^ 2 + ((n : ℝ) + 1) ≤ (d : ℝ)) :
    8 * (∑ w : CoordinateWords d n, if Hit (n := n) R A s Sc x0 w.val then (1 : ℝ) else 0) ≤
      Fintype.card (CoordinateWords d n) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let X : ℝ := 2 ^ 18 * R ^ 2
  let D : ℝ := d - (n + 1)
  have hr : (4 * R) ^ 2 / (1 / 128) ^ 2 = X := by
    simp only [X]
    field_simp; ring
  have hXpos : 0 < X := by simp only [X]; positivity
  have hroom : 8 * (((n : ℝ) + 1) ^ 2 * X) ≤ D := by
    simp only [D, X]
    linarith
  have hD : 0 ≤ D :=
    (by positivity : (0 : ℝ) ≤ 8 * (((n : ℝ) + 1) ^ 2 * X)).trans hroom
  have hc := bounded_prefix_bad_count (d := d) (K := n + 1) (4 * R) (1 / 128) D
    (by positivity) (by norm_num) hD (by simp only [D]; push_cast; linarith)
    Fin.val (fun j : Fin (n + 1) => j.isLt.le) (observation R A s Sc x0)
    (observation_prefix A s Sc x0)
  let U := (distinctWords (n + 1) (Finset.univ : Finset (Fin d)))
  let B := U.filter (Hit (n := n) R A s Sc x0)
  have heq := subtype_indicator_sum U (Hit (n := n) R A s Sc x0)
  change (∑ w : CoordinateWords d n, if Hit (n := n) R A s Sc x0 w.val then (1 : ℝ) else 0) =
    (B.card : ℝ) at heq
  rw [heq]
  simp only [Fintype.card_fin, hr, Nat.cast_succ] at hc
  have hcnt : D * (B.card : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) * X * (U.card : ℝ) := by
    convert hc using 1
    apply congrArg (fun s : Finset (List (Fin d)) => D * (s.card : ℝ))
    ext w
    simp only [B, U, Finset.mem_filter, Hit]
  change 8 * (B.card : ℝ) ≤ Fintype.card (↥U)
  rw [Fintype.card_coe]
  have hm := mul_le_mul_of_nonneg_right hroom (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)
  have hx : 0 < ((n : ℝ) + 1) ^ 2 * X := by positivity
  apply (mul_le_mul_iff_right₀ hx).mp
  nlinarith only [hm, hcnt]

lemma miss_lower (hR : 0 < R) (glow : ℝ)
    (hlow : ∀ (π : Fin (n + 1) ↪ Fin d) (w : Space d),
      (‖w‖ ≤ 4 * R → |sel π w (Fin.last n)| ≤ 1 / 128) → glow ≤ ‖hgrad R π w‖)
    (A : Method d) (s : A.State) (Sc : Scale) (x0 : Space d)
    (w : CoordinateWords d n) (hh : ¬ Hit (n := n) R A s Sc x0 w.val) :
    Sc.a / Sc.lam * glow ≤ ‖objGrad R Sc (coordinateEmbedding w) x0
      (A.output ((realStep R A Sc x0 (coordinateEmbedding w))^[n] s))‖ := by
  apply hard_output hR glow hlow
  intro j hj i hi
  rw [sel_apply]
  apply not_largeSet_small _ _ _ hj
  intro hm
  exact hh ⟨j, coordinateEmbedding w, coordinateEmbedding_labels w,
    by simpa only [coordinateEmbedding_labels] using (hits_drop_positive (coordinateEmbedding w)
      j.val _ i hi hm)⟩

end LongTails.Proofs.HolderHiding

namespace LongTails.Proofs.HolderLowerBound

open LongTails.Setups.HolderSmoothNonconvex
open LongTails.Proofs.AgingChainSimulation LongTails.Proofs.AgingChainHard
open LongTails.Proofs.AgingChainHardLip LongTails.Proofs.AgingChainConstants
open LongTails.Proofs.AgingChainField LongTails.Proofs.HolderLowerScale
open LongTails.Proofs.HolderHiding
open LongTails.Proofs.EllSmoothHard (Space)
open LongTails.Proofs.EllSmoothChain (Chain)
open LongTails.Proofs.AbcHardFunction (sel)
open LongTails.Proofs.AbcHardOracle (Scale toUnit)
open LongTails.Proofs.FiniteSumNondualLowerAveraging LongTails.Proofs.FiniteSumNondualLowerBound
open LongTails.Proofs.CorruptedFirstOrderAveraging

open Classical

abbrev HD := LongTails.Setups.HighDimensionalHolderSmoothNonconvex.spec

lemma valid_nonempty : ∃ p : Params, HD.valid p := by
  have hlog : Real.log (1 + 2 ^ 100) ≤ 71 := by
    have h1 : Real.log (1 + 2 ^ 100) ≤ Real.log ((2 : ℝ) ^ 101) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow] at h1
    have := Real.log_two_lt_d9
    push_cast at h1
    linarith
  have hlog0 : 0 ≤ Real.log (1 + 2 ^ 100) := Real.log_nonneg (by norm_num)
  set P : ℝ := 1 + Real.log (1 + 2 ^ 100) with hP
  have hP1 : 1 ≤ P := by linarith
  have hP72 : P ≤ 72 := by linarith
  have hP4 : P ^ 4 ≤ 72 ^ 4 := pow_le_pow_left₀ (by linarith) hP72 4
  have hP41 : 1 ≤ P ^ 4 := one_le_pow₀ hP1
  have hX : Xq 1 1 (2 ^ 100) 1 = 2 ^ 100 := by
    unfold Xq; simp
  have hD : Dq 1 1 (2 ^ 100) 1 = 2 ^ 72 * P ^ 4 := by
    unfold Dq Pq
    rw [hX, ← hP]
    have e1 : (2 : ℝ) ^ ((72 : ℝ) / 1) = 2 ^ 72 := by
      rw [div_one]; exact_mod_cast Real.rpow_natCast 2 72
    have e2 : P ^ ((2 * (1 + 1) / 1 : ℝ)) = P ^ 4 := by
      rw [show (2 * (1 + 1) / 1 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e1, e2]
  have hden : (2 : ℝ) ^ 72 * P ^ 4 ≤ 2 ^ 100 := by
    have h1 := mul_le_mul_of_nonneg_left hP4 (by positivity : (0 : ℝ) ≤ 2 ^ 72)
    have h2 : (2 : ℝ) ^ 72 * 72 ^ 4 ≤ 2 ^ 100 := by norm_num
    linarith
  have hN1 : 1 ≤ Nq 1 1 (2 ^ 100) 1 := by
    unfold Nq
    rw [hX, hD]
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity)]
    linarith
  have hN2 : (Nq 1 1 (2 ^ 100) 1 : ℝ) ≤ 2 ^ 100 := by
    have h := Nq_le_X (H := 1) (ν := 1) (Δ := 2 ^ 100) (ε := 1) one_pos one_pos
      (by positivity) one_pos
    rw [hX] at h
    exact h
  refine ⟨⟨2 ^ 70 * (2 ^ 101) ^ 8, 1, 1, 2 ^ 100, 1, 0⟩,
    ⟨one_pos, one_pos, le_refl _, (by norm_num : (0 : ℝ) ≤ 2 ^ 100), one_pos⟩, hN1, ?_⟩
  have h8 : ((Nq 1 1 (2 ^ 100) 1 : ℝ) + 1) ^ 8 ≤ (2 ^ 101) ^ 8 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 8
  change 2 ^ 70 * ((Nq 1 1 (2 ^ 100) 1 : ℝ) + 1) ^ 8 ≤ ((2 ^ 70 * (2 ^ 101) ^ 8 : ℕ) : ℝ)
  have e : ((2 ^ 70 * (2 ^ 101) ^ 8 : ℕ) : ℝ) = 2 ^ 70 * (2 ^ 101) ^ 8 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [e]
  exact mul_le_mul_of_nonneg_left h8 (by norm_num : (0 : ℝ) ≤ 2 ^ 70)

lemma rad_facts (n : ℕ) :
    0 < Rad (n + 1) ∧ 12 * ((n : ℝ) + 1) ≤ Rad (n + 1) ∧
      3 * (8 * (36 + (n : ℝ))) ≤ 8 * Rad (n + 1) ∧ 5 * Gf (n + 1) + 1000 ≤ Rad (n + 1) ∧
      2 * (8 * (36 + (n : ℝ))) ^ 2 ≤ gsq (n + 1) * Rad (n + 1) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by linarith
  have hm2 : m ≤ m ^ 2 := by nlinarith
  have hm3 : m ^ 2 ≤ m ^ 3 := by nlinarith [sq_nonneg m]
  have hR : Rad (n + 1) = 2 ^ 24 * m ^ 3 := by unfold Rad; push_cast; rfl
  have hG : Gf (n + 1) ≤ 1121 + 128 / 5 * m := by
    have := Gam_le_self (n + 1) (by omega)
    unfold Gf
    push_cast at this
    linarith
  have hgs : 1 / (2 ^ 29 * m ^ 3) ≤ gsq (n + 1) := by
    have h := gsq_ge (n + 1) m (by omega) (by
      have := log_le_pred (N := n + 1) (by omega)
      push_cast at this ⊢
      linarith)
    exact h
  rw [hR]
  refine ⟨by positivity, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  have hpos : (0 : ℝ) < 2 ^ 29 * m ^ 3 := by positivity
  have h1 : 2 ^ 19 * m ^ 3 ≤ gsq (n + 1) * (2 ^ 24 * m ^ 3) ^ 2 := by
    have h2 : 1 / (2 ^ 29 * m ^ 3) * (2 ^ 24 * m ^ 3) ^ 2 ≤ gsq (n + 1) * (2 ^ 24 * m ^ 3) ^ 2 :=
      mul_le_mul_of_nonneg_right hgs (by positivity)
    have e : 1 / (2 ^ 29 * m ^ 3) * (2 ^ 24 * m ^ 3) ^ 2 = 2 ^ 19 * m ^ 3 := by
      field_simp
    linarith
  have h3 : 2 * (8 * (36 + (n : ℝ))) ^ 2 ≤ 165888 * m ^ 2 := by
    have : 36 + (n : ℝ) ≤ 36 * m := by linarith
    nlinarith
  nlinarith

lemma hgrad_lower {d : ℕ} (n : ℕ) (π : Fin (n + 1) ↪ Fin d) (w : Space d)
    (hs : ‖w‖ ≤ 4 * Rad (n + 1) → |sel π w (Fin.last n)| ≤ 1 / 128) :
    Real.sqrt (gsq (n + 1) / 2) ≤ ‖hgrad (Rad (n + 1)) π w‖ := by
  obtain ⟨hR, -, hK, -, hg⟩ := rad_facts n
  rcases le_total (‖w‖ ^ 2) (4 * Rad (n + 1) ^ 2) with hw | hw
  · have hw4 : ‖w‖ ≤ 4 * Rad (n + 1) := by nlinarith [norm_nonneg w]
    have hsm := hs hw4
    have hu : sel π w (Fin.last n) < 1 / 4 := by
      have := le_abs_self (sel π w (Fin.last n)); linarith
    have h1 := hgrad_near_lower hR π w hw hu
    have h2 : (8 * (36 + (n : ℝ))) ^ 2 / Rad (n + 1) ^ 2 ≤ gsq (n + 1) / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : gsq (n + 1) / 2 ≤ ‖hgrad (Rad (n + 1)) π w‖ ^ 2 := by linarith
    calc Real.sqrt (gsq (n + 1) / 2) ≤ Real.sqrt (‖hgrad (Rad (n + 1)) π w‖ ^ 2) :=
          Real.sqrt_le_sqrt h3
      _ = ‖hgrad (Rad (n + 1)) π w‖ := Real.sqrt_sq (norm_nonneg _)
  · have h1 := hgrad_far_lower hR hK π w hw
    have h2 : gsq (n + 1) ≤ 1 / 2 := min_le_left _ _
    have h3 : Real.sqrt (gsq (n + 1) / 2) ≤ Real.sqrt ((8 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq (by norm_num)] at h3
    linarith

lemma hgrad_bounds {d : ℕ} (n : ℕ) (π : Fin (n + 1) ↪ Fin d) :
    (∀ w : Space d, ‖hgrad (Rad (n + 1)) π w‖ ≤ Gf (n + 1) + 36) ∧
    (∀ x y : Space d, ‖hgrad (Rad (n + 1)) π x - hgrad (Rad (n + 1)) π y‖ ≤
      (Lf (n + 1) + 1) * ‖x - y‖) := by
  obtain ⟨hR, hR12, -, hRG, -⟩ := rad_facts n
  have hΓ0 := Gam_nonneg (n + 1)
  have hΓ := (Gam_sq (n + 1)).le
  have hGf : ∀ u : Chain n, ‖fgrad u‖ ≤ Gf (n + 1) :=
    fun u => fgrad_norm_le (Gam (n + 1)) hΓ0 hΓ u
  have hLf : ∀ u u' : Chain n, ‖fgrad u - fgrad u'‖ ≤ Lf (n + 1) * ‖u - u'‖ :=
    fun u u' => fgrad_lipschitz (Gam (n + 1)) hΓ0 hΓ u u'
  have hGf0 : 0 ≤ Gf (n + 1) := by unfold Gf; positivity
  have hLf0 : 0 ≤ Lf (n + 1) := by unfold Lf; positivity
  refine ⟨fun w => hgrad_norm_le hR hR12 (Gf (n + 1)) hGf π w, fun x y => ?_⟩
  have h := hgrad_lipschitz hR hR12 (Gf (n + 1)) (Lf (n + 1)) hGf0 hLf0 hGf hLf π x y
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have : (5 * Gf (n + 1) + 1000) / Rad (n + 1) ≤ 1 := by
    rw [div_le_one hR]; exact hRG
  linarith

noncomputable def scale (p : Params) (hp : HD.valid p) : Scale :=
  ⟨aq p.H p.ν p.Δ p.ε, lamq p.H p.ν p.Δ p.ε,
    aq_pos hp.1.1 hp.1.2.2.2.1 hp.1.2.2.2.2, lamq_pos hp.1.1 hp.1.2.2.2.1 hp.1.2.2.2.2⟩

lemma scale_ratio (p : Params) (hp : HD.valid p) :
    (scale p hp).a / (scale p hp).lam = rq p.H p.ν p.Δ p.ε := by
  have hl := lamq_pos (ν := p.ν) hp.1.1 hp.1.2.2.2.1 hp.1.2.2.2.2
  change aq p.H p.ν p.Δ p.ε / lamq p.H p.ν p.Δ p.ε = _
  unfold aq
  field_simp

lemma instance_admissible (p : Params) (hp : HD.valid p) (n : ℕ)
    (hn : n ≤ Nq p.H p.ν p.Δ p.ε) (π : Fin (n + 1) ↪ Fin p.d) :
    HD.admissible p (objective (Rad (n + 1)) (scale p hp) π p.x0)
      (oracle (objective (Rad (n + 1)) (scale p hp) π p.x0)) := by
  have hH := hp.1.1
  have hν := hp.1.2.1
  have hν1 := hp.1.2.2.1
  have hΔ := hp.1.2.2.2.1
  have hε := hp.1.2.2.2.2
  have hN1 : 1 ≤ Nq p.H p.ν p.Δ p.ε := hp.2.1
  obtain ⟨hR, -, -, -, -⟩ := rad_facts n
  set Sc := scale p hp with hSc
  set R := Rad (n + 1) with hRdef
  have hlam : 0 < lamq p.H p.ν p.Δ p.ε := lamq_pos hH hΔ hε
  have hr := rq_pos (ν := p.ν) hH hΔ hε
  have hM := Mq_pos (ν := p.ν) hH hΔ hε
  have hP := log_le_Pq hH hν hΔ hε (N := n + 1) (by omega) (by omega)
  have hP1 := Pq_ge_one (ν := p.ν) hH hΔ hε
  obtain ⟨hGb, hLb⟩ := hgrad_bounds (d := p.d) n π
  have hGle := Gf_le (n + 1) _ (by omega) hP
  have hLle := Lf_le (n + 1) _ (by omega) hP
  refine ⟨fun x => ?_, fun x y => ?_, fun x => ?_, fun _ _ _ => rfl⟩
  · rw [objective_gradient hR]; exact objective_hasGradientAt hR _ _ _ _
  · rw [objective_gradient hR, objective_gradient hR]
    unfold objGrad
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (div_pos Sc.ha Sc.hlam).le, hSc,
      scale_ratio p hp]
    set u := toUnit (scale p hp) p.x0 x with hu
    set u' := toUnit (scale p hp) p.x0 y with hu'
    have hdiff : ‖u - u'‖ = ‖x - y‖ / lamq p.H p.ν p.Δ p.ε := by
      have e : u - u' = (1 / lamq p.H p.ν p.Δ p.ε) • (x - y) := by
        rw [hu, hu']
        unfold toUnit
        change (1 / lamq p.H p.ν p.Δ p.ε) • (x - p.x0) - (1 / lamq p.H p.ν p.Δ p.ε) • (y - p.x0) = _
        rw [← smul_sub]
        congr 1
        abel
      rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    set δ := ‖hgrad R π u - hgrad R π u'‖ with hδ
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hδ1 : δ ≤ 2 * (2 ^ 11 * Real.sqrt (Pq p.H p.ν p.Δ p.ε)) := by
      have h1 := hGb u
      have h2 := hGb u'
      have h3 : δ ≤ ‖hgrad R π u‖ + ‖hgrad R π u'‖ := norm_sub_le _ _
      linarith
    have ht0 : 0 ≤ ‖x - y‖ / lamq p.H p.ν p.Δ p.ε := by positivity
    have hδ2 : δ ≤ 2 ^ 21 * Pq p.H p.ν p.Δ p.ε * (‖x - y‖ / lamq p.H p.ν p.Δ p.ε) := by
      have h1 := hLb u u'
      rw [hdiff] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hLle ht0)
    have h4 := le_rpow_mul hδ0 hδ1 hδ2 hν hν1
    have e5 : (2 ^ 21 * Pq p.H p.ν p.Δ p.ε * (‖x - y‖ / lamq p.H p.ν p.Δ p.ε)) ^ p.ν =
        (2 ^ 21 * Pq p.H p.ν p.Δ p.ε) ^ p.ν * (‖x - y‖ ^ p.ν / (rq p.H p.ν p.Δ p.ε *
          Mq p.H p.ν p.Δ p.ε / p.H)) := by
      rw [Real.mul_rpow (by positivity) ht0, Real.div_rpow (norm_nonneg _) hlam.le,
        lamq_pow hH hν hΔ hε]
    rw [e5] at h4
    have hMge := Mq_ge hH hν hν1 hΔ hε
    have hxy : 0 ≤ ‖x - y‖ ^ p.ν := Real.rpow_nonneg (norm_nonneg _) _
    have hq : 0 ≤ ‖x - y‖ ^ p.ν / (rq p.H p.ν p.Δ p.ε * Mq p.H p.ν p.Δ p.ε / p.H) := by
      positivity
    have h6 : δ ≤ Mq p.H p.ν p.Δ p.ε * (‖x - y‖ ^ p.ν / (rq p.H p.ν p.Δ p.ε *
        Mq p.H p.ν p.Δ p.ε / p.H)) := by
      refine h4.trans ?_
      have e7 : (2 * (2 ^ 11 * Real.sqrt (Pq p.H p.ν p.Δ p.ε))) ^ (1 - p.ν) *
          ((2 ^ 21 * Pq p.H p.ν p.Δ p.ε) ^ p.ν * (‖x - y‖ ^ p.ν / (rq p.H p.ν p.Δ p.ε *
            Mq p.H p.ν p.Δ p.ε / p.H))) =
          ((2 * (2 ^ 11 * Real.sqrt (Pq p.H p.ν p.Δ p.ε))) ^ (1 - p.ν) *
            (2 ^ 21 * Pq p.H p.ν p.Δ p.ε) ^ p.ν) * (‖x - y‖ ^ p.ν / (rq p.H p.ν p.Δ p.ε *
              Mq p.H p.ν p.Δ p.ε / p.H)) := by ring
      rw [e7]
      exact mul_le_mul_of_nonneg_right hMge hq
    have e8 : rq p.H p.ν p.Δ p.ε * (Mq p.H p.ν p.Δ p.ε * (‖x - y‖ ^ p.ν /
        (rq p.H p.ν p.Δ p.ε * Mq p.H p.ν p.Δ p.ε / p.H))) = p.H * ‖x - y‖ ^ p.ν := by
      field_simp
    rw [← e8]
    exact mul_le_mul_of_nonneg_left h6 hr.le
  · have h0 : toUnit Sc p.x0 p.x0 = 0 := by simp [toUnit]
    have hv0 := hval_zero_le hR π (d := p.d)
    have hv1 := hval_ge hR π (toUnit Sc p.x0 x)
    have ha := aq_pos (ν := p.ν) hH hΔ hε
    have hgap := gap_final hH hν hν1 hΔ hε
    have hn1 : ((n : ℝ) + 1) ≤ 2 * (Nq p.H p.ν p.Δ p.ε : ℝ) := by
      have : n + 1 ≤ 2 * Nq p.H p.ν p.Δ p.ε := by omega
      exact_mod_cast this
    have hSa : Sc.a = aq p.H p.ν p.Δ p.ε := rfl
    simp only [objective, h0]
    rw [hSa]
    nlinarith [mul_le_mul_of_nonneg_left hn1 ha.le]

lemma glow_ratio (p : Params) (hp : HD.valid p) (N : ℕ) (hN : N ≤ Nq p.H p.ν p.Δ p.ε) :
    4 * p.ε ≤ (scale p hp).a / (scale p hp).lam * Real.sqrt (gsq (N + 1) / 2) := by
  have hH := hp.1.1
  have hν := hp.1.2.1
  have hΔ := hp.1.2.2.2.1
  have hε := hp.1.2.2.2.2
  have hP := log_le_Pq hH hν hΔ hε (N := N + 1) (by omega) (by omega)
  have hP1 := Pq_ge_one (ν := p.ν) hH hΔ hε
  have hP0 : 0 < Pq p.H p.ν p.Δ p.ε := by linarith
  have hg := gsq_ge (N + 1) _ (by omega) hP
  set P := Pq p.H p.ν p.Δ p.ε with hPdef
  have hp32 : 0 < P ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP0 _
  have hsq : (P ^ (3 / 2 : ℝ)) ^ 2 = P ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le]
    norm_num
  have hroot : 1 / (2 ^ 15 * P ^ (3 / 2 : ℝ)) ≤ Real.sqrt (gsq (N + 1) / 2) := by
    apply Real.le_sqrt_of_sq_le
    have e : (1 / (2 ^ 15 * P ^ (3 / 2 : ℝ))) ^ 2 = 1 / (2 ^ 30 * P ^ 3) := by
      rw [div_pow, mul_pow, hsq]; norm_num
    rw [e]
    have e2 : (1 : ℝ) / (2 ^ 30 * P ^ 3) = 1 / (2 ^ 29 * P ^ 3) / 2 := by
      field_simp
    rw [e2]
    linarith
  rw [scale_ratio p hp]
  unfold rq
  rw [← hPdef]
  have e3 : 2 ^ 17 * p.ε * P ^ (3 / 2 : ℝ) * (1 / (2 ^ 15 * P ^ (3 / 2 : ℝ))) = 4 * p.ε := by
    field_simp; norm_num
  rw [← e3]
  exact mul_le_mul_of_nonneg_left hroot (by positivity)

lemma exists_failure (p : Params) (hp : HD.valid p) (A : Method p.d) (N : ℕ)
    (hN : N ≤ Nq p.H p.ν p.Δ p.ε) :
    ∃ (f : Space p.d → ℝ) (O : Oracle (Space p.d) (ℝ × Space p.d)),
      HD.admissible p f O ∧
      ¬HD.successful p f (fun z : A.Seed × ((j : ℕ) → O.Seed j) =>
        execute O A (fun _ => N) z.1 z.2) ⟨(A.law : Measure _).prod (O.law : Measure _),
          inferInstance⟩ := by
  have hε := hp.1.2.2.2.2
  obtain ⟨hR, -, -, -, -⟩ := rad_facts N
  set Sc := scale p hp with hSc
  set R := Rad (N + 1) with hRdef
  let W := CoordinateWords p.d N
  have hNq : ((N : ℝ) + 1) ≤ (Nq p.H p.ν p.Δ p.ε : ℝ) + 1 := by
    have : (N : ℝ) ≤ (Nq p.H p.ν p.Δ p.ε : ℕ) := by exact_mod_cast hN
    linarith
  have hN0 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hdim : 2 ^ 21 * ((N : ℝ) + 1) ^ 2 * R ^ 2 + ((N : ℝ) + 1) ≤ (p.d : ℝ) := by
    have h3 : 2 ^ 70 * ((Nq p.H p.ν p.Δ p.ε : ℝ) + 1) ^ 8 ≤ (p.d : ℝ) := hp.2.2
    have hpow := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ (N : ℝ) + 1) hNq 8
    have hRe : R = 2 ^ 24 * ((N : ℝ) + 1) ^ 3 := by
      rw [hRdef]; unfold Rad; push_cast; rfl
    have e : 2 ^ 21 * ((N : ℝ) + 1) ^ 2 * R ^ 2 = 2 ^ 69 * ((N : ℝ) + 1) ^ 8 := by
      rw [hRe]; ring
    rw [e]
    have h8 : ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 8 := by
      calc ((N : ℝ) + 1) = ((N : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((N : ℝ) + 1) ^ 8 := pow_le_pow_right₀ hN0 (by norm_num)
    nlinarith [pow_pos (by linarith : (0 : ℝ) < (N : ℝ) + 1) 8]
  have hnd : N + 1 ≤ p.d := by
    have h1 : ((N : ℝ) + 1) ≤ (p.d : ℝ) := by
      have : 0 ≤ 2 ^ 21 * ((N : ℝ) + 1) ^ 2 * R ^ 2 := by positivity
      linarith
    exact_mod_cast h1
  let f (w : W) := objective R Sc (coordinateEmbedding w) p.x0
  let B (w : W) := {z : A.Seed × (ℕ → Unit) |
    4 * p.ε ≤ ‖gradient (f w) (execute (oracle (f w)) A (fun _ => N) z.1 z.2)‖}
  let Q : Measure (ℕ → Unit) := Measure.dirac (fun _ => ())
  let P : Measure (A.Seed × (ℕ → Unit)) := (A.law : Measure _).prod Q
  have hc : 0 < Fintype.card W := coordinateWords_card_pos p.d N hnd
  have hratio := glow_ratio p hp N hN
  have hw (z : A.Seed × (ℕ → Unit)) :
      (Fintype.card W : ℝ) / 2 ≤ ∑ w, if z ∈ B w then (1 : ℝ) else 0 := by
    let st := A.initial z.1
    let bad (w : W) := Hit (n := N) R A st Sc p.x0 w.val
    have hbad := few_hits hR A st Sc p.x0 hdim
    change 8 * (∑ w : W, if bad w then (1 : ℝ) else 0) ≤ Fintype.card W at hbad
    have hpoint (w : W) :
        1 ≤ (if bad w then (1 : ℝ) else 0) + (if z ∈ B w then (1 : ℝ) else 0) := by
      by_cases hh : bad w
      · simp [hh]; split <;> norm_num
      · have hl := miss_lower hR (Real.sqrt (gsq (N + 1) / 2)) (hgrad_lower N) A st Sc p.x0 w hh
        have hz : z ∈ B w := by
          change 4 * p.ε ≤ ‖gradient (f w) (execute (oracle (f w)) A (fun _ => N) z.1 z.2)‖
          erw [exact_output hR A z.1 p.x0 Sc (coordinateEmbedding w) z.2, objective_gradient hR]
          linarith
        simp [hh, hz]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hpoint w)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at hs
    linarith
  have : IsProbabilityMeasure Q :=
    inferInstanceAs (IsProbabilityMeasure (Measure.dirac (fun _ : ℕ => ())))
  have : IsProbabilityMeasure P :=
    inferInstanceAs (IsProbabilityMeasure ((A.law : Measure A.Seed).prod Q))
  obtain ⟨w, hw⟩ := some_bad_set P B hc hw
  refine ⟨f w, oracle (f w), instance_admissible p hp N hN _, ?_⟩
  intro hs
  obtain ⟨-, hint, hle⟩ := hs
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (f := fun z => ‖gradient (f w) (execute (oracle (f w)) A (fun _ => N) z.1 z.2)‖)
    (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) hint (4 * p.ε)
  have hreal : (1 / 4 : ℝ) < P.real (B w) := by
    have h1 : P (B w) ≠ ⊤ := measure_ne_top _ _
    have h2 := (ENNReal.toReal_lt_toReal (by norm_num) h1).mpr hw
    have h3 : ((1 / 4 : ℝ≥0∞)).toReal = 1 / 4 := by norm_num
    rw [h3] at h2
    exact h2
  have hB : P.real (B w) = P.real {z : A.Seed × (ℕ → Unit) |
      4 * p.ε ≤ ‖gradient (f w) (execute (oracle (f w)) A (fun _ => N) z.1 z.2)‖} := rfl
  rw [hB] at hreal
  have hfin : 4 * p.ε * P.real {z : A.Seed × (ℕ → Unit) |
      4 * p.ε ≤ ‖gradient (f w) (execute (oracle (f w)) A (fun _ => N) z.1 z.2)‖} ≤ p.ε :=
    hmark.trans hle
  nlinarith

end LongTails.Proofs.HolderLowerBound
