import LongTails.Proofs.SeparableLogisticSGDPingPong
import LongTails.Proofs.SeparableLogisticSGDSlowDriftInstance
import LongTails.Proofs.SeparableLogisticSGDMarkov
import LongTails.Proofs.SeparableLogisticSGDSampling

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDPingPongInstance

open LongTails.Setups.SeparableLogisticLossSGD
open LongTails.Proofs.SeparableLogisticSGDSlowDrift
open LongTails.Proofs.SeparableLogisticSGDSlowDriftInstance
open LongTails.Proofs.SeparableLogisticSGDSampling
open LongTails.Proofs.SeparableLogisticSGDMarkov
open LongTails.Proofs.SeparableLogisticSGDPingPong

lemma count_eq_hits {Ω : Type*} {n : ℕ} [NeZero n] (J : ℕ → Ω → Fin n) (S : Finset (Fin n))
    (T : ℕ) (ω : Ω) :
    (count (fun s => J s ω) (↑S : Set (Fin n)) T : ℝ) = hits J S T ω := by
  unfold count hits
  rw [Finset.card_filter]
  push_cast
  rfl

lemma margin_of_triple {p : Params} (D : Data p) (u : Point p) {g : ℝ} (hg : 0 ≤ g)
    (hu : ‖u‖ = 1) (hsep : ∀ i, g ≤ ⟪u, signed D i⟫) (a b c : Fin p.n) {la lb lc : ℝ}
    (hla : 0 ≤ la) (hlb : 0 ≤ lb) (hlc : 0 ≤ lc) (hsum : la + lb + lc = 1)
    (hcomb : la • signed D a + lb • signed D b + lc • signed D c = g • u) : margin D = g := by
  let low := fun w : {w : Point p // ‖w‖ = 1} => ⨅ i, ⟪w.val, signed D i⟫
  have bound (w : {w : Point p // ‖w‖ = 1}) : low w ≤ g := by
    have ha : low w ≤ ⟪w.val, signed D a⟫ :=
      ciInf_le (Finite.bddBelow_range (fun k => ⟪w.val, signed D k⟫)) a
    have hb : low w ≤ ⟪w.val, signed D b⟫ :=
      ciInf_le (Finite.bddBelow_range (fun k => ⟪w.val, signed D k⟫)) b
    have hc : low w ≤ ⟪w.val, signed D c⟫ :=
      ciInf_le (Finite.bddBelow_range (fun k => ⟪w.val, signed D k⟫)) c
    have he : la * ⟪w.val, signed D a⟫ + lb * ⟪w.val, signed D b⟫ + lc * ⟪w.val, signed D c⟫ =
        g * ⟪w.val, u⟫ := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← real_inner_smul_right,
        ← inner_add_right, ← inner_add_right, hcomb, real_inner_smul_right]
    have hle := real_inner_le_norm w.val u
    rw [w.property, hu, one_mul] at hle
    have h1 := mul_le_mul_of_nonneg_left ha hla
    have h2 := mul_le_mul_of_nonneg_left hb hlb
    have h3 := mul_le_mul_of_nonneg_left hc hlc
    have h4 := mul_le_mul_of_nonneg_left hle hg
    have h5 : low w = la * low w + lb * low w + lc * low w := by
      rw [← add_mul, ← add_mul, hsum, one_mul]
    linarith
  have hbd : BddAbove (Set.range low) := ⟨g, by rintro _ ⟨w, rfl⟩; exact bound w⟩
  have : Nonempty {w : Point p // ‖w‖ = 1} := ⟨⟨u, hu⟩⟩
  exact le_antisymm (ciSup_le bound) ((le_ciInf hsep).trans (le_ciSup hbd ⟨u, hu⟩))

variable (p : Params) (hd : 3 ≤ (p.d : ℕ)) (k : ℕ)

def e0 : Fin p.d := ⟨0, by omega⟩
def e1 : Fin p.d := ⟨1, by omega⟩
def e2 : Fin p.d := ⟨2, by omega⟩

noncomputable def side : ℝ := Real.sqrt (p.R ^ 2 - 2 * p.γ ^ 2)

noncomputable def ppA : Point p :=
  (Real.sqrt 2 * p.γ) • EuclideanSpace.single (e0 p hd) 1 + side p • EuclideanSpace.single (e1 p hd) 1

noncomputable def ppB : Point p :=
  (Real.sqrt 2 * p.γ) • EuclideanSpace.single (e0 p hd) 1 - side p • EuclideanSpace.single (e1 p hd) 1

noncomputable def ppC : Point p :=
  (Real.sqrt 2 * p.γ) • EuclideanSpace.single (e2 p hd) 1

noncomputable def ppU : Point p :=
  (Real.sqrt 2 / 2) • (EuclideanSpace.single (e0 p hd) 1 + EuclideanSpace.single (e2 p hd) 1)

noncomputable def pingpong : Data p where
  x i := if (i : ℕ) < k then ppA p hd else if (i : ℕ) < 2 * k then ppB p hd else ppC p hd
  positive _ := true

variable {p hd k}

lemma single_inner (a b : Fin p.d) :
    ⟪(EuclideanSpace.single a (1 : ℝ) : Point p), EuclideanSpace.single b 1⟫ =
      if a = b then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]; simp

lemma pp_inner (hR : 2 * p.γ ^ 2 ≤ p.R ^ 2) :
    ⟪ppA p hd, ppA p hd⟫ = p.R ^ 2 ∧ ⟪ppB p hd, ppB p hd⟫ = p.R ^ 2 ∧
    ⟪ppA p hd, ppB p hd⟫ = 4 * p.γ ^ 2 - p.R ^ 2 ∧
    ⟪ppC p hd, ppA p hd⟫ = 0 ∧ ⟪ppC p hd, ppB p hd⟫ = 0 ∧ ⟪ppC p hd, ppC p hd⟫ = 2 * p.γ ^ 2 ∧
    ⟪ppU p hd, ppA p hd⟫ = p.γ ∧ ⟪ppU p hd, ppB p hd⟫ = p.γ ∧ ⟪ppU p hd, ppC p hd⟫ = p.γ ∧
    ⟪ppU p hd, ppU p hd⟫ = 1 := by
  have h01 : e0 p hd ≠ e1 p hd := by simp [e0, e1, Fin.ext_iff]
  have h02 : e0 p hd ≠ e2 p hd := by simp [e0, e2, Fin.ext_iff]
  have h12 : e1 p hd ≠ e2 p hd := by simp [e1, e2, Fin.ext_iff]
  have hs : side p ^ 2 = p.R ^ 2 - 2 * p.γ ^ 2 := by
    unfold side; rw [Real.sq_sqrt]; linarith
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [ppA, ppB, ppC, ppU, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, single_inner, h01, h02,
    Ne.symm h01, Ne.symm h02, Ne.symm h12, ite_true, ite_false]
  refine ⟨by linear_combination p.γ ^ 2 * h2 + hs, by linear_combination p.γ ^ 2 * h2 + hs,
    by linear_combination p.γ ^ 2 * h2 - hs, by ring, by ring,
    by linear_combination p.γ ^ 2 * h2, by linear_combination (p.γ / 2) * h2,
    by linear_combination (p.γ / 2) * h2, by linear_combination (p.γ / 2) * h2,
    by linear_combination (1 / 2 : ℝ) * h2⟩

lemma norm_le_of_inner_le {v : Point p} {R : ℝ} (hR : 0 ≤ R) (h : ⟪v, v⟫ ≤ R ^ 2) : ‖v‖ ≤ R := by
  rw [real_inner_self_eq_norm_sq] at h
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg v]

lemma pp_signed (i : Fin p.n) : signed (pingpong p hd k) i = (pingpong p hd k).x i := by
  simp [signed, pingpong]

lemma pp_cases (i : Fin p.n) :
    ((i : ℕ) < k ∧ signed (pingpong p hd k) i = ppA p hd) ∨
    (¬ (i : ℕ) < k ∧ (i : ℕ) < 2 * k ∧ signed (pingpong p hd k) i = ppB p hd) ∨
    (¬ (i : ℕ) < 2 * k ∧ signed (pingpong p hd k) i = ppC p hd) := by
  rw [pp_signed]
  dsimp only [pingpong]
  by_cases h1 : (i : ℕ) < k
  · left; exact ⟨h1, ite_eq_left h1⟩
  · by_cases h2 : (i : ℕ) < 2 * k
    · right; left; refine ⟨h1, h2, ?_⟩; rw [ite_eq_right h1, ite_eq_left h2]
    · right; right; refine ⟨h2, ?_⟩; rw [ite_eq_right h1, ite_eq_right h2]

lemma pp_norm_le (hR0 : 0 ≤ p.R) (hR : 2 * p.γ ^ 2 ≤ p.R ^ 2) (i : Fin p.n) :
    ‖signed (pingpong p hd k) i‖ ≤ p.R := by
  obtain ⟨hAA, hBB, -, -, -, hCC, -⟩ := pp_inner (hd := hd) hR
  rcases pp_cases (hd := hd) (k := k) i with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact norm_le_of_inner_le hR0 hAA.le
  · exact norm_le_of_inner_le hR0 hBB.le
  · exact norm_le_of_inner_le hR0 (hCC.trans_le hR)

lemma pp_radius (hR0 : 0 ≤ p.R) (hR : 2 * p.γ ^ 2 ≤ p.R ^ 2) (hk : 0 < k) :
    radius (pingpong p hd k) = p.R := by
  have hle : ∀ i, ‖(pingpong p hd k).x i‖ ≤ p.R := fun i => by
    rw [← pp_signed]; exact pp_norm_le hR0 hR i
  refine radius_of_witness _ hle ⟨0, p.n.pos⟩ ?_
  have hx : (pingpong p hd k).x ⟨0, p.n.pos⟩ = ppA p hd := by
    dsimp only [pingpong]; exact ite_eq_left hk
  obtain ⟨hAA, -⟩ := pp_inner (hd := hd) hR
  rw [hx]
  rw [real_inner_self_eq_norm_sq] at hAA
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg (ppA p hd)]

lemma pp_margin (hγ : 0 ≤ p.γ) (hR : 2 * p.γ ^ 2 ≤ p.R ^ 2) (hk : 0 < k)
    (hkn : 2 * k < (p.n : ℕ)) : margin (pingpong p hd k) = p.γ := by
  obtain ⟨-, -, -, -, -, -, hUA, hUB, hUC, hUU⟩ := pp_inner (hd := hd) hR
  have hu : ‖ppU p hd‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hUU
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hUU, one_pow])
  have hsep : ∀ i, p.γ ≤ ⟪ppU p hd, signed (pingpong p hd k) i⟫ := by
    intro i
    rcases pp_cases (hd := hd) (k := k) i with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ <;> rw [h]
    · exact hUA.ge
    · exact hUB.ge
    · exact hUC.ge
  have hsa : signed (pingpong p hd k) ⟨0, p.n.pos⟩ = ppA p hd := by
    rw [pp_signed]; dsimp only [pingpong]; exact ite_eq_left hk
  have hsb : signed (pingpong p hd k) ⟨k, by omega⟩ = ppB p hd := by
    rw [pp_signed]; dsimp only [pingpong]
    rw [ite_eq_right (lt_irrefl k), ite_eq_left (by omega)]
  have hsc : signed (pingpong p hd k) ⟨2 * k, hkn⟩ = ppC p hd := by
    rw [pp_signed]; dsimp only [pingpong]
    rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
  refine margin_of_triple _ _ hγ hu hsep ⟨0, p.n.pos⟩ ⟨k, by omega⟩ ⟨2 * k, hkn⟩
    (la := 1 / 4) (lb := 1 / 4) (lc := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_
  rw [hsa, hsb, hsc]
  simp only [ppA, ppB, ppC, ppU]
  module

lemma loss_ge_of_subset {D : Data p} (w v : Point p) (s : Finset (Fin p.n))
    (hs : ∀ i ∈ s, signed D i = v) (hv : ⟪w, v⟫ ≤ 0) :
    s.card * Real.log 2 / (p.n : ℝ) ≤ loss D w := by
  unfold loss
  have hn : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  refine div_le_div_of_nonneg_right ?_ hn.le
  have hnonneg : ∀ i : Fin p.n, 0 ≤ Real.log (1 + Real.exp (-⟪w, signed D i⟫)) := fun i =>
    Real.log_nonneg (by linarith [Real.exp_pos (-⟪w, signed D i⟫)])
  calc (s.card : ℝ) * Real.log 2 = s.card • Real.log 2 := by rw [nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, Real.log (1 + Real.exp (-⟪w, signed D i⟫)) := by
        refine Finset.card_nsmul_le_sum _ _ _ fun i hi => ?_
        rw [hs i hi]
        refine Real.log_le_log (by norm_num) ?_
        have : (1 : ℝ) ≤ Real.exp (-⟪w, v⟫) := Real.one_le_exp (by linarith)
        linarith
    _ ≤ ∑ i, Real.log (1 + Real.exp (-⟪w, signed D i⟫)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hnonneg i

lemma pp_loss_ge (hkn : 2 * k < (p.n : ℕ)) (w : Point p)
    (h : ⟪w, ppA p hd⟫ ≤ 0 ∨ ⟪w, ppB p hd⟫ ≤ 0) :
    k * Real.log 2 / (p.n : ℝ) ≤ loss (pingpong p hd k) w := by
  have hcA : (Finset.univ.filter fun i : Fin p.n => (i : ℕ) < k).card = k := by
    rw [Fin.card_filter_val_lt]; omega
  have hc2 : (Finset.univ.filter fun i : Fin p.n => (i : ℕ) < 2 * k).card = 2 * k := by
    rw [Fin.card_filter_val_lt]; omega
  rcases h with h | h
  · have := loss_ge_of_subset (D := pingpong p hd k) w (ppA p hd)
      (Finset.univ.filter fun i : Fin p.n => (i : ℕ) < k) (fun i hi => by
        rcases pp_cases (hd := hd) (k := k) i with ⟨-, h'⟩ | ⟨hn, -, -⟩ | ⟨hn, -⟩
        · exact h'
        · exact absurd (Finset.mem_filter.1 hi).2 hn
        · exact absurd (Finset.mem_filter.1 hi).2 (by omega)) h
    rwa [hcA] at this
  · have hcB : ((Finset.univ.filter fun i : Fin p.n => (i : ℕ) < 2 * k) \
        (Finset.univ.filter fun i : Fin p.n => (i : ℕ) < k)).card = k := by
      rw [Finset.card_sdiff_of_subset, hc2, hcA]
      · omega
      · intro i hi
        have := (Finset.mem_filter.1 hi).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
    have := loss_ge_of_subset (D := pingpong p hd k) w (ppB p hd)
      ((Finset.univ.filter fun i : Fin p.n => (i : ℕ) < 2 * k) \
        (Finset.univ.filter fun i : Fin p.n => (i : ℕ) < k)) (fun i hi => by
        obtain ⟨h2, h1⟩ := Finset.mem_sdiff.1 hi
        have h2' := (Finset.mem_filter.1 h2).2
        have h1' : ¬ (i : ℕ) < k := fun hlt => h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)
        rcases pp_cases (hd := hd) (k := k) i with ⟨hl, -⟩ | ⟨-, -, h'⟩ | ⟨hn, -⟩
        · exact absurd hl h1'
        · exact h'
        · exact absurd h2' hn) h
    rwa [hcB] at this

lemma pingpong_integral_gt (hγ : 0 < p.γ) (hR0 : 0 ≤ p.R) (hR : 2 * p.γ ^ 2 < p.R ^ 2)
    (hkn : 2 * k < (p.n : ℕ)) {η ε c : ℝ} (hη : 0 < η) (hε : 0 < ε) (hc : 0 < c)
    (hkε : 2 * ε * p.n ≤ k * Real.log 2)
    (h1 : 2 * p.γ ^ 2 * η * c ≤ (p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 4)
    (h2 : c * (2 * ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2) *
      Real.exp (-((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2))) ≤ (p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 4)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (J : ℕ → Ω → Fin p.n) (hJ : ∀ s, Measurable (J s))
    (hlaw : ∀ s, P.map (J s) = (PMF.uniformOfFintype (Fin p.n)).toMeasure) (T : ℕ)
    (hT : T * ((2 * k : ℕ) / (p.n : ℝ)) < c / 2) :
    ε < ∫ ω, loss (pingpong p hd k)
      (iterate η (signed (pingpong p hd k)) (fun s => J s ω) T) ∂P := by
  by_contra hcon
  push Not at hcon
  let S : Finset (Fin p.n) := Finset.univ.filter fun j => (j : ℕ) < 2 * k
  have hS : S.card = 2 * k := by
    simp only [S]; rw [Fin.card_filter_val_lt]; omega
  have hn : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  obtain ⟨hAA, hBB, hAB, hCA, hCB, -⟩ := pp_inner (hd := hd) hR.le
  have hint := integrable_loss_iterate (pingpong p hd k) hη.le (pp_norm_le (hd := hd) hR0 hR.le)
    P J hJ T
  have hα : 0 < p.R ^ 2 - 2 * p.γ ^ 2 := by linarith
  have hβ : 0 ≤ 2 * p.γ ^ 2 := by positivity
  refine markov_contra J hJ hlaw S T _ (fun ω => loss_nonneg' _ _) hint hε hc hcon ?_ ?_
  · intro ω hω
    by_contra hlt
    push Not at hlt
    rw [← count_eq_hits] at hlt
    have hc0 : (0 : ℝ) ≤ count (fun s => J s ω) (↑S : Set (Fin p.n)) T := Nat.cast_nonneg _
    have hθ0 : 0 ≤ 2 * ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2) *
        Real.exp (-((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2)) := by positivity
    have hβη : 0 ≤ 2 * p.γ ^ 2 * η := by positivity
    have hmis := pp_misclassified (fun s => J s ω) (S := (↑S : Set (Fin p.n)))
      (z := signed (pingpong p hd k)) (a := ppA p hd) (b := ppB p hd) hα hβ hη rfl rfl
      (by rw [hAA]; ring) (by rw [hBB]; ring) (by rw [hAB]; ring)
      (fun i => by
        constructor
        · intro hi
          have hi' : (i : ℕ) < 2 * k := by simpa [S] using hi
          rcases pp_cases (hd := hd) (k := k) i with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨hn', -⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hi' hn'
        · intro hi
          have hi' : ¬ (i : ℕ) < 2 * k := by simpa [S] using hi
          rcases pp_cases (hd := hd) (k := k) i with ⟨hl, -⟩ | ⟨-, hl, -⟩ | ⟨-, h⟩
          · exact absurd (by omega) hi'
          · exact absurd hl hi'
          · rw [h]; exact ⟨hCA, hCB⟩) T (by nlinarith) (by nlinarith)
    have hloss := pp_loss_ge (hd := hd) hkn _ hmis
    have : 2 * ε ≤ k * Real.log 2 / (p.n : ℝ) := by
      rw [le_div_iff₀ hn]; exact hkε
    linarith
  · rw [hS]; exact hT

lemma pingpong_execute_gt (hγ : 0 < p.γ) (hR0 : 0 ≤ p.R) (hR : 2 * p.γ ^ 2 < p.R ^ 2)
    (hkn : 2 * k < (p.n : ℕ)) {η ε c : ℝ} (hη : 0 < η) (hε : 0 < ε) (hc : 0 < c)
    (hkε : 2 * ε * p.n ≤ k * Real.log 2)
    (h1 : 2 * p.γ ^ 2 * η * c ≤ (p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 4)
    (h2 : c * (2 * ((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2) *
      Real.exp (-((p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 2))) ≤ (p.R ^ 2 - 2 * p.γ ^ 2) * η / 2 / 4)
    (O : Oracle (Point p) (Point p)) (index : (k : ℕ) → O.Seed k → Fin p.n)
    (hiid : LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID
        (fun k (ω : (j : ℕ) → O.Seed j) => index k (ω k))
        (PMF.uniformOfFintype (Fin p.n)).toMeasure
        (O.law : Measure ((j : ℕ) → O.Seed j)))
    (hO : ∀ history q seed,
      O.answer history q seed = exampleGradient (pingpong p hd k) (index history.length seed) q.2)
    (T : ℕ) (hT : T * ((2 * k : ℕ) / (p.n : ℝ)) < c / 2) :
    ε < ∫ ω, loss (pingpong p hd k) (execute O (sgd p η) (fun _ => T) () ω)
      ∂(O.law : Measure ((j : ℕ) → O.Seed j)) := by
  have heq : (fun ω => execute O (sgd p η) (fun _ => T) () ω) = fun ω =>
      iterate η (signed (pingpong p hd k)) (fun s => index s (ω s)) T := by
    funext ω
    exact LongTails.Proofs.SeparableLogisticSGDExecution.execute_sgd_eq_iterate p _ η O index hO T ω
  simp only [heq]
  exact pingpong_integral_gt (hd := hd) hγ hR0 hR hkn hη hε hc hkε h1 h2
    (O.law : Measure ((j : ℕ) → O.Seed j)) (fun s ω => index s (ω s)) hiid.measurable
    hiid.marginal T hT

end LongTails.Proofs.SeparableLogisticSGDPingPongInstance
