import LongTails.Algorithms.SubmodularMaximization
import LongTails.Proofs.Execution
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.OrderClosed

namespace OracleTemplate.SubmodularMaximization

open LongTails.Setups.SubmodularMaximization

open MeasureTheory
open scoped RealInnerProductSpace Topology
open InnerProductSpace

variable {d : ℕ} {f : Point d → ℝ}

lemma inner_single_right_eq_coord (i : Fin d) (v : Point d) :
    ⟪v, EuclideanSpace.single i (1 : ℝ)⟫ = coord i v := by
  rw [EuclideanSpace.inner_single_right]
  simp [coord, EuclideanSpace.proj]

lemma coord_shift {i : Fin d} {t : ℝ} {x : Point d} (j : Fin d) :
    coord j (shift i t x) = coord j x + if j = i then t else 0 := by
  simp [coord, shift, EuclideanSpace.proj, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply]

lemma coord_ray {i : Fin d} {t : ℝ} {x : Point d} (j : Fin d) :
    coord j (x + t • EuclideanSpace.single i (1 : ℝ)) = coord j x + if j = i then t else 0 :=
  coord_shift j

lemma eq_of_coord_eq {x y : Point d} (h : ∀ i, coord i x = coord i y) : x = y := by
  ext i
  simpa [coord, EuclideanSpace.proj] using h i

lemma slope_ray_eq (x : Point d) (i : Fin d) (t : ℝ) :
    slope (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ))) 0 t =
      (f (x + t • EuclideanSpace.single i (1 : ℝ)) - f x) / t := by
  rw [slope_def_field]
  simp

lemma hasDerivAt_ray_at (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (x : Point d) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun u : ℝ => f (x + u • EuclideanSpace.single i (1 : ℝ)))
      ⟪gradient f (x + s • EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫ s := by
  have hline : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) s := by
    simpa using ((hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hbase : HasFDerivAt f
      ((InnerProductSpace.toDual ℝ (Point d)) (gradient f (x + s • EuclideanSpace.single i (1 : ℝ))))
      (x + s • EuclideanSpace.single i (1 : ℝ)) :=
    (hgrad _).hasFDerivAt
  have h := hbase.comp_hasDerivAt s hline
  convert h using 1
  · rfl
  · rw [InnerProductSpace.toDual_apply_apply]

lemma hasDerivAt_ray (hgrad : ∀ x, HasGradientAt f (gradient f x) x) (x : Point d) (i : Fin d) :
    HasDerivAt (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ)))
      ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫ 0 := by
  simpa using hasDerivAt_ray_at hgrad x i 0

lemma nhdsGT_le_nhdsNE : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
  nhdsWithin_mono _ (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) => ne_of_gt ht)

lemma grad_coord_antitone (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hsub : IsDRSubmodular f) {x y : Point d} (hxy : ∀ i, coord i x ≤ coord i y)
    (i : Fin d) : coord i (gradient f y) ≤ coord i (gradient f x) := by
  have hx := (hasDerivAt_ray hgrad x i).tendsto_slope.mono_left nhdsGT_le_nhdsNE
  have hy := (hasDerivAt_ray hgrad y i).tendsto_slope.mono_left nhdsGT_le_nhdsNE
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      slope (fun s : ℝ => f (y + s • EuclideanSpace.single i (1 : ℝ))) 0 t ≤
        slope (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ))) 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have h := hsub x y hxy i 0 t le_rfl ht0.le
    simp only [shift, zero_smul, add_zero] at h
    rw [slope_ray_eq, slope_ray_eq]
    exact div_le_div_of_nonneg_right (by linarith) ht0.le
  have hmain := le_of_tendsto_of_tendsto hy hx hev
  rwa [inner_single_right_eq_coord, inner_single_right_eq_coord] at hmain

lemma grad_coord_nonneg (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hmono : CoordMonotone f) (x : Point d) (i : Fin d) :
    0 ≤ coord i (gradient f x) := by
  have hx := (hasDerivAt_ray hgrad x i).tendsto_slope.mono_left nhdsGT_le_nhdsNE
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (0 : ℝ) ≤ slope (fun s : ℝ => f (x + s • EuclideanSpace.single i (1 : ℝ))) 0 t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hle : ∀ j, coord j x ≤ coord j (x + t • EuclideanSpace.single i (1 : ℝ)) := by
      intro j
      rw [coord_ray]
      by_cases hj : j = i
      · subst hj; simp [ht0.le]
      · simp [hj]
    have hm := hmono x (x + t • EuclideanSpace.single i (1 : ℝ)) hle
    rw [slope_ray_eq]
    exact div_nonneg (by linarith) ht0.le
  have hmain := le_of_tendsto_of_tendsto tendsto_const_nhds hx hev
  rwa [inner_single_right_eq_coord] at hmain

lemma coord_secant (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hsub : IsDRSubmodular f) (x : Point d) (i : Fin d) {t : ℝ} (ht : 0 ≤ t) :
    f (x + t • EuclideanSpace.single i (1 : ℝ)) - f x ≤ t * coord i (gradient f x) := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    simp
  · let φ : ℝ → ℝ := fun s => f (x + s • EuclideanSpace.single i (1 : ℝ))
    have hcont : ContinuousOn φ (Set.Icc 0 t) := by
      have hcf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hgrad y).continuousAt
      exact (hcf.comp (by fun_prop)).continuousOn
    have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt φ ⟪gradient f (x + s • EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫ s :=
      fun s _ => hasDerivAt_ray_at hgrad x i s
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope φ _ hpos hcont hderiv
    have hφt : φ t = f (x + t • EuclideanSpace.single i (1 : ℝ)) := by simp [φ]
    have hφ0 : φ 0 = f x := by simp [φ]
    have hle : ∀ j, coord j x ≤ coord j (x + c • EuclideanSpace.single i (1 : ℝ)) := by
      intro j
      rw [coord_ray]
      by_cases hj : j = i
      · subst hj; simp [hc.1.le]
      · simp [hj]
    have hthis : ⟪gradient f (x + c • EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫
        ≤ coord i (gradient f x) := by
      rw [inner_single_right_eq_coord]
      exact grad_coord_antitone hgrad hsub hle i
    have hkey : (f (x + t • EuclideanSpace.single i (1 : ℝ)) - f x) / t ≤ coord i (gradient f x) := by
      have ht' : t - 0 = t := by ring
      rw [ht', hφt, hφ0] at hcs
      rw [← hcs]
      exact hthis
    calc f (x + t • EuclideanSpace.single i (1 : ℝ)) - f x
        = ((f (x + t • EuclideanSpace.single i (1 : ℝ)) - f x) / t) * t := by
          rw [div_mul_cancel₀ _ hpos.ne']
      _ ≤ coord i (gradient f x) * t := mul_le_mul_of_nonneg_right hkey hpos.le
      _ = t * coord i (gradient f x) := by ring

lemma secant_aux (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hsub : IsDRSubmodular f) (n : ℕ) :
    ∀ (x y : Point d), (∀ i, coord i x ≤ coord i y) →
      (Finset.univ.filter (fun i => coord i x < coord i y)).card ≤ n →
      f y - f x ≤ ⟪gradient f x, y - x⟫ := by
  induction n with
  | zero =>
      intro x y hxy hcard
      have hall : ∀ i, coord i x = coord i y := by
        intro i
        by_contra hne
        have hlt : coord i x < coord i y := lt_of_le_of_ne (hxy i) hne
        have hpos : 0 < (Finset.univ.filter (fun i => coord i x < coord i y)).card :=
          Finset.card_pos.mpr ⟨i, by simp [hlt]⟩
        omega
      rw [eq_of_coord_eq hall]
      simp
  | succ n ih =>
      intro x y hxy hcard
      by_cases hall : ∀ i, coord i x = coord i y
      · rw [eq_of_coord_eq hall]
        simp
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hlt : coord i x < coord i y := lt_of_le_of_ne (hxy i) hi
        let z : Point d := shift i (coord i x - coord i y) y
        have hz_ne : ∀ j, j ≠ i → coord j z = coord j y := by
          intro j hj
          simp only [z, coord_shift]
          simp [hj]
        have hz_i : coord i z = coord i x := by
          simp only [z, coord_shift]
          simp
        have hxz : ∀ j, coord j x ≤ coord j z := by
          intro j
          by_cases hj : j = i
          · subst hj; rw [hz_i]
          · rw [hz_ne j hj]; exact hxy j
        have hzy : z + (coord i y - coord i z) • EuclideanSpace.single i (1 : ℝ) = y := by
          have hs : shift i (coord i y - coord i z) z = y := by
            apply eq_of_coord_eq
            intro j
            rw [coord_shift]
            by_cases hj : j = i
            · subst hj
              simp
            · simp [hj, hz_ne j hj]
          simpa [shift] using hs
        have h1 : f y - f z ≤ (coord i y - coord i x) * coord i (gradient f z) := by
          have ht : 0 ≤ coord i y - coord i z := by rw [hz_i]; linarith
          have hsec := coord_secant hgrad hsub z i ht
          rw [hzy, hz_i] at hsec
          exact hsec
        have hfilt : (Finset.univ.filter (fun j => coord j x < coord j z))
            = (Finset.univ.filter (fun j => coord j x < coord j y)).erase i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · intro hj
            by_cases hji : j = i
            · subst hji
              rw [hz_i] at hj
              exact absurd hj (lt_irrefl _)
            · exact ⟨hji, by rwa [hz_ne j hji] at hj⟩
          · rintro ⟨hji, hj⟩
            rwa [hz_ne j hji]
        have hmem : i ∈ Finset.univ.filter (fun j => coord j x < coord j y) := by
          simp [hlt]
        have hcard' : (Finset.univ.filter (fun j => coord j x < coord j z)).card ≤ n := by
          rw [hfilt, Finset.card_erase_of_mem hmem]
          omega
        have h2 := ih x z hxz hcard'
        have h3 : coord i (gradient f z) ≤ coord i (gradient f x) :=
          grad_coord_antitone hgrad hsub hxz i
        have h3m : (coord i y - coord i x) * coord i (gradient f z)
            ≤ (coord i y - coord i x) * coord i (gradient f x) :=
          mul_le_mul_of_nonneg_left h3 (by linarith)
        have hvec : y - x = (z - x) + (coord i y - coord i x) • EuclideanSpace.single i (1 : ℝ) := by
          have hz_eq : z = y + (coord i x - coord i y) • EuclideanSpace.single i (1 : ℝ) := rfl
          rw [hz_eq]
          module
        have hinner : ⟪gradient f x, y - x⟫ =
            ⟪gradient f x, z - x⟫ + (coord i y - coord i x) * coord i (gradient f x) := by
          rw [hvec, inner_add_right, real_inner_smul_right, inner_single_right_eq_coord]
        have hsplit : f y - f x = (f y - f z) + (f z - f x) := by ring
        linarith

lemma secant (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hsub : IsDRSubmodular f) {x y : Point d} (hxy : ∀ i, coord i x ≤ coord i y) :
    f y - f x ≤ ⟪gradient f x, y - x⟫ :=
  secant_aux hgrad hsub _ x y hxy le_rfl


lemma inner_ones_eq_sum (d : ℕ) (v : Point d) : ⟪v, ones d⟫ = ∑ i, coord i v := by
  rw [PiLp.inner_apply]
  simp [ones, coord, EuclideanSpace.proj]

lemma norm_ones_sq (d : ℕ) : ‖ones d‖ ^ 2 = (d : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [ones]

lemma hasDerivAt_line_ones (hgrad : ∀ x, HasGradientAt f (gradient f x) x) (s : ℝ) :
    HasDerivAt (fun u : ℝ => f (u • ones d))
      ⟪gradient f (s • ones d), ones d⟫ s := by
  have hline : HasDerivAt (fun t : ℝ => t • ones d) (ones d) s := by
    simpa using (hasDerivAt_id s).smul_const (ones d)
  have hbase : HasFDerivAt f
      ((InnerProductSpace.toDual ℝ (Point d)) (gradient f (s • ones d)))
      (s • ones d) := (hgrad _).hasFDerivAt
  have h := hbase.comp_hasDerivAt s hline
  convert h using 1
  · rfl
  · rw [InnerProductSpace.toDual_apply_apply]

lemma deriv_quad (c s : ℝ) :
    HasDerivAt (fun t : ℝ => (c / 2) * t ^ 2) (c * s) s := by
  have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have h := hp.const_mul (c / 2)
  convert h using 1
  ring

lemma grad_zero_inner_le (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hsmooth : ∀ x y : Point d, ‖gradient f x - gradient f y‖ ≤ ‖x - y‖)
    (hf0 : f 0 = 0) :
    ⟪gradient f 0, ones d⟫ ≤ f (ones d) + ‖ones d‖ ^ 2 / 2 := by
  let c1 : ℝ := ⟪gradient f 0, ones d⟫
  let c2 : ℝ := ‖ones d‖ ^ 2
  let L : ℝ → ℝ := fun s => f (s • ones d) - s * c1 + (c2 / 2) * s ^ 2
  have hL0 : L 0 = 0 := by simp [L, hf0]
  have hL1 : L 1 = f (ones d) - c1 + c2 / 2 := by simp [L]
  have hderiv : ∀ s : ℝ, HasDerivAt L
      (⟪gradient f (s • ones d), ones d⟫ - c1 + c2 * s) s := by
    intro s
    have h1 := hasDerivAt_line_ones hgrad s
    have h2 : HasDerivAt (fun t : ℝ => t * c1) c1 s := by
      simpa using (hasDerivAt_id s).mul_const c1
    have h3 := deriv_quad c2 s
    have hkey := (h1.sub h2).add h3
    convert hkey using 1
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hgrad y).continuousAt
  have hcont : ContinuousOn L (Set.Icc (0 : ℝ) 1) := by
    have h1 : Continuous fun s : ℝ => f (s • ones d) := hcf.comp (by fun_prop)
    have : Continuous L := by
      unfold L
      exact (h1.sub (by fun_prop)).add (by fun_prop)
    exact this.continuousOn
  have hcont' : ContinuousOn L (Set.Icc (0 : ℝ) 1) := hcont
  have hderiv' : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt L
      (⟪gradient f (s • ones d), ones d⟫ - c1 + c2 * s) s := fun s _ => hderiv s
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope L _ zero_lt_one hcont' hderiv'
  have hcpos : 0 < c := hc.1
  have hnonneg : 0 ≤ ⟪gradient f (c • ones d), ones d⟫ - c1 + c2 * c := by
    have hcs' := abs_real_inner_le_norm (gradient f (c • ones d) - gradient f 0) (ones d)
    have hle : ‖gradient f (c • ones d) - gradient f 0‖ ≤ ‖c • ones d - 0‖ := hsmooth _ _
    have hnorm : ‖c • ones d - (0 : Point d)‖ = c * ‖ones d‖ := by
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    have hinner_eq : ⟪gradient f (c • ones d), ones d⟫ - c1 =
        ⟪gradient f (c • ones d) - gradient f 0, ones d⟫ := by
      simp [c1, inner_sub_left]
    have hbound : ⟪gradient f (c • ones d) - gradient f 0, ones d⟫ ≥
        -(c * ‖ones d‖) * ‖ones d‖ := by
      have := neg_abs_le (⟪gradient f (c • ones d) - gradient f 0, ones d⟫)
      nlinarith [hcs', hle, hnorm, norm_nonneg (ones d), hcpos.le]
    rw [hinner_eq]
    have hc2 : c2 = ‖ones d‖ ^ 2 := rfl
    rw [hc2]
    nlinarith [hbound, norm_nonneg (ones d), hcpos.le]
  have hslope : (L 1 - L 0) / (1 - 0) = ⟪gradient f (c • ones d), ones d⟫ - c1 + c2 * c := by
    rw [← hcs]
  have hmain : L 1 - L 0 ≥ 0 := by
    rw [sub_zero, div_one] at hslope
    linarith [hslope, hnonneg]
  rw [hL0, hL1] at hmain
  linarith


lemma coord_smul_ones (d : ℕ) (c : ℝ) (i : Fin d) : coord i (c • ones d) = c := by
  simp [coord, ones]

lemma ones_sub_smul (d : ℕ) (c : ℝ) : ones d - c • ones d = (1 - c) • ones d := by
  simpa only [one_smul] using (sub_smul (1 : ℝ) c (ones d)).symm

lemma lmo_of_nonneg {d : ℕ} {g : Point d} (hg : ∀ i, 0 ≤ coord i g) :
    lmo g = ones d := by
  apply eq_of_coord_eq
  intro i
  simp only [lmo, ones, coord, EuclideanSpace.proj, PiLp.proj_apply]
  simp only [coord, EuclideanSpace.proj, PiLp.proj_apply] at hg
  simp [hg i]

lemma fw_coeff (K : ℕ) :
    (K : ℝ) / ((K : ℝ) + 1) + (1 / ((K : ℝ) + 2)) * (1 - (K : ℝ) / ((K : ℝ) + 1))
      = ((K : ℝ) + 1) / ((K : ℝ) + 2) := by
  have h1 : ((K : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((K : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

lemma one_sub_fw_coeff (K : ℕ) :
    (1 : ℝ) - (K : ℝ) / ((K : ℝ) + 1) = 1 / ((K : ℝ) + 1) := by
  have h : ((K : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma fw_coeff_le_one (K : ℕ) : (K : ℝ) / ((K : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith

noncomputable def fwStep (d : ℕ) (s : Point d × ℕ) : Point d × ℕ :=
  (s.1 + (1 / ((s.2 : ℝ) + 2)) • (ones d - s.1), s.2 + 1)

lemma fwStep_iterate (d K : ℕ) :
    (fwStep d)^[K] ((0 : Point d), 0) =
      (((K : ℝ) / ((K : ℝ) + 1)) • ones d, K) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Function.iterate_succ_apply', ih]
      apply Prod.ext
      · simp only [fwStep]
        rw [ones_sub_smul, smul_smul, ← add_smul, fw_coeff]
        congr 1
        push_cast
        ring
      · rfl

lemma execute_frankWolfe (d : ℕ) (f : Point d → ℝ) (O : Oracle (Point d) (Point d) 1)
    (hans : ∀ history (q : Fin 1 × Point d) seed, O.answer history q seed = gradient f q.2)
    (hgnn : ∀ x : Point d, ∀ i, 0 ≤ coord i (gradient f x))
    (K : ℕ) (seed : Unit) (ξ : (k : ℕ) → O.Seed k) :
    execute O (frankWolfe d) (fun _ => K) seed ξ =
      ((K : ℝ) / ((K : ℝ) + 1)) • ones d := by
  let A : Algorithm (Point d) (Point d) (Point d) 1 := frankWolfe d
  have hexec : execute O A (fun _ => K) seed ξ =
      ((K : ℝ) / ((K : ℝ) + 1)) • ones d := by
    rw [execute_eq_of_answer_eq O (fun x : Point d => gradient f x)
      (fun k q s => hans k (0, q) s) A K seed ξ]
    rw [execute_iterate (fun x : Point d => gradient f x) A K seed]
    change A.output ((fun s : Point d × ℕ => A.update s (gradient f (A.query s).2))^[K]
      ((0 : Point d), 0)) = _
    have hfun : (fun s : Point d × ℕ => A.update s (gradient f (A.query s).2)) = fwStep d := by
      funext s
      obtain ⟨x, t⟩ := s
      simp only [A, frankWolfe, fwStep]
      rw [lmo_of_nonneg (hgnn x)]
    rw [hfun]
    change A.output ((fwStep d)^[K] ((0 : Point d), 0)) = _
    rw [fwStep_iterate]
    simp only [A, frankWolfe]
  simpa [A] using hexec


lemma ones_mem_box (d : ℕ) : ones d ∈ box d := by
  intro i
  simp [coord, ones]

lemma le_ones {d : ℕ} {x : Point d} (hx : x ∈ box d) :
    ∀ i, coord i x ≤ coord i (ones d) := by
  intro i
  simpa [coord, ones] using (hx i).2

lemma ones_is_max {d : ℕ} {f : Point d → ℝ} (hf : CoordMonotone f) :
    IsMaxOn f (box d) (ones d) := by
  intro x hx
  exact hf x (ones d) (le_ones hx)

lemma budget_d_le (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (d : ℝ) ≤ 2 * ε * (((⌈(d : ℝ) / (2 * ε)⌉₊ + 2 : ℕ) : ℝ) + 1) := by
  have hε2 : (0 : ℝ) < 2 * ε := by positivity
  have hle : (d : ℝ) / (2 * ε) ≤ (⌈(d : ℝ) / (2 * ε)⌉₊ : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hε2)
  rw [div_mul_cancel₀ _ hε2.ne'] at hmul
  have hcast : (((⌈(d : ℝ) / (2 * ε)⌉₊ + 2 : ℕ) : ℝ) + 1) =
      (⌈(d : ℝ) / (2 * ε)⌉₊ : ℝ) + 3 := by push_cast; ring
  rw [hcast]
  nlinarith [hε2.le]

lemma one_sub_exp_neg_one_le : (1 : ℝ) - Real.exp (-1) ≤ 2 / 3 := by
  have h3 := Real.exp_one_lt_three
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have hone := one_div_le_one_div_of_le hpos h3.le
    rw [Real.exp_neg]
    simpa [one_div] using hone
  linarith


lemma valid_nonempty : ∃ p : Params, spec.valid p := by
  refine ⟨⟨2, (1 / 2 : ℝ)⟩, ?_⟩
  norm_num [spec]

lemma admissible_nonempty : ∃ (p : Params) (f : Point p.d → ℝ) (O : Oracle (Point p.d) (Point p.d) 1),
    spec.admissible p f O := by
  let p : Params := ⟨2, (1 / 2 : ℝ)⟩
  let f : Point p.d → ℝ := fun _ => 0
  let O : Oracle (Point p.d) (Point p.d) 1 := { answer := fun _ _ _ => 0 }
  refine ⟨p, f, O, ?_⟩
  dsimp only [spec, f, O]
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    rfl
  · intro x y hxy i s t hs hst
    rfl
  · intro x
    rfl
  · intro x
    have hg : gradient f x = 0 := (hasGradientAt_const x (0 : ℝ)).gradient
    rw [hg]
    exact hasGradientAt_const x (0 : ℝ)
  · intro x y
    simp
  · intro history q seed
    have hg : gradient f q.2 = 0 := (hasGradientAt_const q.2 (0 : ℝ)).gradient
    rw [hg]

lemma inner_eq_sum_coord {d : ℕ} (c x : Point d) :
    ⟪c, x⟫ = ∑ i : Fin d, coord i c * coord i x := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  simp [coord, EuclideanSpace.proj]

lemma modular_case (d : ℕ) {f : Point d → ℝ}
    (hgrad : ∀ x, HasGradientAt f (gradient f x) x)
    (hmono : CoordMonotone f) (hlin : ∀ x : Point d, f x = ⟪gradient f 0, x⟫) :
    lmo (gradient f 0) = ones d ∧
      (∀ x ∈ box d, f x ≤ f (lmo (gradient f 0))) ∧
      f (lmo (gradient f 0)) - f 0 = ⟪gradient f 0, lmo (gradient f 0) - 0⟫ := by
  have hc : ∀ i, 0 ≤ coord i (gradient f (0 : Point d)) :=
    fun i => grad_coord_nonneg hgrad hmono 0 i
  have hlmo : lmo (gradient f 0) = ones d := lmo_of_nonneg hc
  have hcoord_ones : ∀ i : Fin d, coord i (ones d) = 1 := fun i =>
    by simpa using coord_smul_ones d 1 i
  refine ⟨hlmo, ?_, ?_⟩
  · intro x hx
    rw [hlmo, hlin x, hlin (ones d), inner_eq_sum_coord, inner_eq_sum_coord]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcoord_ones i, mul_one]
    exact mul_le_of_le_one_right (hc i) (by simpa using (hx i).2)
  · rw [hlmo, sub_zero]
    have hf0 : f 0 = 0 := by
      rw [hlin 0, inner_zero_right]
    rw [hf0, sub_zero]
    exact hlin (ones d)

lemma budget_antitone_eps {d : ℕ} {ε ε' : ℝ} (hε' : 0 < ε') (hle : ε' ≤ ε) :
    ⌈(d : ℝ) / (2 * ε)⌉₊ ≤ ⌈(d : ℝ) / (2 * ε')⌉₊ := by
  apply Nat.ceil_mono
  have h2 : (0 : ℝ) < 2 * ε' := by positivity
  have h2' : (0 : ℝ) < 2 * ε := lt_of_lt_of_le h2 (by linarith)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) h2 (by linarith)

end OracleTemplate.SubmodularMaximization
