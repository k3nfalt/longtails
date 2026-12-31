import Mathlib.Analysis.InnerProductSpace.Basic
import LongTails.Proofs.DuelingBinaryTesting
import Mathlib.Analysis.SpecialFunctions.Exp
import LongTails.Proofs.PreferenceSignMoments
import LongTails.Proofs.HeavyTailedProbeGeometry
import LongTails.Setups.StronglyConvexDueling

section

open Finset Real
open LongTails.Proofs.DuelingBinaryTesting

namespace LongTails.Proofs.PowerMarginPrediction

lemma comparison_cost {p q x y : ℝ} (hq : q ∈ Set.Icc (1/4 : ℝ) (3/4)) :
    (mix p x y) ^ 2 ≤ (1 + 8 * (p-q)^2) * mix q (x^2) (y^2) := by
  have ht : 0 ≤ q * x^2 + (1-q) * y^2 :=
    add_nonneg (mul_nonneg (by linarith [hq.1]) (sq_nonneg _))
      (mul_nonneg (by linarith [hq.2]) (sq_nonneg _))
  have hsq : (1:ℝ) ≤ 8 * (q * (1-q)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hq.2)]
  have hp : 0 < q * (1-q) := by linarith
  have he : (q * (1-q)) * (mix p x y)^2 +
      (p * (1-q) * y - (1-p) * q * x)^2 =
      (q * (1-q) + (p-q)^2) * mix q (x^2) (y^2) := by unfold mix; ring
  change 0 ≤ mix q (x^2) (y^2) at ht
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc]
  refine (le_add_of_nonneg_right (sq_nonneg _)).trans (he.le.trans
    (mul_le_mul_of_nonneg_right ?_ ht))
  nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (p-q))]

variable {S M J : Type*} [Fintype J]

structure Predictor (S M J : Type*) [Fintype J] where
  next : S → M → J → M
  weight : S → M → J → ℝ
  chance : S → M → J → ℝ
  nonneg : ∀ s m j, 0 ≤ weight s m j
  total : ∀ s m, ∑ j, weight s m j ≤ 1
  bounded : ∀ s m j, chance s m j ∈ Set.Icc (1/4 : ℝ) (3/4)

noncomputable def forecast (P : Predictor S M J) (step : S → Bool → S)
    (test : S → Bool) : ℕ → S → M → ℝ
  | 0, s, _ => if test s then 1 else 0
  | n+1, s, m => ∑ j, P.weight s m j * mix (P.chance s m j)
      (forecast P step test n (step s true) (P.next s m j))
      (forecast P step test n (step s false) (P.next s m j))

lemma forecast_nonneg (P : Predictor S M J) (step : S → Bool → S)
    (test : S → Bool) (n : ℕ) (s : S) (m : M) : 0 ≤ forecast P step test n s m := by
  induction n generalizing s m with
  | zero => simp only [forecast]; split <;> norm_num
  | succ n ih =>
    rw [forecast]
    refine sum_nonneg fun j _ => mul_nonneg (P.nonneg s m j) ?_
    obtain ⟨hl, hu⟩ := P.bounded s m j
    exact add_nonneg (mul_nonneg (by linarith) (ih _ _)) (mul_nonneg (by linarith) (ih _ _))

noncomputable def machine (next : S → M → J → M) (guess : S → M → ℝ)
    (hg : ∀ s m, guess s m ∈ Set.Icc (1/4 : ℝ) (3/4))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) : Predictor S M (Option J) where
  next s m j := j.elim m (next s m)
  weight _ _ i := i.elim 1 w / (1 + ∑ j, w j)
  chance s m _ := guess s m
  nonneg := by
    intro s m i
    exact div_nonneg (by cases i; exact zero_le_one; exact hw _) (add_nonneg zero_le_one
      (sum_nonneg fun j _ => hw j))
  total := by
    intro s m
    rw [← sum_div, Fintype.sum_option]
    exact (div_self (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => hw j)).ne').le
  bounded s m _ := hg s m

lemma certify (next : S → M → J → M) (guess : S → M → ℝ)
    (hg : ∀ s m, guess s m ∈ Set.Icc (1/4 : ℝ) (3/4))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (step : S → Bool → S)
    (test : S → Bool) (V : M → ℝ) (δ : ℝ)
    (A : ℕ → S → M → ℝ) (H : ℕ → S → M → Prop)
    (hv : ∀ s m, H 0 s m → (A 0 s m)^2 ≤ exp (V m) * (if test s then 1 else 0))
    (ha : ∀ l s m, H (l+1) s m → ∀ b, H l (step s b) m)
    (h : ∀ l s m, H (l+1) s m →
      let Z := fun u => mix (guess s m) ((A l (step s true) u)^2) ((A l (step s false) u)^2)
      (A (l+1) s m)^2 ≤ (1 + 8*δ^2) * Z m ∨
      ∃ j, (A (l+1) s m)^2 ≤ Z m + w j * exp (V m - V (next s m j)) * Z (next s m j) ∧
      ∀ b, H l (step s b) (next s m j))
    (n : ℕ) (s : S) (m : M) (hm : H n s m) :
    let c := 8 * δ^2 + ∑ j, w j
    (A n s m)^2 ≤
      exp (n * c + V m) * forecast (machine next guess hg w hw) step test n s m := by
  intro c
  let P := machine next guess hg w hw
  induction n generalizing s m with
  | zero =>
    simpa only [forecast, Nat.cast_zero, zero_mul, zero_add] using hv s m hm
  | succ n ih =>
    let q := guess s m
    let Y (u : M) := mix q (forecast P step test n (step s true) u)
      (forecast P step test n (step s false) u)
    let Z := fun u => mix q ((A n (step s true) u)^2) ((A n (step s false) u)^2)
    have h₀ : 0 ≤ q := by unfold q; linarith [(hg s m).1]
    have h₁ : 0 ≤ 1-q := by unfold q; linarith [(hg s m).2]
    have hy (u) : 0 ≤ Y u := add_nonneg
      (mul_nonneg h₀ (forecast_nonneg _ _ _ _ _ _))
      (mul_nonneg h₁ (forecast_nonneg _ _ _ _ _ _))
    have hz (u) : 0 ≤ Z u := add_nonneg (mul_nonneg h₀ (sq_nonneg _)) (mul_nonneg h₁ (sq_nonneg _))
    have hstep (u : M) (hu : ∀ b, H n (step s b) u) : Z u ≤ exp (n*c + V u) * Y u := by
      have hh := add_le_add (mul_le_mul_of_nonneg_left (ih (step s true) u (hu true)) h₀)
        (mul_le_mul_of_nonneg_left (ih (step s false) u (hu false)) h₁)
      unfold Z Y P mix
      linarith only [hh]
    let R := ∑ j, w j * Y (next s m j)
    have hr (j) (_ : j ∈ univ) : 0 ≤ w j * Y (next s m j) := mul_nonneg (hw j) (hy _)
    have hr' : 0 ≤ R := sum_nonneg hr
    have ht : (A (n+1) s m)^2 ≤ (1 + 8*δ^2) * exp (n*c + V m) * (Y m + R) := by
      rcases h n s m hm with hh | ⟨j,hj,hj'⟩
      · rw [mul_assoc (1 + 8*δ^2)]
        exact hh.trans (mul_le_mul_of_nonneg_left ((hstep m (ha n s m hm)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr') (exp_pos _).le)) (by positivity))
      have he : w j * exp (V m - V (next s m j)) * Z (next s m j) ≤ exp (n*c + V m) * R := by
        refine le_trans (mul_le_mul_of_nonneg_left (hstep _ hj') (mul_nonneg (hw j) (exp_pos _).le)) ?_
        rw [mul_comm (w j), mul_mul_mul_comm, ← exp_add, show V m - V (next s m j) +
          (n*c + V (next s m j)) = n*c + V m by ring]
        refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
          (show w j * Y (next s m j) ≤ R from single_le_sum hr (mem_univ j)) (exp_pos _).le)
      refine hj.trans ?_
      rw [mul_assoc (1 + 8*δ^2)]
      apply le_trans _ (le_mul_of_one_le_left
        (mul_nonneg (exp_pos _).le (add_nonneg (hy m) hr')) (by nlinarith : 1 ≤ 1 + 8*δ^2))
      rw [mul_add]
      exact add_le_add (hstep _ (ha n s m hm)) he
    have hf : forecast P step test (n+1) s m = (Y m + R) / (1+∑ j, w j) := by
      rw [forecast, Fintype.sum_option]
      change 1/(1+∑ j, w j) * Y m + (∑ j, w j / (1+∑ j, w j) * Y (next s m j)) = _
      simp only [div_mul_eq_mul_div, one_mul, ← sum_div, ← add_div, R]
    rw [hf]
    refine ht.trans ?_
    have hd : 0 < 1 + ∑ j, w j := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => hw j)
    rw [← mul_div_assoc,le_div_iff₀ hd,mul_right_comm _ (Y m + R)]
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (hy m) hr')
    have h₁' : 1 + 8*δ^2 ≤ exp (8*δ^2) := by rw [add_comm]; exact add_one_le_exp _
    have h₂' : 1 + ∑ j, w j ≤ exp (∑ j, w j) := by rw [add_comm]; exact add_one_le_exp _
    refine (mul_le_mul (mul_le_mul_of_nonneg_right h₁' (exp_pos _).le) h₂' hd.le
      (by positivity)).trans_eq ?_
    rw [← exp_add, ← exp_add]
    push_cast
    unfold c
    congr 1
    ring

lemma simulation_on (next : S → M → J → M) (guess : S → M → ℝ)
    (hg : ∀ s m, guess s m ∈ Set.Icc (1/4 : ℝ) (3/4))
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (step : S → Bool → S) (p : S → ℝ)
    (test : S → Bool) (V : M → ℝ) (δ : ℝ)
    (H : ℕ → S → M → Prop)
    (hv : ∀ s m, H 0 s m → test s → 0 ≤ V m)
    (ha : ∀ l s m, H (l+1) s m → ∀ b, H l (step s b) m)
    (h : ∀ l s m, H (l+1) s m → δ < |p s - guess s m| →
      ∃ j, 8*(p s-guess s m)^2 ≤ w j * exp (V m - V (next s m j)) ∧
      ∀ b, H l (step s b) (next s m j))
    (n : ℕ) (s : S) (m : M) (hm : H n s m) :
    let c := 8 * δ^2 + ∑ j, w j
    (acceptance step p test n s)^2 ≤
      exp (n * c + V m) * forecast (machine next guess hg w hw) step test n s m := by
  refine certify next guess hg w hw step test V δ (fun l a _ => acceptance step p test l a)
    H ?_ ha ?_ n s m hm
  · intro a u hu
    rw [acceptance]
    split
    next he => simpa using one_le_exp_iff.mpr (hv a u hu he)
    · simp
  intro l a u hu Z
  have hz : 0 ≤ Z u := add_nonneg (mul_nonneg (by linarith [(hg a u).1]) (sq_nonneg _))
    (mul_nonneg (by linarith [(hg a u).2]) (sq_nonneg _))
  have he : (acceptance step p test (l+1) a)^2 ≤ (1 + 8*(p a-guess a u)^2)*Z u := by
    rw [acceptance]
    exact comparison_cost (hg a u)
  rcases le_or_gt |p a - guess a u| δ with hh|hh
  · have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hh'
    exact Or.inl (he.trans (mul_le_mul_of_nonneg_right (by linarith) hz))
  obtain ⟨j,hj,hj'⟩ := h l a u hu hh
  refine Or.inr ⟨j,he.trans ?_,hj'⟩
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hj hz)

lemma pay {a δ t V : ℝ} (ht : 1 ≤ t) (he : |a| ≤ δ*t) (hv : 8*t ≤ V) :
    8*a^2 ≤ δ^2 * exp V := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at hh
  have h : 4*t ≤ exp (4*t) := by linarith [add_one_le_exp (4*t)]
  have h' := pow_le_pow_left₀ (by linarith) h 2
  rw [sq (exp _),← exp_add] at h'
  have h'' : 8*t^2 ≤ exp V := le_trans (by nlinarith only [h',sq_nonneg t] :
    8*t^2 ≤ exp (4*t+4*t)) (exp_le_exp.mpr (by linarith))
  linarith only [hh,mul_le_mul_of_nonneg_left h'' (sq_nonneg δ)]

lemma forecast_weighted {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (P : Predictor S M J) (step : S → Bool → S)
    (test : Θ → S → Bool) {B : ℝ} (hb : 0 ≤ B)
    (ht : ∀ s, ∑ θ, w θ * (if test θ s then (1:ℝ) else 0) ≤ B)
    (n : ℕ) (s : S) (m : M) : ∑ θ, w θ * forecast P step (test θ) n s m ≤ B := by
  induction n generalizing s m with
  | zero => exact ht s
  | succ n ih =>
    simp only [forecast, mul_sum]
    rw [sum_comm]
    refine le_trans (b := ∑ j, P.weight s m j * B) (sum_le_sum fun j _ => ?_) ?_
    · have he (w a b x y : ℝ) : w * (a * mix b x y) = a * (b * (w*x) + (1-b)*(w*y)) := by
        unfold mix; ring
      simp only [he, ← mul_sum, sum_add_distrib]
      obtain ⟨hl, hu⟩ := P.bounded s m j
      refine mul_le_mul_of_nonneg_left ?_ (P.nonneg s m j)
      have h₁ : 0 ≤ P.chance s m j := by linarith
      have h₂ : 0 ≤ 1 - P.chance s m j := by linarith
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih (step s true) (P.next s m j)) h₁)
        (mul_le_mul_of_nonneg_left (ih (step s false) (P.next s m j)) h₂)).trans_eq ?_
      ring
    · rw [← sum_mul]
      exact mul_le_of_le_one_left hb (P.total s m)

lemma forecast_total {Θ : Type*} [Fintype Θ] (P : Predictor S M J) (step : S → Bool → S)
    (test : Θ → S → Bool) {B : ℝ} (hb : 0 ≤ B)
    (ht : ∀ s, ∑ θ, (if test θ s then (1:ℝ) else 0) ≤ B)
    (n : ℕ) (s : S) (m : M) : ∑ θ, forecast P step (test θ) n s m ≤ B := by
  simpa using forecast_weighted (fun _ => 1) P step test hb (by simpa using ht) n s m

lemma weighted_test {Θ : Type*} [Fintype Θ] (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ)
    (htotal : ∑ θ, w θ ≤ 1) (P : Predictor S M J) (step : S → Bool → S)
    (p : Θ → S → ℝ) (test : Θ → S → Bool) (V : Θ → M → ℝ) (c : ℝ)
    (h : ∀ θ n s m, (acceptance step (p θ) (test θ) n s)^2 ≤
      exp (n * c + V θ m) * forecast P step (test θ) n s m)
    {B : ℝ} (hb : 0 ≤ B) (ht : ∀ s, ∑ θ, w θ * (if test θ s then (1:ℝ) else 0) ≤ B)
    (n : ℕ) (s : S) (m : M) {v : ℝ} (h₀ : ∀ θ, V θ m ≤ v)
    (hbound : exp (n * c + v) * B ≤ 1 / 256) :
    (∑ θ, w θ * acceptance step (p θ) (test θ) n s) ≤ 1 / 16 := by
  have hl : (∑ θ, w θ * (acceptance step (p θ) (test θ) n s)^2) ≤ 1/256 := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left
      (forecast_weighted w P step test hb ht n s m) (exp_pos _).le).trans hbound)
    rw [mul_sum]
    refine sum_le_sum fun θ _ => ?_
    rw [mul_left_comm (exp _) (w θ)]
    exact mul_le_mul_of_nonneg_left ((h θ n s m).trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [h₀ θ]))
      (forecast_nonneg _ _ _ _ _ _))) (hw θ)
  have he (a : ℝ) : a ≤ 8*a^2+1/32 := by nlinarith only [sq_nonneg (a - 1/16)]
  have hu := sum_le_sum (s := univ) fun θ _ => mul_le_mul_of_nonneg_left
    (he (acceptance step (p θ) (test θ) n s)) (hw θ)
  simp only [mul_add, mul_left_comm (w _) (8:ℝ), sum_add_distrib, ← mul_sum, ← sum_mul] at hu
  linarith only [hu, htotal, hl]

end LongTails.Proofs.PowerMarginPrediction

end

section

namespace LongTails.Proofs.PowerMarginTesting

open scoped RealInnerProductSpace
open Finset Real DuelingBinaryTesting PowerMarginPrediction
open LongTails.Setups.StronglyConvexDueling (Point)
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)

variable {d : ℕ}

lemma rare_projection (hd : 0 < d) {q : ℝ} (hq : 0 < q) {x : Point d} (hx : ‖x‖ ≤ 1)
    (test : (Fin d → Bool) → Bool)
    (ht : ∀ θ, test θ → q/2 ≤ |⟪x, initialVector θ⟫|) :
    (∑ θ, if test θ then (1:ℝ) else 0) ≤ 2^d * (2 * exp (-((d:ℝ)*q^2)/8)) := by
  let t := √(d:ℝ)*q/2
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have ha : ∑ i, x i ^ 2 ≤ 1 := by
    have he := OracleTemplate.MatrixGeneralizedZO.norm_sq_eq_sum x
    simp only [← sq] at he
    rw [← he]
    nlinarith [norm_nonneg x]
  have hl : ∀ θ, (if test θ then (1:ℝ) else 0) * exp (d*q^2/4 : ℝ) ≤
      2 * cosh (t * RademacherDirections.lin (fun i => x i) θ) := by
    intro θ
    split
    next h =>
      have hh := ht θ h
      rw [initialVector, real_inner_smul_right, OracleTemplate.MatrixGeneralizedZO.inner_vec] at hh
      rw [abs_mul, abs_of_pos (by positivity : 0 < (√(d:ℝ))⁻¹)] at hh
      change q/2 ≤ (√(d:ℝ))⁻¹ * |RademacherDirections.lin (fun i => x i) θ| at hh
      have he := (le_inv_mul_iff₀ (by positivity : 0 < √(d:ℝ))).mp hh
      have hh' : (d:ℝ)*q^2/4 ≤ t * |RademacherDirections.lin (fun i => x i) θ| := by
        unfold t
        nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ √(d:ℝ)*q),
          congrArg (fun z => z*q^2) (sq_sqrt hdp.le)]
      rw [one_mul, ← cosh_abs,abs_mul,abs_of_pos (by unfold t; positivity : 0 < t), cosh_eq]
      linarith only [exp_le_exp.mpr hh', exp_pos (-(t * |RademacherDirections.lin (fun i => x i) θ|))]
    next => rw [zero_mul]; exact mul_nonneg (by norm_num) (cosh_pos _).le
  have hs := sum_le_sum (s := univ) fun θ _ => hl θ
  rw [← sum_mul, ← mul_sum] at hs
  apply le_of_mul_le_mul_right _ (exp_pos (d*q^2/4 : ℝ))
  refine hs.trans ((mul_le_mul_of_nonneg_left
    (PreferenceSignMoments.cosh_sum_bound (fun i => x i) t) (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [mul_assoc ((2:ℝ)^d), mul_assoc (2:ℝ) (exp _), ← exp_add]
  rw [← mul_assoc, mul_comm (2:ℝ), mul_assoc]
  gcongr
  unfold t
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (√(d:ℝ)*q)), congrArg (fun z => z*q^2) (sq_sqrt hdp.le)]

lemma rare_direction (hd : 0 < d) {x : Point d} (hx : ‖x‖ ≤ 1)
    (test : (Fin d → Bool) → Bool)
    (ht : ∀ θ, test θ → 1/2 ≤ ⟪x, initialVector θ⟫) :
    (∑ θ, if test θ then (1:ℝ) else 0) ≤ 2^d * (2 * exp (-(d:ℝ)/8)) := by
  simpa using rare_projection hd one_pos hx test (fun θ h => (ht θ h).trans (le_abs_self _))

end LongTails.Proofs.PowerMarginTesting

end
