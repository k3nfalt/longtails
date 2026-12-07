import LongTails.Proofs.RadiusAdaptiveCounting
import LongTails.Proofs.Execution

namespace LongTails.Proofs.RadiusAdaptiveRate

open Algorithms.RadiusAdaptiveDamping RadiusAdaptiveCounting RadiusAdaptiveEnergy
open Setups.SegmentGeneralizedSmoothConvex Set OracleTemplate

lemma progress_upper {C T A : ℝ} (hc : 0 < C) (hT : 1 ≤ T) (hA : 0 ≤ A) :
    progress C T A ≤ 32 * T^2 + 16 * Real.sqrt (A/C) := by
  let v := Real.sqrt (A/C)
  have ht : 0 < T := by linarith
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v^2 = A/C := Real.sq_sqrt (div_nonneg hA hc.le)
  have hτ : 0 < floorWeight C T := by unfold floorWeight; positivity
  have he : 1 ≤ Real.exp (2*T+2) := Real.one_le_exp (by linarith)
  have hr : (floorWeight C T + A)/floorWeight C T ≤ Real.exp (2*T+2) * (1+v)^2 := by
    rw [add_div, div_self hτ.ne']
    have hh : A / floorWeight C T = v^2 * Real.exp (2*T+2) := by
      rw [hv2, floorWeight, Real.exp_neg]
      field_simp
    rw [hh]
    nlinarith only [he, mul_nonneg hv (Real.exp_pos (2*T+2)).le]
  have hlog := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hlog
  have hratio : 1+v ≤ (1+T)*Real.exp (v/T) := by
    have h1 := Real.add_one_le_exp (v/T)
    have h2 := Real.one_le_exp (div_nonneg hv ht.le)
    have h3 := mul_le_mul_of_nonneg_left h1 ht.le
    rw [mul_add, mul_div_cancel₀ _ ht.ne'] at h3
    linarith
  have hlogv := Real.log_le_log (by positivity) hratio
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at hlogv
  have hbase := Real.log_le_sub_one_of_pos (show 0 < 1+T by linarith)
  have ht2 := mul_le_mul_of_nonneg_left hlogv ht.le
  have hh : T * (Real.log (1+T) + v/T) = T * Real.log (1+T) + v := by field_simp
  rw [hh] at ht2
  unfold progress
  change 4*T*Real.log _ + 4*v ≤ 32*T^2+16*v
  nlinarith only [mul_le_mul_of_nonneg_left hlog ht.le, ht2,
    mul_le_mul_of_nonneg_left hbase ht.le, mul_nonneg ht.le (sub_nonneg.mpr hT), hv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def run (L0 L1 : ℝ) (g : E → E) (x0 : E) (k : ℕ) : State E :=
  (fun s => advance L0 L1 s (g (point L0 s)))^[k] (initial x0)

omit [CompleteSpace E] in
lemma run_succ (L0 L1 : ℝ) (g : E → E) (x0 : E) (k : ℕ) :
    run L0 L1 g x0 (k+1) = advance L0 L1 (run L0 L1 g x0 k) (g (point L0 (run L0 L1 g x0 k))) :=
  Function.iterate_succ_apply' _ _ _

omit [CompleteSpace E] in
lemma run_clock (L0 L1 : ℝ) (g : E → E) (x0 : E) (k : ℕ) : (run L0 L1 g x0 k).k = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run_succ]; exact congrArg (· + 1) ih

omit [CompleteSpace E] in
lemma weight_mono {L0 L1 : ℝ} (h0 : 0 < L0) (h1 : 0 ≤ L1) (g : E → E) (x0 : E) :
    Monotone (fun k => (run L0 L1 g x0 k).A) := by
  apply monotone_nat_of_le_succ
  intro k
  suffices hh : 0 ≤ (run L0 L1 g x0 k).A ∧ (run L0 L1 g x0 k).A ≤ (run L0 L1 g x0 (k+1)).A from hh.2
  induction k with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    rw [run_succ]
    exact le_add_of_nonneg_right (accepted_pos h0 h1 (by norm_num [scale,run,initial])
      le_rfl (trial_pos (by positivity)) (norm_nonneg _)).le
  | succ k ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [run_succ L0 L1 g x0 (k+1)]
    exact le_add_of_nonneg_right (accepted_pos h0 h1
      (le_trans zero_le_one (scale_one _)) (ih.1.trans ih.2) (trial_pos (by positivity)) (norm_nonneg _)).le

noncomputable def energy (f : E → ℝ) (u : E) (s : State E) : ℝ :=
  s.A * (f s.x - f u) + ‖s.v - u‖^2/2

lemma accuracy {L0 L1 R ε : ℝ} {f : E → ℝ} {u x0 : E} (H : Regular L0 L1 f)
    (hu : IsMinOn f univ u) (h0 : 0 < L0) (h1 : 0 ≤ L1) (hR : 0 < R) (hε : 0 < ε)
    (hdist : ‖x0-u‖ ≤ R) (N : ℕ) (hN : 1048576 * (1 + L1*R + Real.sqrt (L0*R^2/ε)) ≤ N) :
    f (run L0 L1 (gradient f) x0 N).x - f u ≤ ε := by
  let s := run L0 L1 (gradient f) x0
  let C := 1 / (16 * L0)
  let n := N / 2
  let T := scale (2*n)
  have hC : 0 < C := by dsimp [C]; positivity
  have hT : 1 ≤ T := scale_one _
  have hTp : 0 < T := by linarith
  have hAmono : Monotone (fun k => (s k).A) := weight_mono h0 h1 _ _
  have hA (k : ℕ) : 0 ≤ (s k).A := hAmono (Nat.zero_le k)
  let G := fun k => ‖gradient f (point L0 (s k))‖
  have henergy (k : ℕ) : energy f u (s (k+1)) + ((s (k+1)).A - (s k).A)^2*(G k)^2/2 ≤ energy f u (s k) := by
    simpa only [s, G, run_succ L0 L1 (gradient f) x0 k, energy] using step_energy H hu h0 h1 (s k) (hA k)
  have hemono : Antitone (fun k => energy f u (s k)) := by
    apply antitone_nat_of_succ_le
    intro k
    linarith [henergy k, mul_nonneg (sq_nonneg ((s (k+1)).A - (s k).A)) (sq_nonneg (G k))]
  have hbound (k : ℕ) : energy f u (s k) ≤ R^2/2 := by
    apply (hemono (Nat.zero_le k)).trans
    change 0 * _ + ‖x0-u‖^2/2 ≤ R^2/2
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hdist 2]
  have hEn (k : ℕ) : 0 ≤ energy f u (s k) :=
    add_nonneg (mul_nonneg (hA k) (sub_nonneg.mpr (hu (mem_univ _)))) (by positivity)
  let charge := 2048 * (L1/T)^2
  let F := fun k => progress C T (s k).A - charge * energy f u (s k)
  have hcharge : 0 ≤ charge := by dsimp [charge]; positivity
  have step (k : ℕ) (hlo : n ≤ k) (hhi : k < 2*n) : 1 + F k ≤ F (k+1) := by
    let θ := scale (s k).k
    let t := trial C θ (s k).A
    let b := accepted L0 L1 θ (s k).A t (G k)
    have hclock : (s k).k = k := run_clock ..
    have hθ : 1 ≤ θ := scale_one _
    have hθT : θ ≤ T := by
      dsimp [θ,T,scale]; rw [hclock]; gcongr
    have hθlow : T ≤ 2*θ := by
      dsimp [T,θ,scale]; rw [hclock]; push_cast
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
      have hnk : (n : ℝ) ≤ k := by exact_mod_cast hlo
      nlinarith only [Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn0), Real.sq_sqrt hk0,
        Real.sqrt_nonneg (2*n), Real.sqrt_nonneg (k:ℝ), hnk,
        sq_nonneg (Real.sqrt (2*(n:ℝ)) - 2*Real.sqrt (k:ℝ))]
    have hb : (s (k+1)).A = (s k).A + b := congrArg State.A (run_succ L0 L1 (gradient f) x0 k)
    have hbt : b ≤ t := min_le_left _ _
    by_cases he : b = t
    · have hinc := full_progress hC hT hθ hθT (hA k)
      change 1 + progress C T (s k).A ≤ progress C T ((s k).A + t) at hinc
      rw [← he, ← hb] at hinc
      dsimp [F]
      linarith only [hinc, mul_le_mul_of_nonneg_left (hemono (Nat.le_succ k)) hcharge]
    · have hh := damped_movement h0 h1 hθ (hA k) (norm_nonneg _) t b rfl rfl (lt_of_le_of_ne hbt he)
      have hmov : T ≤ 32 * L1 * (b * G k) := by linarith only [hh, hθlow]
      have hsq : 1 ≤ 2048 * (L1/T)^2 * (b^2*(G k)^2/2) := by
        have hq : 1 ≤ (32 * L1 * (b * G k))/T := (one_le_div hTp).mpr hmov
        convert pow_le_pow_left₀ zero_le_one hq 2 using 1 <;> ring
      have he := henergy k
      rw [hb, add_sub_cancel_left] at he
      dsimp [F]
      nlinarith only [hsq, mul_le_mul_of_nonneg_left he hcharge,
        progress_mono hC hTp (hA k) (hAmono (Nat.le_succ k))]
  have hsteps (i : ℕ) (hi : i ≤ n) : (i : ℝ) + F n ≤ F (n+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := step (n+i) (by omega) (by omega)
      push_cast
      rw [← Nat.add_assoc]
      have := ih (by omega)
      linarith
  have hn := hsteps n le_rfl
  have hnn : n+n ≤ N := by dsimp [n]; omega
  have hP := progress_nonneg hC hTp (hA n)
  have hclockbound : (n : ℝ) ≤ progress C T (s (n+n)).A + charge*(R^2/2) := by
    dsimp [F] at hn
    linarith only [hn, hP, mul_le_mul_of_nonneg_left (hbound n) hcharge,
      mul_nonneg hcharge (hEn (n+n))]
  by_contra! hfail
  have hfail' : ε < f (s N).x - f u := hfail
  have hf : (s (n+n)).A * ε ≤ R^2/2 := by
    apply (mul_le_mul_of_nonneg_right (hAmono hnn) hε.le).trans
    apply (mul_le_mul_of_nonneg_left hfail'.le (hA N)).trans
    exact (le_add_of_nonneg_right (by positivity)).trans (hbound N)
  let a := Real.sqrt (L0*R^2/ε)
  let q := L1*R
  have hq : 0 ≤ q := mul_nonneg h1 hR.le
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hroot : Real.sqrt ((s (n+n)).A/C) ≤ 4*a := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    dsimp [C,a]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith only [hf, sq_nonneg R]
  have hnN : (N : ℝ) ≤ 2*n+1 := by
    exact_mod_cast (show N ≤ 2*n+1 by dsimp [n]; omega)
  have hbig : 131072 * (1+q+a) ≤ n := by
    change 1048576 * (1+q+a) ≤ N at hN
    linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hTsq : T^2 ≤ 2 + (n:ℝ)/4096 := by
    dsimp [T, scale]; push_cast
    nlinarith only [Real.sq_sqrt (show 0 ≤ 2*(n:ℝ) by positivity),
      sq_nonneg (1-Real.sqrt (2*(n:ℝ))/128)]
  have hnT : (n:ℝ) ≤ 16384 * T^2 := by
    dsimp [T,scale]; push_cast
    nlinarith only [Real.sq_sqrt (show 0 ≤ 2*(n:ℝ) by positivity), Real.sqrt_nonneg (2*(n:ℝ)), hn0]
  have hqsmall : 131072*q ≤ n := by linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 131072) hq) hqsmall 2
  have hnoise : charge * (R^2/2) ≤ n/4 := by
    dsimp [charge]
    field_simp
    dsimp [q] at hsq
    nlinarith only [hsq, mul_le_mul_of_nonneg_left hnT hn0.le]
  linarith only [hclockbound, progress_upper hC hT (hA (n+n)), hroot, hTsq, hnoise, hbig, ha, hq]

end LongTails.Proofs.RadiusAdaptiveRate
