import LongTails.Proofs.PowerMarginTrials
import LongTails.Proofs.PowerMarginRankCost
import LongTails.Proofs.PowerMarginTranslation
import LongTails.Proofs.DuelingReferenceDrift

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginProbes
open LongTails.Algorithms.PowerMarginStep
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginProgress

open PowerMarginTrials PowerMarginRankCost PowerMarginDraw PowerMarginCollisions
open PowerMarginDensity Finset

variable {d L K M N : ℕ} {η A σ h : ℝ} (p : Kernel (Pair d)) {x z : Point d}
  {P : Point d → Point d}

lemma step_bound (hP : ∀ y, ‖P y-z‖ ≤ ‖y-z‖) {v : Point d} (hv : ‖v‖ ≤ A)
    (u : Trial (Pair d) ℝ) :
    bill p ((η*A)^2 * (1/N)) (fun y => ‖y-z‖^2) (u.map fun a => P (x - (η*a) • v)) ≤
      ‖x-z‖^2 - (2*η*⟪v,x-z⟫)*bill p 0 id u + (η*A)^2 * energy p u N := by
  let F := fun a : ℝ => (η*A)^2 * a^2 + (-(2*η*⟪v,x-z⟫))*a + ‖x-z‖^2
  have he a : ‖P (x - (η*a) • v) - z‖^2 ≤ F a := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (hP _) 2)
    rw [sub_right_comm, norm_sub_sq_real, real_inner_smul_right,real_inner_comm v (x-z),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg (η*a))]
  rw [map_bill]
  refine (mono p _ _ _ u he).trans_eq ?_
  have ht := affine p (1/N) (fun a : ℝ => a^2) id u ((η*A)^2) (-(2*η*⟪v,x-z⟫)) (‖x-z‖^2) 0
  simp only [mul_zero, add_zero,id] at ht
  unfold F energy
  rw [ht]
  ring

lemma implies (hP : ∀ y, ‖P y-z‖ ≤ ‖y-z‖) (hv : ∀ i : Grid d L K, ‖vec i‖ ≤ A)
    (hη : 0 < η) (hA : 0 < A) (hh : 0 < h) (ht : 360*η*A*(M+1:ℝ)*2^M ≤ 1)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (f : Grid d L K → ℝ)
    (hc : 1/(6*2^M) ≤ collision prob f h)
    (he : ∀ i j : Grid d L K, energy p (rankTrial x σ n t M i j) N ≤
      3 + charge |f j-f i| h M)
    (hd : collision prob f h / 10 ≤ ∑ i : Grid d L K, prob i * (⟪vec i,x-z⟫/A) * ∑ j : Grid d L K, prob j *
      bill p 0 id (rankTrial x σ n t M i j)) :
    bill p ((η*A)^2 * (1/N)) (fun y => ‖y-z‖^2) (searchStep L K σ η n t M P x) +
      η*A / (60*2^M) ≤ ‖x-z‖^2 := by
  let I := Grid d L K
  let u := fun i j : I => rankTrial x σ n t M i j
  let a := fun i j => bill p 0 id (u i j)
  let g := fun i : I => ⟪vec i,x-z⟫/A
  let b := fun i j => charge |f j-f i| h M
  let B := fun i j => ‖x-z‖^2 + (-(2*η*A))*(g i * a i j) + (η*A)^2 * (3+b i j)
  have ht' : ∑ i : I, prob i = 1 := prob_total
  have hw (i : I) : 0 ≤ prob i := (prob_pos _).le
  have hi : bill p ((η*A)^2 * (1/N)) (fun y => ‖y-z‖^2) (searchStep L K σ η n t M P x) ≤
      ∑ i, ∑ j, prob i * prob j * B i j := by
    unfold searchStep
    rw [bind_bill,draw_bill _ _ _ _ hw ht']
    apply sum_le_sum
    intro i _
    rw [bind_bill,draw_bill _ _ _ _ hw ht',mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_left ((step_bound p hP (hv i) (u i j)).trans ?_)
      (mul_nonneg (hw i) (hw j))
    unfold B b g a u
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left (he i j) (by positivity))
    field_simp
    ring
  let C := collision prob f h
  let D := ∑ i, prob i * g i * ∑ j, prob j * a i j
  let R := ∑ i, ∑ j, prob i * prob j * b i j
  have heq : (∑ i, ∑ j, prob i * prob j * B i j) =
      ‖x-z‖^2 - 2*η*A*D + (η*A)^2 * (3+R) := by
    have H (i j : I) : prob i * prob j * B i j =
        prob i * prob j * ‖x-z‖^2 - 2*η*A*(prob i*g i*(prob j*a i j)) +
        (η*A)^2*(prob i*prob j*3+prob i*prob j*b i j) := by unfold B; ring
    simp only [H,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,D,R]
    rw [ht',one_mul,one_mul,one_mul]
  rw [heq] at hi
  have hr : R ≤ 18*M*2^M*C := charge_average prob f hw hh M
  have hd' : C/10 ≤ D := hd
  have hc' : 1 ≤ 6*2^M*C := by
    have := (div_le_iff₀ (by positivity : (0:ℝ) < 6*2^M)).mp hc
    unfold C
    linarith only [this]
  have h₁ : (η*A)^2*(3+R) ≤ η*A*C/10 := by
    have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ η*A*C by
                                                              unfold C
                                                              exact mul_nonneg (by positivity)
                                                                (collision_nonneg _ _ hw h))
    linarith only [h₂,mul_le_mul_of_nonneg_left (show 3+R ≤ 36*(M+1:ℝ)*2^M*C by
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (show 0 ≤ 2^M*C by linarith)]) (sq_nonneg (η*A))]
  have h₃ : η*A / (60*2^M) ≤ η*A*C/10 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hc' (show 0 ≤ η*A by positivity)]
  linarith only [h₃,h₁,hi,mul_le_mul_of_nonneg_left hd' (show 0 ≤ η*A by positivity)]

end LongTails.Proofs.PowerMarginProgress

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginProbes
open LongTails.Algorithms.PowerMarginStep
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginStep

open PowerMarginTrials PowerMarginRankCost PowerMarginSchedule PowerMarginDensity
open PowerMarginCollisions PowerMarginDrift PowerMarginTranslation PowerMarginLattice
open PowerMarginConcentration PowerMarginVariance

variable {d L K m M N : ℕ} {A η σ ε δ s e : ℝ} {G : NNReal}
  {p : Kernel (Pair d)} {x z : Point d} {P : Point d → Point d} {f : Point d → ℝ}

lemma concentrated (hf : ConvexOn ℝ (Ball d) f)
    (hl : LipschitzOnWith G f (Ball d)) (hσ : 0 < σ)
    (hi : ∀ i : Grid d L K, ‖x + σ • vec i‖ < 1)
    {h : ℝ} (hh : 0 < h) (ht : 4*G*σ*L ≤ 2^M*h) :
    1/(6*2^M) ≤ collision prob (fun i : Grid d L K => f (x + σ • vec i)) h := by
  let X := fun i : Grid d L K => x + σ • vec i
  let F := fun i => f (X i)
  have hw (i : Grid d L K) := (prob_pos i).le
  have hv : (∑ i, ∑ j, prob i * prob j * (F i - F j)^2) ≤ 2 * (G * (σ*(2*L)))^2 := by
    apply probe_variance weight (fun a => (weight_pos a).le) weight_sum hf hl X hi (by positivity)
    intro v w i j
    by_cases he : i = j
    · subst j
      right
      refine ⟨rfl,?_⟩
      simp [X,vec,PowerMarginVariance.swap]
      rw [← mul_sub, abs_mul, abs_of_pos hσ]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (by linarith [coord_le (v i),coord_le (w i)])) hσ.le
    · left
      simp [X,vec,PowerMarginVariance.swap,Ne.symm he]
  have hh' : 1/2 ≤ collision prob F (((2^M:ℕ):ℝ)*h) := by
    apply collision_half hw prob_total (by positivity)
    refine hv.trans ?_
    push_cast
    linarith only [pow_le_pow_left₀ (by positivity) ht 2]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    scaled_floor prob F hw hh (by exact Nat.one_le_pow _ _ (by norm_num)) hh'

lemma progress (H : Mesh d L K m A δ) (B : Levels s e N M)
    (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    (hx : x ∈ Ball d) (hz : z ∈ Ball d)
    (hσ : 0 < σ) (hi : ∀ i : Grid d L K, ‖x + σ • vec i‖ < 1)
    (he : 0 < ε) (hr : (G:ℝ)*(δ + 2*σ*(√d*L)) ≤ ε)
    (hg : f z + 2*ε < f x)
    (ht : 4*G*σ*L ≤ 2^M*(σ*ε/A))
    (hd : 640*δ ≤ 1/(6*2^M)) (he' : 2*(M+1:ℝ)*e ≤ 1/(6*2^M))
    (hs : ∀ i j : Grid d L K, Signal p (probe x σ i) (probe x σ j)
      (f (x + σ • vec i)) (f (x + σ • vec j)) s M (σ*ε/A))
    (hP : ∀ y, ‖P y-z‖ ≤ ‖y-z‖)
    (hη : 0 < η) (hη' : 360*η*A*(M+1:ℝ)*2^M ≤ 1) :
    bill p ((η*A)^2 * (1/N)) (fun y => ‖y-z‖^2)
      (searchStep L K σ η (schedule N M) (cutoff s M) M P x) + η*A / (60*2^M) ≤ ‖x-z‖^2 := by
  have ha : 0 < A := by linarith [H.base]
  have hh : 0 < σ*ε/A := by positivity
  have hc := concentrated hf hl hσ hi hh ht
  have hw : ‖x-z‖ ≤ 2 := (norm_sub_le _ _).trans
    (by linarith [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hz])
  have hv (i : Grid d L K) : ‖vec i‖ ≤ A := (vec_le _).trans (by linarith [H.width,H.base])
  refine PowerMarginProgress.implies p hP hv hη ha hh hη' _ _ _ hc
    (fun i j => (pair_bounds B (hs i j)).1) ?_
  apply shift_drift H _ _ hw hh _ (hd.trans hc)
  · intro i j
    exact (pair_bounds B (hs i j)).2.trans (add_le_add le_rfl (he'.trans hc))
  · intro y hy i hi' k hk hk'
    exact rise H hf hl hz hσ hi hr hg i hi' hy k hk hk'

end LongTails.Proofs.PowerMarginStep

end
