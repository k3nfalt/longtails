import LongTails.Proofs.RpcdExecution
import LongTails.Proofs.RpcdEnvelope
import LongTails.Proofs.RpcdPeak

noncomputable section

open Finset Matrix Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

lemma repeats_const (A : Hessian n) (k : ℕ) (x : Point n) (c : ℝ) :
    repeats A k (fun _ => c) x = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeats, show epoch A (fun _ => c) = fun _ => c by
      ext; exact expect_const (words_nonempty _) c, ih]

lemma repeats_pos {f : Point n → ℝ} (h : ∀ x, 0 ≤ f x)
    (A : Hessian n) (k : ℕ) (x : Point n) : 0 ≤ repeats A k f x := by
  exact (repeats_const A k x 0).symm.le.trans (repeats_mono h A k x)

lemma repeats_sub (A : Hessian n) (k : ℕ) (f g : Point n → ℝ) (x : Point n) :
    repeats A k (fun y => f y - g y) x = repeats A k f x - repeats A k g x := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    have he : epoch A (fun y => f y - g y) = fun z => epoch A f z - epoch A g z := by
      ext
      simp only [epoch, av, expect_sub_distrib]
    rw [repeats, he, ih, repeats, repeats]

lemma repeats_sum {ι : Type} (S : Finset ι) (A : Hessian n) (k : ℕ)
    (f : Point n → ι → ℝ) (x : Point n) :
    repeats A k (fun y => ∑ i ∈ S, f y i) x = ∑ i ∈ S, repeats A k (fun y => f y i) x := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    have he : epoch A (fun y => ∑ i ∈ S, f y i) =
        fun z => ∑ i ∈ S, epoch A (fun y => f y i) z := by
      ext
      simp only [epoch, av, expect_sum_comm]
    simp only [repeats, he]
    exact ih (fun z i => epoch A (fun y => f y i) z)

lemma repeats_right (A : Hessian n) (k : ℕ) (c : ℝ) (f : Point n → ℝ) (x : Point n) :
    repeats A k (fun y => f y * c) x = repeats A k f x * c := by
  simp_rw [mul_comm _ c]
  exact repeats_mul _ _ _ _ _

lemma repeats_epoch (A : Hessian n) (k : ℕ) (f : Point n → Point n → ℝ) (x y : Point n) :
    repeats A k (fun v => epoch A (f v) y) x =
      epoch A (fun w => repeats A k (fun v => f v w) x) y := by
  simp only [epoch, av, expect_eq_sum_div_card, div_eq_mul_inv, repeats_right, repeats_sum]

lemma Model.adjoint (h : Model A s) (x y : Point n) (l : List (Fin n)) :
    sweep A x l ⬝ᵥ A.mulVec y = x ⬝ᵥ A.mulVec (sweep A y l.reverse) := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    rw [sweep, List.reverse_cons, sweep_append, sweep, sweep, ← ih]
    rw [move, move, sub_dotProduct, mulVec_sub, dotProduct_sub, swap_dot h.symm _ (pulse i _)]
    simp only [pulse, single_dotProduct, mul_comm]

lemma Model.reversal (h : Model A s) (x y : Point n) :
    epoch A (fun v => (v ⬝ᵥ A.mulVec y)^2) x =
      epoch A (fun w => (x ⬝ᵥ A.mulVec w)^2) y := by
  simp only [epoch, h.adjoint]
  exact av_reverse univ (fun l => (x ⬝ᵥ A.mulVec (sweep A y l))^2)

lemma Model.merge (h : Model A s) (x y : Point n) (k l : ℕ) :
    repeats A k (fun v => repeats A l (fun w => (v ⬝ᵥ A.mulVec w)^2) y) x =
      repeats A (k+l) (fun w => (x ⬝ᵥ A.mulVec w)^2) y := by
  induction k generalizing l with
  | zero => simp [repeats]
  | succ k ih =>
    rw [repeats, show k+1+l = k+(l+1) by omega, ← ih (l+1)]
    congr 1
    ext z
    rw [repeats, ← repeats_epoch A l (fun w v => (v ⬝ᵥ A.mulVec w)^2) y z]
    simp_rw [h.reversal]

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

def feat (d : Spectrum (gram A s)) (x : Point n) (i : Fin n) : ℝ :=
  √(s + d.v i) * d.U.mulVec x i

def pair (d : Spectrum (gram A s)) (x : Point n) (i : Fin n × Fin n) :=
  feat d x i.1 * feat d x i.2

lemma Model.dot_feat (h : Model A s) (d : Spectrum (gram A s)) (x y : Point n) :
    x ⬝ᵥ A.mulVec y = ∑ i, feat d x i * feat d y i := by
  have he : A.mulVec y = (gram A s).mulVec y + s • y := by
    ext i
    simp [gram_apply]
  rw [he, ← d.parseval, dotProduct, mulVec_add, mulVec_smul]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d.act, feat]
  have hh := Real.sq_sqrt (add_nonneg h.pos.le (d.pos i))
  linear_combination -d.U.mulVec x i * d.U.mulVec y i * hh

lemma Model.dot_pair (h : Model A s) (d : Spectrum (gram A s)) (x y : Point n) :
    (x ⬝ᵥ A.mulVec y)^2 = ∑ i, pair d x i * pair d y i := by
  rw [h.dot_feat d, sq, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold pair
  dsimp
  ring

def corr (A : Hessian n) (x : Point n) (k : ℕ) :=
  repeats A (k+k) (fun y => (x ⬝ᵥ A.mulVec y)^2) x

def moments (d : Spectrum (gram A s)) (x : Point n) (k : ℕ) (i : Fin n × Fin n) :=
  repeats A k (fun y => pair d y i) x

lemma Model.moments_dot (h : Model A s) (d : Spectrum (gram A s)) (x : Point n)
    (k l : ℕ) :
    repeats A (k+l) (fun y => (x ⬝ᵥ A.mulVec y)^2) x =
      ∑ i, moments d x k i * moments d x l i := by
  rw [← h.merge]
  simp only [h.dot_pair d, repeats_sum, repeats_mul, repeats_right, moments]

lemma Model.corr_eq (h : Model A s) (d : Spectrum (gram A s)) (x : Point n) (k : ℕ) :
    corr A x k = ∑ i, (moments d x k i)^2 := by
  rw [corr, h.moments_dot d]
  simp only [sq]

lemma Model.corr_convex (h : Model A s) (x : Point n) (k : ℕ) :
    (corr A x (k+1))^2 ≤ corr A x k * corr A x (k+2) := by
  obtain ⟨d⟩ := spectrum_exists (B := gram A s) h.psd
  have he : corr A x (k+1) = ∑ i, moments d x k i * moments d x (k+2) i := by
    rw [corr, show k+1+(k+1) = k+(k+2) by omega, h.moments_dot d]
  rw [he, h.corr_eq d, h.corr_eq d]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma Model.corr_bounds (h : Model A s) (x : Point n) (k : ℕ) :
    (repeats A k (quad A) x)^2 ≤ n * corr A x k ∧
      corr A x k ≤ (repeats A k (quad A) x)^2 := by
  obtain ⟨d⟩ := spectrum_exists (B := gram A s) h.psd
  constructor
  · have he : repeats A k (quad A) x = ∑ i, moments d x k (i,i) := by
      unfold quad
      simp only [h.dot_feat d, repeats_sum, moments, pair]
    rw [he, h.corr_eq d, Fintype.sum_prod_type]
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ))
      (fun i => moments d x k (i,i))
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity))
    exact single_le_sum (f := fun j => moments d x k (i,j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  · have he (v w : Point n) : (v ⬝ᵥ A.mulVec w)^2 ≤ quad A v * quad A w := by
      rw [quad, quad, h.dot_feat d, h.dot_feat d, h.dot_feat d]
      simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ (feat d v) (feat d w)
    rw [corr, ← h.merge]
    have hh := repeats_mono (fun v => repeats_mono (he v) A k x) A k x
    simp only [repeats_mul, repeats_right] at hh
    simpa only [sq] using hh

end LongTails.Proofs.Rpcd

end

noncomputable section

open Filter Real
open scoped Topology

namespace LongTails.Proofs.Rpcd

def rootAt (u : ℕ → ℝ) (k : ℕ) := (u k) ^ (1 / (k:ℝ))

lemma power_adjacent {u : ℕ → ℝ} (hz : u 0 = 1) (hu : ∀ i, 0 ≤ u i)
    (hc : ∀ i, (u (i+1))^2 ≤ u i * u (i+2)) (k : ℕ) :
    u k ^ (k+1) ≤ u (k+1) ^ k := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rcases (hu (k+1)).eq_or_lt with h|h
    · rw [← h, zero_pow (by omega : k+1+1 ≠ 0)]
      exact pow_nonneg (hu _) _
    apply le_of_mul_le_mul_left _ (pow_pos h k)
    rw [← pow_add, show k+(k+1+1) = 2*(k+1) by omega, pow_mul]
    apply (pow_le_pow_left₀ (sq_nonneg _) (hc k) (k+1)).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right ih (pow_nonneg (hu _) _)

lemma root_adjacent {u : ℕ → ℝ} (hz : u 0 = 1) (hu : ∀ i, 0 ≤ u i)
    (hc : ∀ i, (u (i+1))^2 ≤ u i * u (i+2)) {k : ℕ} (hk : k ≠ 0) :
    rootAt u k ≤ rootAt u (k+1) := by
  have he := rpow_le_rpow (pow_nonneg (hu _) _) (power_adjacent hz hu hc k)
    (by positivity : 0 ≤ 1 / ((k:ℝ) * (↑(k+1:ℕ) : ℝ)))
  rw [← rpow_natCast_mul (hu _), ← rpow_natCast_mul (hu _),
    show (↑(k+1:ℕ) : ℝ) * (1 / ((k:ℝ) * (↑(k+1:ℕ) : ℝ))) = 1/(k:ℝ) by field_simp,
    show (k:ℝ) * (1 / ((k:ℝ) * (↑(k+1:ℕ) : ℝ))) = 1/(↑(k+1:ℕ) : ℝ) by field_simp] at he
  exact he

lemma root_exists {u : ℕ → ℝ} (hz : u 0 = 1) (hu : ∀ i, 0 ≤ u i)
    (hc : ∀ i, (u (i+1))^2 ≤ u i * u (i+2)) (hb : ∀ i, u i ≤ 1) :
    ∃ r : ℝ, Tendsto (rootAt u) atTop (𝓝 r) := by
  have hm : Monotone (fun k => rootAt u (k+1)) :=
    monotone_nat_of_le_succ (fun k => root_adjacent hz hu hc (Nat.succ_ne_zero k))
  have ha : BddAbove (Set.range fun k => rootAt u (k+1)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact rpow_le_one (hu _) (hb _) (by positivity)
  exact ⟨_, (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciSup hm ha)⟩

lemma root_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ => c ^ (1 / (k:ℝ))) atTop (𝓝 1) := by
  simpa only [Real.rpow_zero] using
    (tendsto_const_nhds (x := c)).rpow tendsto_one_div_atTop_nhds_zero_nat (.inl hc.ne')

lemma root_scale {u : ℕ → ℝ} {r c : ℝ} (hu : ∀ i, 0 ≤ u i)
    (ht : Tendsto (rootAt u) atTop (𝓝 r)) (hc : 0 < c) :
    Tendsto (rootAt (fun k => c * u k)) atTop (𝓝 r) := by
  have he : rootAt (fun k => c * u k) = fun k : ℕ => c ^ (1 / (k:ℝ)) * rootAt u k :=
    funext fun k => Real.mul_rpow hc.le (hu k)
  rw [he]
  simpa only [one_mul] using (root_const hc).mul ht

lemma root_compare {u v : ℕ → ℝ} {r c d : ℝ} (hu : ∀ i, 0 ≤ u i)
    (ht : Tendsto (rootAt u) atTop (𝓝 r)) (hc : 0 < c) (hd : 0 < d)
    (hl : ∀ i, c * u i ≤ v i) (hh : ∀ i, v i ≤ d * u i) :
    Tendsto (rootAt v) atTop (𝓝 r) :=
  (root_scale hu ht hc).squeeze' (root_scale hu ht hd)
    (Eventually.of_forall fun i => rpow_le_rpow (mul_nonneg hc.le (hu i)) (hl i) (by positivity))
    (Eventually.of_forall fun i => rpow_le_rpow
      ((mul_nonneg hc.le (hu i)).trans (hl i)) (hh i) (by positivity))

lemma root_sq {u : ℕ → ℝ} {r : ℝ} (hu : ∀ i, 0 ≤ u i)
    (ht : Tendsto (rootAt (fun k => u k ^ 2)) atTop (𝓝 r)) :
    Tendsto (rootAt u) atTop (𝓝 (√r)) := by
  have he (k : ℕ) : √(rootAt (fun i => u i ^ 2) k) = rootAt u k := by
    unfold rootAt
    rw [← rpow_natCast_mul (hu _), mul_comm, rpow_mul_natCast (hu _),
      Real.sqrt_sq (rpow_nonneg (hu _) _)]
  simpa only [he] using ht.sqrt

lemma root_cap {u : ℕ → ℝ} {r q c : ℝ} (hu : ∀ i, 0 ≤ u i)
    (ht : Tendsto (rootAt u) atTop (𝓝 r)) (hq : 0 ≤ q) (hc : 0 < c)
    (hh : ∀ᶠ i in atTop, u i ≤ c*q^i) : r ≤ q := by
  have hm : Tendsto (rootAt fun i => q ^ i) atTop (𝓝 q) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    unfold rootAt
    rw [← rpow_natCast_mul hq, mul_one_div, div_self (by positivity), Real.rpow_one]
  apply le_of_tendsto_of_tendsto ht (root_scale (fun i => pow_nonneg hq i) hm hc)
  filter_upwards [hh] with k hk
  exact rpow_le_rpow (hu k) hk (by positivity)

def miss (n : ℕ) := (1-1/(n:ℝ))^n

lemma tangent_pow (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) (n : ℕ) :
    x^(n+1) + (↑(n+1:ℕ) : ℝ) * x^n * (y-x) ≤ y^(n+1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have ht := mul_le_mul_of_nonneg_right ih (hx.trans hy)
    push_cast at *
    rw [pow_succ y (k+1)]
    rw [pow_succ x (k+1), pow_succ x]
    rw [pow_succ x] at ht
    linarith only [ht, mul_nonneg (show 0 ≤ ((k:ℝ)+1)*x^k by positivity) (sq_nonneg (y-x))]

lemma miss_mono {n : ℕ} (hn : 1 ≤ n) : miss n ≤ miss (n+1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  let x := 1-1/(n:ℝ)
  let y := 1-1/(↑(n+1:ℕ) : ℝ)
  have hx : 0 ≤ x := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hn' |>.trans
    (by norm_num))
  have hy : x ≤ y := sub_le_sub_left (one_div_le_one_div_of_le hp (by simp)) _
  apply le_trans _ (tangent_pow x y hx hy n)
  change x^n ≤ _
  rw [pow_succ]
  have he : x + (↑(n+1:ℕ) : ℝ)*(y-x) = 1 := by
    unfold x y
    push_cast
    field_simp
    ring
  linarith [congrArg (fun z => x^n*z) he]

lemma miss_large {n : ℕ} (h : 7 ≤ n) : 1/3+1/1000 ≤ miss n := by
  induction n, h using Nat.le_induction with
  | base => norm_num [miss]
  | succ k hk ih => exact ih.trans (miss_mono (by omega))

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real Filter LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators Topology

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

lemma sq_strict {x : Point n} (hx : x ≠ 0) : 0 < squaredDistance x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (show x i ≠ 0 from hi))
    (single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

lemma Model.energy_nonneg (h : Model A s) (x : Point n) : 0 ≤ quad A x :=
  (mul_nonneg h.pos.le (sq_pos x)).trans (h.energy x)

lemma Model.corr_limit (h : Model A s) (x : Point n) (hx : x ≠ 0) :
    ∃ r : ℝ, Tendsto (rootAt (corr A x)) atTop (𝓝 r) := by
  let c := corr A x 0
  have he : c = (quad A x)^2 := rfl
  have hp := lt_of_lt_of_le (mul_pos h.pos (sq_strict hx)) (h.energy x)
  have hc : 0 < c := by rw [he]; positivity
  have hn (k : ℕ) : 0 ≤ corr A x k :=
    repeats_pos (fun _ => sq_nonneg _) _ _ _
  let u := fun k => corr A x k / c
  have ha (k : ℕ) : 0 ≤ u k := div_nonneg (hn k) hc.le
  have hz : u 0 = 1 := div_self hc.ne'
  have hv (k : ℕ) : u (k+1)^2 ≤ u k * u (k+2) := by
    unfold u
    rw [div_pow, div_mul_div_comm, ← sq c]
    exact div_le_div_of_nonneg_right (h.corr_convex _ _) (sq_nonneg _)
  have hb (k : ℕ) : u k ≤ 1 := by
    apply (div_le_one hc).mpr
    rw [he]
    apply (h.corr_bounds x k).2.trans
    have hh := propagate (A := A) (f := quad A) (q := 1) zero_le_one
      (by simpa using h.epoch_energy) k x
    exact pow_le_pow_left₀ (repeats_pos h.energy_nonneg _ _ _) (by simpa using hh) _
  obtain ⟨r,hr⟩ := root_exists hz ha hv hb
  have hw : (fun k => c * u k) = corr A x := funext fun _ => mul_div_cancel₀ _ hc.ne'
  exact ⟨r, by simpa only [hw] using root_scale ha hr hc⟩

lemma Model.true_limit [NeZero n] (h : Model A s) (x : Point n) (hx : x ≠ 0) :
    ∃ r : ℝ, Tendsto (rootAt fun k => repeats A k squaredDistance x / squaredDistance x)
      atTop (𝓝 r) := by
  let U := s+n*(1-s)
  have hp : 0 < U := add_pos_of_pos_of_nonneg h.pos
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le))
  obtain ⟨r,hr⟩ := h.corr_limit x hx
  have hq (k) : 0 ≤ repeats A k (quad A) x := repeats_pos h.energy_nonneg _ _ _
  have hn (k) : 0 ≤ corr A x k := repeats_pos (fun _ => sq_nonneg _) _ _ _
  have he := root_compare (v := fun k => (repeats A k (quad A) x)^2) hn hr
    zero_lt_one (show 0 < (n:ℝ) by exact_mod_cast NeZero.pos n)
    (fun k => by simpa using (h.corr_bounds x k).2) (fun k => (h.corr_bounds x k).1)
  have hh (k) : 0 ≤ repeats A k squaredDistance x := repeats_pos sq_pos _ _ _
  have hl (k) : U⁻¹ * repeats A k (quad A) x ≤ repeats A k squaredDistance x := by
    rw [inv_mul_le_iff₀ hp, ← repeats_mul]
    exact repeats_mono h.cap _ _ _
  have hu (k) : repeats A k squaredDistance x ≤ s⁻¹ * repeats A k (quad A) x := by
    rw [le_inv_mul_iff₀ h.pos, ← repeats_mul]
    exact repeats_mono h.energy _ _ _
  have hm := root_compare hq (root_sq hq he) (inv_pos.mpr hp) (inv_pos.mpr h.pos) hl hu
  refine ⟨√r, ?_⟩
  simpa only [← div_eq_inv_mul] using root_scale hh hm (inv_pos.mpr (sq_strict hx))

lemma Model.high_limit [NeZero n] (h : Model A s) (hs : 9/10 ≤ s)
    (x : Point n) (hx : x ≠ 0) :
    ∃ r : ℝ, r ≤ miss n ∧
      Tendsto (rootAt fun k => repeats A k squaredDistance x / squaredDistance x)
        atTop (𝓝 r) := by
  obtain ⟨r, hr⟩ := h.true_limit x hx
  refine ⟨r, ?_, hr⟩
  have hn := NeZero.pos n
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := sq_strict hx
  have hy (k : ℕ) : 0 ≤ repeats A k squaredDistance x / squaredDistance x :=
    div_nonneg (repeats_pos sq_pos _ _ _) hp.le
  let d := ((n:ℝ)-1)*(1-s)
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr h.le)
  by_cases hv : n ≤ 6 ∨ s = 1
  · have hh : d ≤ ((n:ℝ)-1)/10 := by
      unfold d
      nlinarith
    have hu : d ≤ 1/2 := by
      rcases hv with h6|h1
      · linarith [show (n:ℝ) ≤ 6 by exact_mod_cast h6]
      · simp [d, h1]
    have hb : d^2 ≤ 1/4 := by nlinarith
    have ht : 0 < 1-d^2 := by linarith
    have hw : r ≤ d^2/(1-d^2) := by
      apply root_cap hy hr (by positivity) zero_lt_one
      refine Eventually.of_forall fun k => ?_
      rw [one_mul, div_le_iff₀ hp]
      exact h.near_bound rfl hb k x
    apply hw.trans
    have hf : d^2/(1-d^2) ≤ 1/3 := by rw [div_le_iff₀ ht]; linarith
    by_cases h6 : n ≤ 6
    · interval_cases n <;> rw [div_le_iff₀ ht] <;> norm_num [miss] at * <;> nlinarith
    · linarith [miss_large (show 7 ≤ n by omega)]
  · push Not at hv
    have hl := lt_of_le_of_ne h.le hv.2
    have hq := factor_mem (sub_nonneg.mpr h.le) (by linarith)
    refine le_trans ?_ (hq.2.trans (miss_large hv.1))
    have hq' := hq.1
    let C := 1+10*n*(1-s)^2
    apply root_cap hy hr hq'.le (show 0 < C / (factor (1-s))^2 by unfold C; positivity)
    filter_upwards [eventually_ge_atTop 2] with k hk
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pow_add, show C / (factor (1-s))^2 * (factor (1-s)^j * factor (1-s)^2) =
      factor (1-s)^j * C by field_simp, div_le_iff₀ hp]
    exact h.sweep_bound hs hl j x

end LongTails.Proofs.Rpcd

end
