import LongTails.Proofs.GaussNewton.ConvexChebyshev
import LongTails.Proofs.GaussNewton.LowerSpan
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace GaussNewton.Chebyshev

open Polynomial Polynomial.Chebyshev Real Finset Submodule
open scoped InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι]

abbrev Vec (ι : Type*) := EuclideanSpace ℝ ι

def diag (d : ι → ℝ) (x : Vec ι) : Vec ι := WithLp.toLp 2 (fun i ↦ d i*x i)

def quad (d : ι → ℝ) (b x : Vec ι) : ℝ := (∑ i, d i*(x i-b i)^2)/2

def grad (d : ι → ℝ) (b x : Vec ι) : Vec ι := diag d (x-b)

def krylov (d : ι → ℝ) (b : Vec ι) (k : ℕ) : Submodule ℝ (Vec ι) where
  carrier := {x | ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 0 ∧ ∀ i, x i = p.eval (d i)*b i}
  zero_mem' := ⟨0, by simp, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨p,hp,hp0,hx⟩ ⟨q,hq,hq0,hy⟩
    refine ⟨p+q, (natDegree_add_le _ _).trans (max_le hp hq), by simp [hp0,hq0], ?_⟩
    intro i
    simp [PiLp.add_apply, hx,hy,add_mul]
  smul_mem' := by
    rintro t x ⟨p,hp,hp0,hx⟩
    refine ⟨C t*p, (natDegree_C_mul_le _ _).trans hp, by simp [hp0], ?_⟩
    intro i
    simp [PiLp.smul_apply,hx,mul_assoc]

omit [Fintype ι] in
theorem krylov_mono (d : ι → ℝ) (b : Vec ι) : Monotone (krylov d b) := by
  rintro i j hij v ⟨p,hp,hv,h⟩
  exact ⟨p,hp.trans hij,hv,h⟩

omit [Fintype ι] in
theorem gradient_in_krylov {d : ι → ℝ} {b x : Vec ι} {k : ℕ} (hx : x ∈ krylov d b k) :
    grad d b x ∈ krylov d b (k+1) := by
  obtain ⟨p,hp,hp0,hx⟩ := hx
  refine ⟨X*(p-1), ?_, by simp, ?_⟩
  · have hd : (p-1).natDegree ≤ k := (natDegree_sub_le _ _).trans (max_le hp (by simp))
    exact natDegree_mul_le.trans (by simp; omega)
  · intro i
    simp [grad,diag,PiLp.sub_apply,hx]
    ring

omit [Fintype ι] in
theorem all_queries_in_krylov (d : ι → ℝ) (b : Vec ι) (x : ℕ → Vec ι)
    (hx : ∀ i, x i ∈ Lower.seen (fun j (u : ℝ) ↦ u • grad d b (x j)) i) (k : ℕ) :
    Lower.seen (fun j (u : ℝ) ↦ u • grad d b (x j)) k ≤ krylov d b k :=
  Lower.one_coordinate _ (krylov_mono d b) _ _ hx
    (fun i hi u ↦ (krylov d b (i+1)).smul_mem u (gradient_in_krylov hi)) k

theorem quadratic_expansion (d : ι → ℝ) (b x y : Vec ι) :
    quad d b y = quad d b x + ⟪grad d b x, y-x⟫_ℝ + (∑ i, d i*(y i-x i)^2)/2 := by
  simp only [quad,grad,diag,PiLp.inner_apply,Real.inner_apply,PiLp.sub_apply]
  rw [sum_div, sum_div, sum_div, ←sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by ring

theorem quad_minorant {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (b x y : Vec ι) :
    quad d b x + ⟪grad d b x, y-x⟫_ℝ ≤ quad d b y := by
  rw [quadratic_expansion d b x y]
  exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun i _ ↦
    mul_nonneg (hd i) (sq_nonneg _)) (by norm_num))

theorem gradient_lipschitz {d : ι → ℝ} {L : ℝ} (hd : ∀ i, |d i| ≤ L) (hL : 0 ≤ L)
    (b x y : Vec ι) : ‖grad d b x-grad d b y‖ ≤ L*‖x-y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
  apply sum_le_sum
  intro i _
  have hh := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  simp only [sq_abs] at hh
  simp [grad,diag,PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (x i-y i))]

theorem quadratic_derivative (d : ι → ℝ) (b x : Vec ι) :
    HasFDerivAt (quad d b) (innerSL ℝ (grad d b x)) x := by
  have hterm (i : ι) := ((((EuclideanSpace.proj i (𝕜 := ℝ)).hasFDerivAt (x := x)).sub_const (b i)).pow 2).const_mul (d i)
  have h := (HasFDerivAt.fun_sum fun i (_ : i ∈ (univ : Finset ι)) ↦ hterm i).mul_const (2:ℝ)⁻¹
  convert! h using 1
  · ext v
    simp [PiLp.inner_apply,grad,diag,PiLp.sub_apply,EuclideanSpace.proj]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring

theorem quadratic_residual {d : ι → ℝ} {b x : Vec ι} {k : ℕ} (hx : x ∈ krylov d b k) :
    ∃ p : ℝ[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      quad d b x = (∑ i, d i*(p.eval (d i))^2*(b i)^2)/2 := by
  obtain ⟨t,ht,h0,hx⟩ := hx
  refine ⟨1-t, (natDegree_sub_le _ _).trans (max_le (by simp) ht), by simp [h0], ?_⟩
  unfold quad
  congr 1
  apply sum_congr rfl
  intro i _
  rw [hx]
  simp
  ring

theorem ellipsoid_sharp {a δ γ : ℝ} {d : ι → ℝ} (_ha : 0 < a) (hδ : 0 < δ)
    (hγ : 0 < γ) (hg : γ^2 = 2*a*δ) (hd : ∀ i, a ≤ d i) (b x : Vec ι) :
    γ*Metric.infDist x {z | quad d b z ≤ δ} ≤ max (quad d b x-δ) 0 := by
  by_cases hx : quad d b x ≤ δ
  · rw [Metric.infDist_zero_of_mem (show x ∈ {z | quad d b z ≤ δ} from hx),mul_zero]
    exact le_max_right _ _
  have hq : 0 < quad d b x := hδ.trans (lt_of_not_ge hx)
  let s := sqrt (quad d b x)
  let r := sqrt δ
  have hr : 0 < r := sqrt_pos.mpr hδ
  have hs : 0 < s := sqrt_pos.mpr hq
  have hr2 : r^2 = δ := sq_sqrt hδ.le
  have hs2 : s^2 = quad d b x := sq_sqrt hq.le
  have hrs : r ≤ s := sqrt_le_sqrt (le_of_not_ge hx)
  let t := r/s
  have ht : 0 ≤ t := div_nonneg hr.le hs.le
  have ht1 : t ≤ 1 := (div_le_one hs).2 hrs
  let z := b + t • (x-b)
  have hz : z ∈ {u | quad d b u ≤ δ} := by
    have e (i : ι) : z i-b i = t*(x i-b i) := by simp [z,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply]
    have hval : quad d b z = t^2 * quad d b x := by
      unfold quad
      simp_rw [e,mul_pow]
      rw [←mul_div_assoc,mul_sum]
      congr 1
      exact sum_congr rfl fun i _ ↦ by ring
    change quad d b z ≤ δ
    rw [hval,←hs2,←hr2]
    dsimp [t]
    field_simp
    exact le_rfl
  have hnorm : a*‖x-b‖^2 ≤ 2*quad d b x := by
    rw [EuclideanSpace.norm_sq_eq, mul_sum,quad]
    ring_nf
    apply sum_le_sum
    intro i _
    simp [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (x i-b i))]
  have hn : γ*‖x-b‖ ≤ 2*r*s := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hg]
    nlinarith only [mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 2*δ by positivity),
      show (2*r*s)^2 = 4*δ*quad d b x by rw [mul_pow, mul_pow,hr2,hs2]; ring]
  have hdist := Metric.infDist_le_dist_of_mem (x := x) hz
  have he : x-z = (1-t) • (x-b) := by dsimp [z]; module
  rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht1)] at hdist
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hx))]
  apply (mul_le_mul_of_nonneg_left hdist hγ.le).trans
  calc
    _ = (1-t)*(γ*‖x-b‖) := by ring
    _ ≤ (1-t)*(2*r*s) := mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr ht1)
    _ = 2*r*(s-r) := by dsimp [t]; field_simp
    _ ≤ quad d b x-δ := by nlinarith only [hs2,hr2,sq_nonneg (s-r)]

theorem spectralWeight_pos {k i : ℕ} (hi : i ∈ range (k+1)) {c d : ℝ} (hc : 1 < c)
    (hd : 0 < d) : 0 < spectralWeight k i c d := by
  have hK : 0 < ∏ j ∈ range (k+1), eigenvalue k j c d :=
    prod_pos fun j _ ↦ mul_pos hd (sub_pos.mpr (node_mem_Icc.2.trans_lt hc))
  have h := basis_sign (mem_range_succ_iff.mp hi) hc
  have hw : 0 < w k i c := abs_pos.mpr (right_ne_zero_of_mul h.ne')
  rw [weight_affine hi hc hd] at hw
  exact pos_of_mul_pos_right hw hK.le

def center (n k : ℕ) (c d σ : ℝ) : Vec (Fin n) := WithLp.toLp 2 fun i ↦
  if i.val < k+1 then sqrt (2*σ*spectralWeight k i.val c d/eigenvalue k i.val c d) else 0

private theorem center_terms {n k : ℕ} (hk : k+1 ≤ n) {c d σ : ℝ}
    (hc : 1 < c) (hd : 0 < d) (hσ : 0 ≤ σ) (g : ℕ → ℝ) :
    (∑ i : Fin n, eigenvalue k i.val c d * g i.val * (center n k c d σ i)^2)/2 =
      σ * ∑ i ∈ range (k+1), spectralWeight k i c d * g i := by
  let e (i : ℕ) := eigenvalue k i c d
  let w' (i : ℕ) := spectralWeight k i c d
  have he (j : ℕ) : 0 < e j := mul_pos hd (sub_pos.mpr (node_mem_Icc.2.trans_lt hc))
  let T (i : ℕ) := if i < k+1 then e i * g i * (sqrt (2*σ*w' i/e i))^2 else 0
  have hsum : ∑ i : Fin n, eigenvalue k i.val c d * g i.val * (center n k c d σ i)^2 =
      ∑ i ∈ range n, T i := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    by_cases h : i.val < k+1 <;> simp [T,center,e,w']
  have hrest : ∑ i ∈ range (k+1), T i = ∑ i ∈ range n, T i :=
    sum_subset (range_mono hk) fun i _ hi ↦ by simp only [T, ite_eq_right (mem_range.mpr.mt hi)]
  rw [hsum,←hrest,mul_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have hp := spectralWeight_pos hi hc hd
  dsimp [T]
  rw [ite_eq_left (mem_range.mp hi), sq_sqrt (show 0 ≤ 2*σ*w' i/e i by
    dsimp [w',e]; positivity [he i,hp])]
  change _ = σ * (w' i*g i)
  field_simp [(he i).ne']

theorem ellipsoid_residual {n k : ℕ} (hk : k+1 ≤ n) {c d σ : ℝ}
    (hc : 1 < c) (hd : 0 < d) (hσ : 0 ≤ σ) (x : Vec (Fin n))
    (hx : x ∈ krylov (fun i : Fin n ↦ eigenvalue k i.val c d) (center n k c d σ) k) :
    let D := fun i : Fin n ↦ eigenvalue k i.val c d
    let b := center n k c d σ
    quad D b 0/((T ℝ k).eval c)^2 ≤ quad D b x := by
  obtain ⟨p,hp,hp0,hpval⟩ := quadratic_residual hx
  rw [center_terms hk hc hd hσ (fun i ↦ (p.eval (eigenvalue k i c d))^2)] at hpval
  have h0 := center_terms hk hc hd hσ (fun _ ↦ 1)
  simp only [mul_one] at h0
  have hq0 : quad (fun i : Fin n ↦ eigenvalue k i.val c d) (center n k c d σ) 0 =
      σ * ∑ i ∈ range (k+1), spectralWeight k i c d := by simpa [quad] using h0
  dsimp only
  rw [hq0,hpval,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (spectral_minimum hc hd p hp hp0) hσ

theorem sharp_lower_bound {L γ Δ : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hΔ : 0 < Δ)
    (size : 6*γ^2 ≤ L*Δ) (n : ℕ)
    (dim : ⌊sqrt (L*Δ/(6*γ^2))⌋₊+1 ≤ n) :
    let k := ⌊sqrt (L*Δ/(6*γ^2))⌋₊
    ∃ (d : Fin n → ℝ) (b : Vec (Fin n)) (δ : ℝ),
      let F := fun x ↦ quad d b x-δ
      let f := fun x ↦ max (F x) 0
      0 < δ ∧ (∀ i, 0 < d i ∧ d i ≤ L) ∧
      (∀ x, HasFDerivAt F (innerSL ℝ (grad d b x)) x) ∧
      (∀ x y, ‖grad d b x-grad d b y‖ ≤ L*‖x-y‖) ∧
      (∀ x y, F x+⟪grad d b x,y-x⟫_ℝ ≤ F y) ∧
      (∀ x y, max (F x+⟪grad d b x,y-x⟫_ℝ) 0 ≤ f y) ∧
      f b = 0 ∧ f 0 = Δ ∧
      (∀ x, γ*Metric.infDist x {z | f z = 0} ≤ f x) ∧
      (∀ (x : ℕ → Vec (Fin n)), (∀ i, x i ∈ Lower.seen (fun j (u : ℝ) ↦ u • grad d b (x j)) i) →
        ∀ v ∈ Lower.seen (fun j (u : ℝ) ↦ u • grad d b (x j)) k, 11/75*Δ ≤ f v) := by
  let κ := 2*L*Δ/(3*γ^2)
  let k := ⌊sqrt (L*Δ/(6*γ^2))⌋₊
  let δ := Δ/3
  let a := L/κ
  let c := (κ+1)/(κ-1)
  let d := (L-a)/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hκ : 4 ≤ κ := by dsimp [κ]; apply (le_div_iff₀ (by positivity)).2; linarith
  have hκp : 0 < κ := by linarith
  have hden : 0 < κ-1 := by linarith
  have ha : 0 < a := div_pos hL hκp
  have haL : a < L := by dsimp [a]; rw [div_lt_iff₀ hκp]; nlinarith [mul_pos hL hden]
  have hd : 0 < d := by dsimp [d]; linarith
  have hc : 1 < c := by dsimp [c]; rw [lt_div_iff₀ hden]; linarith
  have he₁ : d*(c-1) = a := by dsimp [d,c,a]; field_simp; ring
  have he₂ : d*(c+1) = L := by dsimp [d,c,a]; field_simp; ring
  have hspec (i : ℕ) : a ≤ eigenvalue k i c d ∧ eigenvalue k i c d ≤ L := by
    dsimp [eigenvalue]
    exact ⟨he₁ ▸ mul_le_mul_of_nonneg_left (sub_le_sub_left node_mem_Icc.2 _) hd.le,
      he₂ ▸ mul_le_mul_of_nonneg_left (by linarith [node_mem_Icc (n := k) (i := i) |>.1]) hd.le⟩
  have hag : γ^2 = 2*a*δ := by dsimp [a,κ,δ]; field_simp
  let W := ∑ i ∈ range (k+1), spectralWeight k i c d
  have hW : 0 < W := sum_pos (fun i hi ↦ spectralWeight_pos hi hc hd) (by simp)
  let σ := 4*δ/W
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let D := fun i : Fin n ↦ eigenvalue k i.val c d
  let b := center n k c d σ
  have hq0 : quad D b 0 = 4*δ := by
    have hh := center_terms dim hc hd hσ.le (fun _ ↦ 1)
    have hs : σ*W = 4*δ := by dsimp [σ]; field_simp
    apply Eq.trans _ hs
    simpa [D,b,quad,k,W] using hh
  have hk1 : 1 ≤ k := by
    apply (Nat.le_floor_iff' (by decide)).2
    norm_num
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hk2 : (k:ℝ) ≤ sqrt κ/2 := by
    have h := Nat.floor_le (sqrt_nonneg (L*Δ/(6*γ^2)))
    apply h.trans
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [div_pow, sq_sqrt (by positivity),sq_sqrt hκp.le]
    dsimp [κ]
    field_simp
    norm_num
  have hT := chebyshev_five_thirds hk1 hκ hk2
  change (T ℝ k).eval c ≤ 5/3 at hT
  have hTpos : 0 < (T ℝ k).eval c := zero_lt_one.trans_le (one_le_eval_T_real _ hc.le)
  refine ⟨D,b,δ,hδ,fun i ↦ ⟨ha.trans_le (hspec i).1,(hspec i).2⟩,
    fun x ↦ (quadratic_derivative D b x).sub_const _, fun x y ↦
    gradient_lipschitz (fun i ↦ by simpa [D,abs_of_nonneg (ha.le.trans (hspec i).1)] using
      (hspec i).2) hL.le b x y,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    linarith [quad_minorant (d := D) (fun i ↦ ha.le.trans (hspec i).1) b x y]
  · intro x y
    apply max_le_max _ le_rfl
    linarith [quad_minorant (d := D) (fun i ↦ ha.le.trans (hspec i).1) b x y]
  · simp [quad,hδ.le]
  · change max (quad D b 0 - δ) 0 = Δ
    rw [hq0, max_eq_left (by linarith)]
    dsimp [δ]
    ring
  · intro x
    have heq : {z | max (quad D b z-δ) 0 = 0} = {z | quad D b z ≤ δ} := by
      ext z
      simp
    rw [heq]
    exact ellipsoid_sharp (d := D) ha hδ hγ hag (fun i ↦ (hspec i).1) b x
  · intro x hx v hv
    have hq := ellipsoid_residual dim hc hd hσ.le v (all_queries_in_krylov D b x hx k hv)
    change quad D b 0/((T ℝ k).eval c)^2 ≤ quad D b v at hq
    rw [hq0] at hq
    have hlow : 36/25*δ ≤ quad D b v := by
      apply le_trans _ hq
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTpos.le hT 2) hδ.le]
    apply le_trans _ (le_max_left _ _)
    dsimp [δ] at hlow ⊢
    linarith

theorem sharp_lower_budget {E U : Type*} [AddCommGroup E] [Module ℝ E] (rows : ℕ → U → E)
    {f : E → ℝ} {L γ Δ : ℝ} (hΔ : 0 < Δ) {j : ℕ} {x : E}
    (lower : ∀ v ∈ Lower.seen rows ⌊sqrt (L*Δ/(6*γ^2))⌋₊, 11/75*Δ ≤ f v)
    (mem : x ∈ Lower.seen rows j) (hit : f x ≤ Δ/7) : sqrt (L*Δ/(6*γ^2)) < (j : ℝ) := by
  by_contra! h
  have hj := Nat.le_floor h
  have hs : Lower.seen rows j ≤ Lower.seen rows ⌊sqrt (L*Δ/(6*γ^2))⌋₊ := by
    apply Submodule.span_mono
    rintro v ⟨i,hi,u,hu⟩
    exact ⟨i,hi.trans_le hj,u,hu⟩
  linarith [lower x (hs mem)]

end
end GaussNewton.Chebyshev
