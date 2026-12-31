import LongTails.Proofs.PowerMarginLattice

section

open LongTails.Algorithms.PowerMarginProbes Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginDensity
open PowerMarginLattice PowerMarginVariance

variable {d L K : ℕ}

lemma normalizer : 1 ≤ ∑ a : Axis L K, raw a := by
  convert single_le_sum (f := raw) (fun x _ => (exp_pos _).le)
    (mem_univ (0 : Axis L K)) using 1
  simp [raw,coord]

lemma weight_pos (x : Axis L K) : 0 < weight x :=
  div_pos (exp_pos _) (lt_of_lt_of_le zero_lt_one normalizer)

lemma weight_sum : ∑ a : Axis L K, weight a = 1 := by
  unfold weight
  rw [← sum_div,div_self (ne_of_gt (zero_lt_one.trans_le normalizer))]

lemma prob_pos (x : Grid d L K) : 0 < prob x := prod_pos (s := univ) fun i _ => weight_pos (x i)

lemma prob_total : ∑ a : Grid d L K, prob a = 1 := law_total weight weight_sum

lemma ratio (x y : Grid d L K) :
    prob y = prob x * exp ((‖vec x‖^2 - ‖vec y‖^2)/2) := by
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,← sum_sub_distrib,
    sum_div, Real.exp_sum]
  unfold prob law
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [weight,raw,vec,WithLp.ofLp_toLp]
  rw [div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  ring

lemma ratio_bound (x y : Grid d L K) :
    |(‖vec x‖^2 - ‖vec (x+y)‖^2)/2| ≤ √d * L * ‖vec y‖ := by
  have h := vec_triangle (x+y) (-y)
  rw [add_neg_cancel_right,vec_neg_norm] at h
  have hs : |‖vec x‖ - ‖vec (x+y)‖| ≤ ‖vec y‖ :=
    abs_le.mpr (by constructor <;> linarith only [h,vec_triangle x y])
  rw [sq_sub_sq,abs_div,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  have ht : ‖vec x‖ + ‖vec (x+y)‖ ≤ 2*(√d*L) := by linarith [vec_le x,vec_le (x+y)]
  exact (mul_le_mul ht hs (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma iterate_bound (x y : Grid d L K) (k : ℕ) (hk : √d * L * (k * ‖vec y‖) ≤ 1/2) :
    prob x ≤ 2 * prob (x + k • y) := by
  have hh := (abs_le.mp (ratio_bound x (k • y))).1
  have he := mul_le_mul_of_nonneg_left (vec_nsmul_le y k) (by positivity : 0 ≤ √d * L)
  have hs := Real.add_one_le_exp ((‖vec x‖^2 - ‖vec (x+k • y)‖^2)/2)
  rw [ratio x (x+k • y)]
  nlinarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ exp ((‖vec x‖^2 - ‖vec (x+k • y)‖^2)/2)
    by linarith only [hs,he,hh,hk]) (prob_pos x).le]

lemma marginal (i : Fin d) (f : Axis L K → ℝ) :
    ∑ x : Grid d L K, prob x * f (x i) = ∑ a, weight a * f a := by
  let p := fun (j : Fin d) (a : Axis L K) => weight a * (if i = j then f a else 1)
  have hh (x : Grid d L K) : prob x * f (x i) = ∏ j, p j (x j) := by
    simp only [p,prod_mul_distrib,prob,law]
    simp
  simp_rw [hh]
  rw [← Fintype.prod_sum p,prod_eq_single i]
  · simp [p]
  · intro j _ hj
    simp [p,Ne.symm hj,weight_sum]
  · simp

noncomputable def escape (x : Grid d L K) : ℝ :=
  ∑ i, if L/2 < |coord (x i)| then (2:ℝ) else 0

lemma escape_nonneg (x : Grid d L K) : 0 ≤ escape x := sum_nonneg fun _ _ => by split <;> norm_num

lemma inside (x : Grid d L K) (hx : escape x < 2) (i : Fin d) : |coord (x i)| ≤ L/2 := by
  by_contra! h
  have hi := single_le_sum (s := univ) (f := fun j => if L/2 < |coord (x j)| then (2:ℝ) else 0)
    (fun _ _ => by split <;> norm_num) (mem_univ i)
  rw [ite_eq_left h] at hi
  exact (not_le.mpr hx) hi

lemma escape_bound : (∑ x : Grid d L K, prob x * escape x) ≤
    d * ((2*(L:ℝ)*K+1) * (2 * exp (-(L:ℝ)^2/8))) := by
  unfold escape
  simp only [mul_sum]
  rw [sum_comm]
  let f := fun a : Axis L K => if L/2 < |coord a| then (2:ℝ) else 0
  have hh (i : Fin d) := marginal i f
  have he : (∑ a, weight a * f a) ≤ (2*(L:ℝ)*K+1) * (2 * exp (-(L:ℝ)^2/8)) := by
    refine le_trans (b := ∑ _ : Axis L K, 2 * exp (-(L:ℝ)^2/8)) (sum_le_sum fun x _ => ?_) ?_
    · unfold f
      split
      next h =>
        rw [mul_comm (2:ℝ)]
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        have hw : weight x ≤ raw x := div_le_self (exp_pos _).le normalizer
        refine hw.trans (exp_le_exp.mpr ?_)
        nlinarith only [sq_abs (coord x),pow_le_pow_left₀ (by positivity) h.le 2]
      · rw [mul_zero]; positivity
    · simp [Axis,ZMod.card,mul_assoc]
  change (∑ i, ∑ x : Grid d L K, prob x * f (x i)) ≤ _
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

end LongTails.Proofs.PowerMarginDensity

end

section

open LongTails.Algorithms.PowerMarginProbes Real Finset
open LongTails.Setups.StronglyConvexDueling (Point)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTaylor
open PowerMarginLattice PowerMarginDensity

variable {d L K m : ℕ} {A δ : ℝ}

lemma inverse_vec (hK : 0 < K) (hL : (2:ℝ) ≤ L) {x y : Grid d L K}
    (hx : escape x < 2) (hy : ‖vec y‖ ≤ 1) :
    vec (x-y) = vec x - vec y := by
  have he : vec (-y) = -vec y := by
    have hh : vec (y + -y) = vec y + vec (-y) := by
      apply vec_add hK
      intro i
      rw [Pi.neg_apply,abs_neg_coord]
      linarith [entry_le y i]
    have hz : vec (0 : Grid d L K) = 0 := by ext; simp [vec,coord]
    rw [add_neg_cancel,hz] at hh
    exact eq_neg_of_add_eq_zero_right hh.symm
  rw [sub_eq_add_neg,vec_add hK,he,sub_eq_add_neg]
  intro i
  rw [Pi.neg_apply,abs_neg_coord]
  linarith [inside x hx i,entry_le y i]

lemma expansion {a z M e E : ℝ} (hM : 1 ≤ M) (he : 1 ≤ M*e)
    (hz : M*|z| ≤ 1) (ha : |a| ≤ 1)
    (hE : 0 ≤ E) (hd : E < 2 → |M*z-a| ≤ 2*e) :
    M*|exp z - 1 - a/M| ≤ 3*e + 2*E := by
  have hm : 0 < M := by linarith
  have hz' : |z| ≤ 1 := by nlinarith [abs_nonneg z]
  have he' : 0 < e := pos_of_mul_pos_right (by linarith : 0 < M*e) hm.le
  have h₁ : M*|exp z - 1 - z| ≤ e := by
    refine (mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_id_le hz') hm.le).trans ?_
    apply le_of_mul_le_mul_left _ hm
    have := pow_le_pow_left₀ (by positivity) hz 2
    rw [mul_pow,sq_abs] at this
    nlinarith only [this,he]
  rw [show exp z - 1 - a/M = exp z - 1 - z + (z-a/M) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hm.le).trans ?_
  have hmz := abs_mul M (z-a/M)
  rw [abs_of_pos hm] at hmz
  rw [mul_add,← hmz,mul_sub,mul_div_cancel₀ _ hm.ne']
  by_cases hh : E < 2
  · linarith only [hd hh,hE,h₁]
  · have h₂ := abs_sub (M*z) a
    rw [abs_mul,abs_of_pos hm] at h₂
    linarith only [h₂,hz,ha,h₁,he',hh]

lemma quadratic {X Y w : Point d} (hA : 3 ≤ A) (hX : ‖X‖ ≤ A)
    (hm : (1:ℝ) ≤ m) (hd : 1 ≤ m*δ)
    (hy : (A*m)*‖Y‖ ≤ 3) (hw : ‖(A*m) • Y - w‖ ≤ δ) :
    |m*((‖X‖^2-‖X-Y‖^2)/2) - ⟪X,w⟫/A| ≤ 2*δ := by
  have ha : 0 < A := by linarith
  have hm' : (0:ℝ) < m := by linarith
  have hd' : 0 < δ := pos_of_mul_pos_right (by linarith : (0:ℝ) < m*δ) hm'.le
  have hh : |⟪X,(A*m) • Y-w⟫/A| ≤ δ := by
    rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,mul_comm δ A]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hX hw (norm_nonneg _) ha.le)
  have hx : (m:ℝ)*‖Y‖ ≤ 1 := by
    apply le_of_mul_le_mul_left _ ha
    linarith
  have hv : (m:ℝ)*‖Y‖^2 ≤ δ := by
    apply le_of_mul_le_mul_left _ hm'
    nlinarith only [pow_le_pow_left₀ (by positivity) hx 2,hd]
  rw [norm_sub_sq_real,show (m:ℝ)*((‖X‖^2-(‖X‖^2-2*⟪X,Y⟫+‖Y‖^2))/2)-⟪X,w⟫/A =
    ⟪X,(A*m) • Y-w⟫/A - m*‖Y‖^2/2 by rw [inner_sub_right,real_inner_smul_right]; field_simp; ring]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)*‖Y‖^2/2)]; linarith)

end LongTails.Proofs.PowerMarginTaylor

end

section

open LongTails.Algorithms.PowerMarginProbes Real Finset
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTranslation
open PowerMarginLattice PowerMarginDensity PowerMarginTaylor

variable {d L K m : ℕ} {A δ : ℝ}

structure Mesh (d L K m : ℕ) (A δ : ℝ) : Prop where
  side : (2:ℝ) ≤ L
  width : 128*√d*L ≤ A
  base : 3 ≤ A
  grid : 0 < K
  count : 1 ≤ m
  tol : δ ≤ 1
  small : 1 ≤ m*δ
  fine : A*m*√d ≤ K*δ
  boundary : (m:ℝ) * (d * ((2*(L:ℝ)*K+1) * (2 * exp (-(L:ℝ)^2/8)))) ≤ δ

variable (H : Mesh d L K m A δ) {w : Point d} {y : Grid d L K}

structure Step (m : ℕ) (A δ : ℝ) (w : Point d) (y : Grid d L K) : Prop where
  unit : ‖w‖ ≤ 2
  approx : ‖(A*m) • vec y - w‖ ≤ δ
  size : A*m*‖vec y‖ ≤ 3

include H in
lemma step_exists (hw : ‖w‖ ≤ 2) : ∃ y : Grid d L K, Step m A δ w y := by
  obtain ⟨y,h₁,h₂⟩ := PowerMarginRounding.displacement H.grid H.side H.base H.count H.tol H.fine w hw
  exact ⟨y,hw,h₁,h₂⟩

include H in
lemma estimate (hw : ‖w‖ ≤ 2) (x : Grid d L K) : |⟪vec x,w⟫/A| ≤ 1/32 := by
  have ha : 0 < A := by linarith [H.base]
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (vec_le x) hw (norm_nonneg _)
    (by positivity)).trans (by linarith [H.width]))

include H in
lemma sizes (hy : Step m A δ w y) :
    m*‖vec y‖ ≤ 1 ∧ ‖vec y‖ ≤ 1 ∧ √d*L*(m*‖vec y‖) ≤ 1/2 := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast H.count
  have hh := mul_le_mul_of_nonneg_right H.base (by positivity : 0 ≤ (m:ℝ)*‖vec y‖)
  have hk := mul_le_mul_of_nonneg_right H.width (by positivity : 0 ≤ (m:ℝ)*‖vec y‖)
  refine ⟨by linarith only [hh,hy.size],?_,by linarith only [hk,hy.size]⟩
  linarith only [hh,hy.size,mul_le_mul_of_nonneg_right hm (norm_nonneg (vec y))]

include H in
lemma taylor (hy : Step m A δ w y) :
    (m:ℝ) * (∑ x : Grid d L K, |prob (x-y) - prob x - prob x * (⟪vec x,w⟫/A / m)|) ≤ 5*δ := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast H.count
  have hh := sizes H hy
  have hb (x : Grid d L K) :
      m * |prob (x-y) - prob x - prob x * (⟪vec x,w⟫/A / m)| ≤
        prob x * (3*δ + 2*escape x) := by
    let z := (‖vec x‖^2 - ‖vec (x-y)‖^2)/2
    have hz : m*|z| ≤ 1 := by
      have ht := ratio_bound x (-y)
      rw [vec_neg_norm,← sub_eq_add_neg] at ht
      exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg m)).trans
        (by linarith only [hh.2.2])
    have he : escape x < 2 → |m*z-⟪vec x,w⟫/A| ≤ 2*δ := by
      intro hx
      unfold z
      rw [inverse_vec H.grid H.side hx hh.2.1]
      exact quadratic H.base ((vec_le x).trans (by linarith [H.width,H.base])) hm
        H.small hy.size hy.approx
    have h₁ := expansion hm H.small hz ((estimate H hy.unit x).trans (by norm_num)) (escape_nonneg x) he
    rw [ratio x (x-y),← mul_sub_one,← mul_sub,abs_mul,abs_of_pos (prob_pos x),mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₁ (prob_pos x).le
  rw [mul_sum]
  refine (sum_le_sum fun i _ => hb i).trans ?_
  have he := (mul_le_mul_of_nonneg_left escape_bound (Nat.cast_nonneg (α := ℝ) m)).trans H.boundary
  have he' : (∑ x : Grid d L K, prob x * escape x) ≤ δ :=
    le_trans (le_mul_of_one_le_left (sum_nonneg fun i _ =>
      mul_nonneg (prob_pos i).le (escape_nonneg i)) hm) he
  simp only [mul_add,sum_add_distrib,← sum_mul,
    show ∀ x : Grid d L K, prob x * (2 * escape x) = 2*(prob x * escape x) by intro; ring,
    ← mul_sum,prob_total]
  linarith only [he']

end LongTails.Proofs.PowerMarginTranslation

end

section

open LongTails.Algorithms.PowerMarginProbes Real Finset
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginDrift
open PowerMarginLattice PowerMarginDensity PowerMarginTranslation PowerMarginCollisions
open PowerMarginConcentration

variable {d L K m : ℕ} {A δ h σ ε : ℝ}

lemma shifted (H : Mesh d L K m A δ) {y : Grid d L K} {w : Point d}
    (hy : Step m A δ w y) (x : Grid d L K) (hx : escape x < 2)
    (k : ℕ) (hk : k ≤ m) :
    vec (x + k • y) = vec x + (k:ℝ) • vec y := by
  have h₁ := (sizes H hy).1
  have h₂ := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk) (norm_nonneg (vec y))).trans h₁
  have h₃ : (k:ℝ) * ‖vec y‖ ≤ L := by linarith [H.side]
  rw [vec_add H.grid,vec_nsmul H.grid y k h₃]
  intro i
  have hh := ((entry_le (k • y) i).trans (vec_nsmul_le y k)).trans h₂
  linarith [inside x hx i,H.side]

lemma shift_drift (H : Mesh d L K m A δ) (f : Grid d L K → ℝ) (w : Point d) (hw : ‖w‖ ≤ 2)
    (hh : 0 < h)
    (hs : ∀ y : Grid d L K, Step m A δ w y → ∀ x, escape x < 2 → ∀ k : ℕ, 1 ≤ k → k ≤ m →
      f x + (k:ℝ)*h/m < f (x+k • y))
    (hc : 640*δ ≤ collision prob f h) (u : Grid d L K → Grid d L K → ℝ)
    (hu : ∀ i j, |u i j - vote (f i) (f j)| ≤
      (if |f j - f i| ≤ h then 2 else 0) + collision prob f h) :
    collision prob f h / 10 ≤ ∑ i, prob i * (⟪vec i,w⟫/A) * ∑ j, prob j * u i j := by
  obtain ⟨y,hy⟩ := step_exists H hw
  let T : Equiv.Perm (Grid d L K) := Equiv.addRight y
  have ht (i : Grid d L K) (k : ℕ) : (T : _ → _)^[k] i = i + k • y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,succ_nsmul,← add_assoc]
      rfl
  have hm : (1:ℝ) ≤ m := by exact_mod_cast H.count
  have hm₀ : (0:ℝ) < m := by linarith
  have hd : 0 ≤ δ := (pos_of_mul_pos_right (zero_lt_one.trans_le H.small) hm₀.le).le
  refine rank_drift prob f _ u (fun x => (prob_pos x).le) prob_total hh T H.count ?_ escape
    escape_nonneg ?_ ?_ le_rfl ?_ ?_ (estimate H hw) hu
  · intro k hk x
    rw [ht]
    refine iterate_bound x y k ?_
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk.le) (norm_nonneg _)) (by positivity)) (sizes H hy).2.2
  · intro i
    refine or_iff_not_imp_right.mpr fun he => ?_
    have hh' := hs y hy i (lt_of_not_ge he) 1 le_rfl H.count
    rw [one_smul] at hh'
    exact (le_add_of_nonneg_right (by positivity)).trans hh'.le
  · intro i
    rw [ht]
    refine or_iff_not_imp_right.mpr fun he => ?_
    have hh' := hs y hy i (lt_of_not_ge he) m H.count le_rfl
    rwa [mul_div_cancel_left₀ _ hm₀.ne'] at hh'
  · exact (mul_le_mul_of_nonneg_left escape_bound hm₀.le).trans
      (H.boundary.trans (by linarith only [hd,hc]))
  · have ht₁ := (taylor H hy).trans (show 5*δ ≤ collision prob f h / 128 by linarith only [hc])
    simpa [T, sub_eq_add_neg] using ht₁

variable {G : NNReal} {f : Point d → ℝ}

lemma rise (H : Mesh d L K m A δ) (hf : ConvexOn ℝ (Ball d) f)
    (hl : LipschitzOnWith G f (Ball d)) {x z : Point d} (hz : z ∈ Ball d)
    (hσ : 0 < σ) (hi : ∀ i : Grid d L K, ‖x + σ • vec i‖ < 1)
    (hr : (G:ℝ)*(δ + 2*σ*(√d*L)) ≤ ε)
    (hg : f z + 2*ε < f x) (i : Grid d L K) (hi' : escape i < 2)
    {y : Grid d L K} (hy : Step m A δ (x-z) y)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ m) :
    f (x + σ • vec i) + k*(σ*ε/A)/m < f (x + σ • vec (i+k • y)) := by
  have ha : 0 < A := by linarith [H.base]
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr H.count
  have hp : 0 < A*m := by positivity
  have hx : x ∈ Ball d := by
    have h₀ := hi 0
    have hz₀ : vec (0 : Grid d L K) = 0 := by ext; simp [vec,coord]
    rw [hz₀,smul_zero,add_zero] at h₀
    exact mem_closedBall_zero_iff.mpr h₀.le
  obtain ⟨v,hv,hs⟩ := subgradient hf hl (hi i)
  have hg' := hs z hz
  rw [inner_sub_right, inner_add_right] at hg'
  have hh := hl.dist_le_mul _ hx _ (mem_closedBall_zero_iff.mpr (hi i).le)
  rw [Real.dist_eq,dist_eq_norm,show x-(x+σ • vec i) = -(σ • vec i) by abel,norm_neg,
    norm_smul,Real.norm_of_nonneg hσ.le] at hh
  have h₁ := (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (vec_le i) hσ.le) (by positivity)))
  have h₂ := (le_abs_self _).trans ((abs_real_inner_le_norm v (σ • vec i)).trans
    (mul_le_mul hv (show ‖σ • vec i‖ ≤ σ * (√d*L) by
                       rw [norm_smul,Real.norm_of_nonneg hσ.le]
                       exact mul_le_mul_of_nonneg_left (vec_le i) hσ.le) (norm_nonneg _) (by positivity)))
  have h₃ := (abs_real_inner_le_norm v _).trans (mul_le_mul hv hy.approx (norm_nonneg _) (by positivity))
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right] at h₃
  have hv' : ε < A*m*⟪v,vec y⟫ := by linarith only [h₁,h₂,(abs_le.mp h₃).1,hg',hr,hg]
  have h₄ := hs _ (mem_closedBall_zero_iff.mpr (hi (i+k • y)).le)
  rw [shifted H hy i hi' k hk',smul_add,← add_assoc,add_sub_cancel_left,real_inner_smul_right,
    real_inner_smul_right] at h₄
  rw [shifted H hy i hi' k hk',smul_add,← add_assoc]
  apply lt_of_lt_of_le _ h₄
  apply add_lt_add_right
  have hk₀ : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  field_simp
  linarith only [hv']

end LongTails.Proofs.PowerMarginDrift

end
