import LongTails.Proofs.BitBudgetStationarity
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic

open InnerProductSpace
open scoped BigOperators RealInnerProductSpace

namespace LongTails.Proofs.BitBudgetHard

open LongTails.Proofs.BitBudgetJets LongTails.Proofs.BitBudgetJets.J2
open LongTails.Proofs.BitBudgetProfiles LongTails.Proofs.BitBudgetLeaves
open LongTails.Proofs.BitBudgetInstance LongTails.Proofs.BitBudgetStationarity
open LongTails.Proofs.AbcChainProfiles (pos rr lipschitz_of_deriv)
open LongTails.Proofs.EllSmoothProfiles

lemma taylor_two {g d s : ℝ → ℝ} {M : ℝ} (hg : ∀ t, HasDerivAt g (d t) t)
    (hd : ∀ t, HasDerivAt d (s t) t) (hs : ∀ t, |s t| ≤ M) : |g 1 - g 0 - d 0| ≤ M / 2 := by
  have hlip : ∀ t, 0 ≤ t → |d t - d 0| ≤ M * t := by
    intro t ht
    have := lipschitz_of_deriv d s M hd hs t 0
    rwa [sub_zero, abs_of_nonneg ht] at this
  have hu : HasDerivAt (fun t => g t - d 0 * t - M / 2 * t ^ 2) (d 1 - d 0 - M) 1 → True :=
    fun _ => trivial
  have hψ : ∀ t, HasDerivAt (fun t => g t - d 0 * t - M / 2 * t ^ 2) (d t - d 0 - M * t) t := by
    intro t
    have h1 := ((hg t).sub ((hasDerivAt_id' t).const_mul (d 0))).sub
      (((hasDerivAt_id' t).pow 2).const_mul (M / 2))
    refine h1.congr_deriv ?_
    norm_num
    ring
  have hχ : ∀ t, HasDerivAt (fun t => g t - d 0 * t + M / 2 * t ^ 2) (d t - d 0 + M * t) t := by
    intro t
    have h1 := ((hg t).sub ((hasDerivAt_id' t).const_mul (d 0))).add
      (((hasDerivAt_id' t).pow 2).const_mul (M / 2))
    refine h1.congr_deriv ?_
    norm_num
    ring
  have ha : AntitoneOn (fun t => g t - d 0 * t - M / 2 * t ^ 2) (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t _ => (hψ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hψ t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hψ t).deriv]
      have := (abs_le.mp (hlip t ht.1.le)).2
      linarith
  have hm : MonotoneOn (fun t => g t - d 0 * t + M / 2 * t ^ 2) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hχ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hχ t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hχ t).deriv]
      have := (abs_le.mp (hlip t ht.1.le)).1
      linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e1 := ha h0 h1 zero_le_one
  have e2 := hm h0 h1 zero_le_one
  simp only at e1 e2
  rw [abs_le]
  constructor <;> linarith

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure JetFn (f : E → ℝ) (J : E → E → J2) : Prop where
  diff : Differentiable ℝ f
  valid : ∀ x δ, Valid (fun t : ℝ => J (x + t • δ) δ)
  val : ∀ x δ, (J x δ).v = f x

variable {f : E → ℝ} {J : E → E → J2}

lemma JetFn.line (h : JetFn f J) (x δ : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • δ)) (J (x + t • δ) δ).d t := by
  have h1 := (h.valid x δ).1 t
  have e : (fun r : ℝ => (J (x + r • δ) δ).v) = fun r : ℝ => f (x + r • δ) :=
    funext fun r => h.val _ _
  rwa [e] at h1

variable [CompleteSpace E]

lemma JetFn.d_eq (h : JetFn f J) (x δ : E) : (J x δ).d = ⟪gradient f x, δ⟫_ℝ := by
  have h1 := h.line x δ 0
  rw [zero_smul, add_zero] at h1
  have h2 := (h.diff _).hasGradientAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).smul_const δ |>.const_add x)
  simp only [id_eq, one_smul, toDual_apply_apply, zero_smul, add_zero] at h2
  exact h1.unique h2

lemma JetFn.quad (h : JetFn f J) {L : ℝ} (hs : ∀ x δ, |(J x δ).s| ≤ L * ‖δ‖ ^ 2) (x y : E) :
    |f y - f x - ⟪gradient f x, y - x⟫_ℝ| ≤ L / 2 * ‖y - x‖ ^ 2 := by
  have ht := taylor_two (g := fun r : ℝ => f (x + r • (y - x)))
    (d := fun r : ℝ => (J (x + r • (y - x)) (y - x)).d)
    (s := fun r : ℝ => (J (x + r • (y - x)) (y - x)).s) (M := L * ‖y - x‖ ^ 2)
    (fun t => h.line x (y - x) t) (fun t => (h.valid x (y - x)).2 t) (fun t => hs _ _)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at ht
  rw [h.d_eq] at ht
  linarith

theorem JetFn.lipschitz (h : JetFn f J) {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ x δ, |(J x δ).s| ≤ L * ‖δ‖ ^ 2) (x y : E) :
    ‖gradient f x - gradient f y‖ ≤ 3 * L * ‖x - y‖ := by
  rw [norm_sub_rev, norm_sub_rev x y]
  by_cases hg0 : gradient f y - gradient f x = 0
  · rw [hg0, norm_zero]; positivity
  have hgpos : 0 < ‖gradient f y - gradient f x‖ := norm_pos_iff.mpr hg0
  set g := gradient f y - gradient f x with hg
  set r := ‖y - x‖ with hr
  let w : E := (-(r / ‖g‖)) • g
  have hw : ‖w‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    field_simp
  have hA := (abs_le.mp (h.quad hs x (y + w))).1
  have hB := (abs_le.mp (h.quad hs y (y + w))).2
  have hC := (abs_le.mp (h.quad hs x y)).2
  have e1 : y + w - x = (y - x) + w := by abel
  have e2 : y + w - y = w := by abel
  rw [e1, inner_add_right] at hA
  rw [e2] at hB
  have hn : ‖y - x + w‖ ≤ 2 * r := by
    have := norm_add_le (y - x) w
    rw [hw] at this
    linarith
  have hn2 : ‖y - x + w‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hin : ⟪gradient f y, w⟫_ℝ - ⟪gradient f x, w⟫_ℝ = -(r * ‖g‖) := by
    rw [← inner_sub_left, ← hg]
    simp only [w, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [hw] at hB
  have hL2 : L / 2 * ‖y - x + w‖ ^ 2 ≤ L / 2 * (2 * r) ^ 2 :=
    mul_le_mul_of_nonneg_left hn2 (by positivity)
  have key : r * ‖g‖ ≤ 3 * L * r ^ 2 := by nlinarith
  rcases eq_or_lt_of_le (norm_nonneg (y - x)) with hr0 | hr0
  · exfalso
    have hxy : y - x = 0 := norm_eq_zero.mp hr0.symm
    have : y = x := sub_eq_zero.mp hxy
    apply hg0
    rw [hg, this, sub_self]
  · have : r * ‖g‖ ≤ r * (3 * L * r) := by nlinarith
    exact le_of_mul_le_mul_left this hr0

lemma JetFn.ext {f' : E → ℝ} {J' : E → E → J2} (h : JetFn f J) (h' : JetFn f' J') (x : E)
    (he : ∀ δ, J x δ = J' x δ) : f x = f' x ∧ gradient f x = gradient f' x := by
  constructor
  · rw [← h.val x 0, ← h'.val x 0, he]
  · apply ext_inner_right ℝ
    intro δ
    rw [← h.d_eq, ← h'.d_eq, he]

end Generic

section Hard

variable {ι : Type*}

noncomputable def coords (s : ℝ) (x0 x : EuclideanSpace ℝ ι) : ι → ℝ := fun i => s⁻¹ * (x i - x0 i)

lemma coords_line (s : ℝ) (x0 x δ : EuclideanSpace ℝ ι) (t : ℝ) :
    coords s x0 (x + t • δ) = coords s x0 x + t • coords s 0 δ := by
  funext i
  simp only [coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
    PiLp.zero_apply, sub_zero]
  ring

lemma coords_self (s : ℝ) (x0 : EuclideanSpace ℝ ι) : coords s x0 x0 = 0 := by
  funext i
  simp [coords]

variable [Fintype ι]

noncomputable def hardFn (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (a s : ℝ)
    (x0 x : EuclideanSpace ℝ ι) : ℝ := a * Fv blk T I (coords s x0 x)

noncomputable def hardJ (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (a s : ℝ)
    (x0 x δ : EuclideanSpace ℝ ι) : J2 := (FJ blk T I (coords s x0 x) (coords s 0 δ)).smul a

lemma d_coord (s : ℝ) (x0 : EuclideanSpace ℝ ι) (i : ι) : Differentiable ℝ fun x : EuclideanSpace ℝ ι => coords s x0 x i := by
  unfold coords
  fun_prop

lemma d_dot (s : ℝ) (x0 : EuclideanSpace ℝ ι) (S : Finset ι) (u : ι → ℝ) :
    Differentiable ℝ fun x : EuclideanSpace ℝ ι => dot S u (coords s x0 x) := by
  unfold dot
  exact Differentiable.fun_sum fun i _ => (d_coord s x0 i).const_mul (u i)

lemma d_nsq (s : ℝ) (x0 : EuclideanSpace ℝ ι) (S : Finset ι) (c : ι → ℝ) :
    Differentiable ℝ fun x : EuclideanSpace ℝ ι => nsq S (coords s x0 x - c) := by
  unfold nsq
  exact Differentiable.fun_sum fun i _ => ((d_coord s x0 i).sub_const (c i)).pow 2

lemma d_nsq0 (s : ℝ) (x0 : EuclideanSpace ℝ ι) (S : Finset ι) :
    Differentiable ℝ fun x : EuclideanSpace ℝ ι => nsq S (coords s x0 x) := by
  have := d_nsq s x0 S (0 : ι → ℝ)
  simpa using this

lemma d_qv (s : ℝ) (x0 : EuclideanSpace ℝ ι) (S : Finset ι) (u : ι → ℝ) :
    Differentiable ℝ fun x : EuclideanSpace ℝ ι => qv S u (coords s x0 x) := by
  have h : Differentiable ℝ fun x : EuclideanSpace ℝ ι => isq (1 + nsq S (coords s x0 x)) :=
    fun x => DifferentiableAt.comp (g := isq)
      (f := fun y : EuclideanSpace ℝ ι => 1 + nsq S (coords s x0 y)) x
      (isq_hasDerivAt (one_add_nsq_pos S (coords s x0 x))).differentiableAt
      ((d_nsq0 s x0 S x).const_add 1)
  exact (d_dot s x0 S u).mul h

lemma d_hv (s : ℝ) (x0 : EuclideanSpace ℝ ι) (X : Finset ι) (c : ι → ℝ) :
    Differentiable ℝ fun x : EuclideanSpace ℝ ι => hv X c (coords s x0 x) := by
  unfold hv
  refine fun x => (((d_nsq s x0 X c x).const_add 1).sqrt ?_).sub_const 1 |>.const_mul 4
  exact (one_add_nsq_pos X (coords s x0 x - c)).ne'

lemma d_chiv (s : ℝ) (x0 : EuclideanSpace ℝ ι) (X : Finset ι) (c : ι → ℝ) :
    Differentiable ℝ fun x : EuclideanSpace ℝ ι => chiv X c (coords s x0 x) := by
  unfold chiv
  refine fun x => DifferentiableAt.const_sub ?_ 1
  exact DifferentiableAt.comp (g := psi)
    (f := fun y : EuclideanSpace ℝ ι => 1 / 2 * nsq X (coords s x0 y - c)) x
    (psi_hasDerivAt _).differentiableAt ((d_nsq s x0 X c x).const_mul (1 / 2))

lemma d_mix (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (s : ℝ) (x0 : EuclideanSpace ℝ ι) :
    ∀ n k, Differentiable ℝ fun x : EuclideanSpace ℝ ι =>
      (mixFrom (stage blk T I (coords s x0 x) 0) (finJ blk T (coords s x0 x) 0) n k).v
  | 0, k => by
    have e : (fun x : EuclideanSpace ℝ ι =>
        (mixFrom (stage blk T I (coords s x0 x) 0) (finJ blk T (coords s x0 x) 0) 0 k).v) =
        fun x => 8 * hv (workSet blk T) 0 (coords s x0 x) :=
      funext fun x => finJ_v blk T (coords s x0 x) 0
    rw [e]
    exact (d_hv s x0 _ _).const_mul 8
  | n + 1, k => by
    have hφ : Differentiable ℝ fun x : EuclideanSpace ℝ ι =>
        (stage blk T I (coords s x0 x) 0 k).φ.v := by
      have e : (fun x : EuclideanSpace ℝ ι => (stage blk T I (coords s x0 x) 0 k).φ.v) =
          fun x => psi (2 * qv (blockSet blk k) (I.u k) (coords s x0 x)) :=
        funext fun x => (stage_v blk T I _ _ k).1
      rw [e]
      exact fun x => DifferentiableAt.comp (g := psi)
        (f := fun y : EuclideanSpace ℝ ι => 2 * qv (blockSet blk k) (I.u k) (coords s x0 y)) x
        (psi_hasDerivAt _).differentiableAt ((d_qv s x0 _ _ x).const_mul 2)
    have hm : Differentiable ℝ fun x : EuclideanSpace ℝ ι =>
        (stage blk T I (coords s x0 x) 0 k).m.v := by
      have e : (fun x : EuclideanSpace ℝ ι => (stage blk T I (coords s x0 x) 0 k).m.v) =
          fun x => 8 * hv (workSet blk T) ((2 : ℝ) • I.v k) (coords s x0 x) -
            3 * (chiv (workSet blk T) ((2 : ℝ) • I.v k) (coords s x0 x) *
              qv (blockSet blk k) (I.u k) (coords s x0 x)) :=
        funext fun x => (stage_v blk T I _ _ k).2
      rw [e]
      exact ((d_hv s x0 _ _).const_mul 8).sub (((d_chiv s x0 _ _).mul (d_qv s x0 _ _)).const_mul 3)
    have e : (fun x : EuclideanSpace ℝ ι =>
        (mixFrom (stage blk T I (coords s x0 x) 0) (finJ blk T (coords s x0 x) 0) (n + 1) k).v) =
        fun x => (stage blk T I (coords s x0 x) 0 k).m.v +
          (stage blk T I (coords s x0 x) 0 k).φ.v *
            ((mixFrom (stage blk T I (coords s x0 x) 0) (finJ blk T (coords s x0 x) 0) n
              (k + 1)).v - (stage blk T I (coords s x0 x) 0 k).m.v) := rfl
    rw [e]
    exact hm.add (hφ.mul ((d_mix blk T I s x0 n (k + 1)).sub hm))

lemma d_hard (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (a s : ℝ) (x0 : EuclideanSpace ℝ ι) :
    Differentiable ℝ (hardFn blk T I a s x0) := by
  unfold hardFn
  refine Differentiable.const_mul ?_ a
  have hb : ∀ j, Differentiable ℝ fun x : EuclideanSpace ℝ ι =>
      (blockJ blk I (coords s x0 x) 0 j).v := by
    intro j
    have e : (fun x : EuclideanSpace ℝ ι => (blockJ blk I (coords s x0 x) 0 j).v) =
        fun x => 1 / 2 * nsq (blockSet blk j) (coords s x0 x) -
          2 ^ 18 * rc (qv (blockSet blk j) (I.u j) (coords s x0 x) - 1 / 8) :=
      funext fun x => blockJ_v blk I _ _ j
    rw [e]
    refine ((d_nsq0 s x0 _).const_mul (1 / 2)).sub (Differentiable.const_mul (fun x => ?_) _)
    exact DifferentiableAt.comp (g := rc)
      (f := fun y : EuclideanSpace ℝ ι => qv (blockSet blk j) (I.u j) (coords s x0 y) - 1 / 8) x
      (rc_hasDerivAt _).differentiableAt ((d_qv s x0 _ _ x).sub_const (1 / 8))
  have e : (fun x : EuclideanSpace ℝ ι => Fv blk T I (coords s x0 x)) =
      fun x => (∑ j ∈ Finset.range T, (blockJ blk I (coords s x0 x) 0 j).v) +
        (mixFrom (stage blk T I (coords s x0 x) 0) (finJ blk T (coords s x0 x) 0) T 0).v := rfl
  rw [e]
  exact (Differentiable.fun_sum fun j _ => hb j).add (d_mix blk T I s x0 T 0)

theorem hard_jet (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (a s : ℝ) (x0 : EuclideanSpace ℝ ι) :
    JetFn (hardFn blk T I a s x0) (hardJ blk T I a s x0) where
  diff := d_hard blk T I a s x0
  valid x δ := by
    have e : (fun t : ℝ => hardJ blk T I a s x0 (x + t • δ) δ) =
        fun t : ℝ => (FJ blk T I (coords s x0 x + t • coords s 0 δ) (coords s 0 δ)).smul a :=
      funext fun t => by unfold hardJ; rw [coords_line]
    rw [e]
    exact Valid.smul a (FJ_valid blk T I _ _)
  val x δ := by
    change a * (FJ blk T I (coords s x0 x) (coords s 0 δ)).v = _
    rw [FJ_v]
    rfl

lemma nsq_coords (s : ℝ) (δ : EuclideanSpace ℝ ι) :
    nsq Finset.univ (coords s 0 δ) = (s⁻¹) ^ 2 * ‖δ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  unfold nsq coords
  exact Finset.sum_congr rfl fun i _ => by simp only [PiLp.zero_apply, sub_zero]; ring

theorem hard_smooth {blk : ι → ℕ} {T : ℕ} {I : Inst ι} (hI : I.Ok blk T) {a s : ℝ}
    (ha : 0 ≤ a) (x0 x y : EuclideanSpace ℝ ι) :
    ‖gradient (hardFn blk T I a s x0) x - gradient (hardFn blk T I a s x0) y‖ ≤
      3 * (a * 2 ^ 39 * (s⁻¹) ^ 2) * ‖x - y‖ := by
  refine (hard_jet blk T I a s x0).lipschitz (by positivity) (fun x δ => ?_) x y
  change |a * (FJ blk T I (coords s x0 x) (coords s 0 δ)).s| ≤ _
  rw [abs_mul, abs_of_nonneg ha]
  have := FJ_s_bound hI (coords s x0 x) (coords s 0 δ)
  rw [nsq_coords] at this
  calc a * |(FJ blk T I (coords s x0 x) (coords s 0 δ)).s|
      ≤ a * (2 ^ 39 * ((s⁻¹) ^ 2 * ‖δ‖ ^ 2)) := mul_le_mul_of_nonneg_left this ha
    _ = a * 2 ^ 39 * (s⁻¹) ^ 2 * ‖δ‖ ^ 2 := by ring

theorem hard_large {blk : ι → ℕ} {T : ℕ} {I : Inst ι} (hI : I.Ok blk T)
    (hunit : ∀ j, j < T → nsq (blockSet blk j) (I.u j) = 1) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (x0 x : EuclideanSpace ℝ ι)
    (hex : ∃ j, j < T ∧ qv (blockSet blk j) (I.u j) (coords s x0 x) < 1 / 2) :
    a / (3 * s) ≤ ‖gradient (hardFn blk T I a s x0) x‖ := by
  have hJ := hard_jet blk T I a s x0
  have key : (1 : ℝ) / 3 ≤ ‖gradient (hardFn blk T I a s x0) x‖ * s / a := by
    refine large_gradient hI hunit (coords s x0 x) hex (fun η => ?_)
    let δ : EuclideanSpace ℝ ι := WithLp.toLp 2 (s • η)
    have hc : coords s 0 δ = η := by
      funext i
      simp only [coords, δ, Pi.smul_apply, smul_eq_mul, PiLp.zero_apply, sub_zero]
      field_simp
    have hn : ‖δ‖ = s * Real.sqrt (nsq Finset.univ η) := by
      rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hs.le, ← Real.sqrt_mul (sq_nonneg s)]
      congr 1
      unfold nsq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [δ, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      ring
    have hd := hJ.d_eq x δ
    change a * (FJ blk T I (coords s x0 x) (coords s 0 δ)).d = _ at hd
    rw [hc] at hd
    have hcs := abs_real_inner_le_norm (gradient (hardFn blk T I a s x0) x) δ
    rw [← hd, hn, abs_mul, abs_of_pos ha] at hcs
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith
  rw [div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ ha] at key
  linarith

theorem hard_iso (blk : ι → ℕ) (T : ℕ) (I I' : Inst ι) (a s : ℝ) (x0 x : EuclideanSpace ℝ ι)
    (he : ∀ η, FJ blk T I (coords s x0 x) η = FJ blk T I' (coords s x0 x) η) :
    hardFn blk T I a s x0 x = hardFn blk T I' a s x0 x ∧
      gradient (hardFn blk T I a s x0) x = gradient (hardFn blk T I' a s x0) x :=
  (hard_jet blk T I a s x0).ext (hard_jet blk T I' a s x0) x (fun δ => by
    unfold hardJ; rw [he])

theorem hard_gap {blk : ι → ℕ} {T : ℕ} {I : Inst ι} (hI : I.Ok blk T) {a s : ℝ} (ha : 0 ≤ a)
    (x0 x : EuclideanSpace ℝ ι) :
    hardFn blk T I a s x0 x0 - hardFn blk T I a s x0 x ≤ a * (134 + T * 2 ^ 16) := by
  unfold hardFn
  rw [coords_self]
  have h1 := Fv_zero_le hI
  have h2 := Fv_ge hI (coords s x0 x)
  nlinarith

end Hard

end LongTails.Proofs.BitBudgetHard
