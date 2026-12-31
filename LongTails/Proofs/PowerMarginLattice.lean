import LongTails.Setups.PowerMarginConvex
import LongTails.Proofs.PreferenceRangeWalk
import LongTails.Proofs.MatrixGeneralizedRademacher
import LongTails.Proofs.PowerMarginVariance
import LongTails.Proofs.PowerMarginCollisions
import LongTails.Algorithms.PowerMarginSearch

section

open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open OracleTemplate.MatrixGeneralizedZO (inner_eq_sum norm_sq_eq_sum)
open Finset

namespace LongTails.Proofs.PowerMarginConcentration

open PowerMarginVariance PowerMarginCollisions

variable {d : ℕ} {G : NNReal} {α : Type*} [Fintype α]

lemma subgradient {f : Point d → ℝ} (hc : ConvexOn ℝ (Ball d) f)
    (hl : LipschitzOnWith G f (Ball d)) {x : Point d} (hx : ‖x‖ < 1) :
    ∃ v : Point d, ‖v‖ ≤ G ∧ ∀ z ∈ Ball d, f x + ⟪v,z-x⟫ ≤ f z := by
  have hxm := mem_closedBall_zero_iff.mpr hx.le
  obtain ⟨v,hv⟩ := PreferenceRangeWalk.support_on hc hl hxm
  refine ⟨v, ?_, hv⟩
  by_cases he : v = 0
  · simp [he]
  have hn := norm_pos_iff.mpr he
  let t := (1-‖x‖)/‖v‖
  have ht : 0 < t := div_pos (by linarith) hn
  have hu : x + t • v ∈ Ball d := by
    refine mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    dsimp [t]
    rw [div_mul_cancel₀ _ hn.ne']
    linarith
  have hs := hv _ hu
  rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at hs
  have hi := hl.dist_le_mul _ hu _ hxm
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hi
  apply le_of_mul_le_mul_left _ (mul_pos ht hn)
  nlinarith only [hs, (le_abs_self _).trans hi]

omit [Fintype α] in
lemma coordinate_drop (x : (Fin d → α) → Point d) {r : ℝ}
    (hx : ∀ v w i j, x v j - x (PowerMarginVariance.swap {i} (v,w)).1 j = 0 ∨
      (i = j ∧ |x v i - x (PowerMarginVariance.swap {i} (v,w)).1 i| ≤ r))
    (hr : 0 ≤ r) (g : Point d) (v w : Fin d → α) (i : Fin d) :
    ⟪g, x v - x (PowerMarginVariance.swap {i} (v,w)).1⟫ ≤ |g i| * r := by
  rw [inner_eq_sum, sum_eq_single i]
  · simp only [PiLp.sub_apply]
    rcases hx v w i i with h | h
    · rw [h, mul_zero]; positivity
    · exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
  · intro j _ hj
    have he := (hx v w i j).resolve_right fun h => hj h.1.symm
    simp [he]
  · simp

lemma probe_variance (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    {f : Point d → ℝ} (hc : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    (x : (Fin d → α) → Point d) (hi : ∀ v, ‖x v‖ < 1) {r : ℝ} (hr : 0 ≤ r)
    (hx : ∀ v w i j, x v j - x (PowerMarginVariance.swap {i} (v,w)).1 j = 0 ∨
      (i = j ∧ |x v i - x (PowerMarginVariance.swap {i} (v,w)).1 i| ≤ r)) :
    (∑ v, ∑ w, law p v * law p w * (f (x v) - f (x w))^2) ≤ 2 * (G * r)^2 := by
  choose g hn hs using fun v => subgradient hc hl (hi v)
  have ha (v w : Fin d → α) (i : Fin d) :
      f (x v) - f (x (PowerMarginVariance.swap {i} (v,w)).1) ≤ |g v i| * r := by
    refine le_trans ?_ (coordinate_drop x hx hr (g v) v w i)
    have h := hs v _ (mem_closedBall_zero_iff.mpr (hi (PowerMarginVariance.swap {i} (v,w)).1).le)
    rw [inner_sub_right] at h ⊢
    linarith only [h]
  refine (variance p hp ht (fun v => f (x v)) _ ha).trans ?_
  calc
    _ ≤ ∑ v : Fin d → α, 2 * law p v * (G * r)^2 := by
      refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num)
        (prod_nonneg (fun _ _ => hp _)))
      simp only [mul_pow, sq_abs, ← sum_mul]
      have he := norm_sq_eq_sum (g v)
      simp only [← sq] at he
      rw [← he]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hn v) 2) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, ← mul_sum, law_total p ht, mul_one]

lemma collision_half {w f : α → ℝ} (hw : ∀ a, 0 ≤ w a) (ht : ∑ i, w i = 1)
    {h : ℝ} (hh : 0 < h)
    (hv : (∑ i, ∑ j, w i * w j * (f i - f j)^2) ≤ h^2 / 2) :
    1 / 2 ≤ collision w f h := by
  have hs : (∑ i, ∑ j, w i * w j * h^2) ≤
      (∑ i, ∑ j, w i * w j * (f i - f j)^2) + collision w f h * h^2 := by
    unfold collision
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    split
    · exact le_add_of_nonneg_left (by have := hw i; have := hw j; positivity)
    next he =>
      rw [zero_mul, add_zero]
      rw [abs_sub_comm] at he
      exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ hh.le (le_of_not_ge he) 2)
        (mul_nonneg (hw i) (hw j))
  simp only [← sum_mul, ← mul_sum, ht, mul_one, one_mul] at hs
  exact le_of_mul_le_mul_right (by linarith only [hs, hv]) (pow_pos hh 2)

end LongTails.Proofs.PowerMarginConcentration

end

section

open LongTails.Algorithms.PowerMarginProbes
open LongTails.Setups.StronglyConvexDueling (Point)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLattice
open PowerMarginVariance

variable {d L K : ℕ}

lemma coord_abs (x : Axis L K) : |coord x| = (x.valMinAbs.natAbs:ℝ)/K := by
  rw [coord,abs_div,abs_of_nonneg (show (0:ℝ) ≤ K by positivity),Nat.cast_natAbs, Int.cast_abs]

lemma coord_le (x : Axis L K) : |coord x| ≤ L := by
  rw [coord_abs]
  by_cases h : K = 0
  · simp [h]
  have hn := ZMod.natAbs_valMinAbs_le x
  have hh : x.valMinAbs.natAbs ≤ L*K := by omega
  exact (div_le_iff₀ (by positivity : (0:ℝ) < K)).mpr (by exact_mod_cast hh)

lemma coord_add_le (x y : Axis L K) : |coord (x+y)| ≤ |coord x| + |coord y| := by
  rw [coord_abs,coord_abs,coord_abs,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _))
    (Nat.cast_nonneg _)

lemma abs_neg_coord (x : Axis L K) : |coord (-x)| = |coord x| := by
  rw [coord_abs,coord_abs,ZMod.natAbs_valMinAbs_neg]

lemma coord_lift (hK : 0 < K) {z : ℤ} (h : |(z:ℝ)/K| ≤ L) :
    coord (z : Axis L K) = (z:ℝ)/K := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  rw [abs_div,abs_of_pos hk,div_le_iff₀ hk] at h
  have hh : |z| ≤ (L:ℤ)*K := by exact_mod_cast h
  have hz : (z : Axis L K).valMinAbs = z := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl,?_⟩
    rw [Set.mem_Ioc]
    push_cast
    rw [abs_le] at hh
    constructor <;> linarith
  rw [coord,hz]

lemma coord_add (hK : 0 < K) (x y : Axis L K) (h : |coord x + coord y| ≤ L) :
    coord (x+y) = coord x + coord y := by
  have he : ((x.valMinAbs+y.valMinAbs:ℤ):ℝ)/K = coord x + coord y := by
    rw [Int.cast_add,add_div]
    rfl
  have hh := coord_lift (L := L) hK (z := x.valMinAbs+y.valMinAbs) (by rwa [he])
  rw [Int.cast_add,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,he] at hh
  exact hh

lemma vec_le (x : Grid d L K) : ‖vec x‖ ≤ √d*L := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : Fin d, (L:ℝ)^2 := sum_le_sum fun i _ => by
      simpa [vec] using pow_le_pow_left₀ (abs_nonneg _) (coord_le (x i)) 2
    _ = _ := by simp

lemma entry_le (x : Grid d L K) (i : Fin d) : |coord (x i)| ≤ ‖vec x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact single_le_sum (f := fun j => (vec x j)^2) (fun j _ => sq_nonneg _) (mem_univ i)

noncomputable def mag (x : Grid d L K) : Point d := WithLp.toLp 2 fun i => |coord (x i)|

lemma mag_norm (x : Grid d L K) : ‖mag x‖ = ‖vec x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [EuclideanSpace.real_norm_sq_eq,mag,vec]

lemma vec_triangle (x y : Grid d L K) : ‖vec (x+y)‖ ≤ ‖vec x‖ + ‖vec y‖ := by
  refine le_trans (b := ‖mag x + mag y‖) ?_ ((norm_add_le _ _).trans_eq (by rw [mag_norm,mag_norm]))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun i _ => ?_
  simpa [mag,vec] using pow_le_pow_left₀ (abs_nonneg _) (coord_add_le (x i) (y i)) 2

lemma vec_neg_norm (x : Grid d L K) : ‖vec (-x)‖ = ‖vec x‖ := by
  rw [← mag_norm,← mag_norm x]
  congr 1
  ext i
  exact abs_neg_coord (x i)

lemma vec_add (hK : 0 < K) (x y : Grid d L K) (h : ∀ i, |coord (x i)| + |coord (y i)| ≤ L) :
    vec (x+y) = vec x + vec y := by
  ext i
  exact coord_add hK _ _ ((abs_add_le _ _).trans (h i))

lemma vec_nsmul_le (y : Grid d L K) (k : ℕ) : ‖vec (k • y)‖ ≤ k*‖vec y‖ := by
  induction k with
  | zero => simp [vec,coord]; rfl
  | succ k ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (vec_triangle _ _).trans (add_le_add ih le_rfl)

lemma vec_nsmul (hK : 0 < K) (y : Grid d L K) (k : ℕ) (h : k*‖vec y‖ ≤ L) :
    vec (k • y) = (k:ℝ) • vec y := by
  induction k with
  | zero => ext; simp [vec,coord]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at h
    rw [succ_nsmul,vec_add hK,ih (by linarith [norm_nonneg (vec y)]),Nat.cast_succ,add_smul,one_smul]
    exact fun i => (add_le_add ((entry_le _ i).trans (vec_nsmul_le _ _)) (entry_le _ i)).trans h

end LongTails.Proofs.PowerMarginLattice

end

section

open LongTails.Algorithms.PowerMarginProbes Real Finset
open LongTails.Setups.StronglyConvexDueling (Point)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRounding
open PowerMarginLattice

variable {d L K m : ℕ} {A : ℝ}

lemma approximate (hK : 0 < K) (hL : (2:ℝ) ≤ L)
    (w : Point d) (hw : ‖w‖ ≤ 1) :
    ∃ y : Grid d L K, ‖vec y - w‖ ≤ √d/K := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hk₀ : (0:ℝ) < K := by positivity
  let z := fun i => ⌊(K:ℝ)*w i⌋
  let y := fun i => (z i : Axis L K)
  have h₁ (i) : |(z i:ℝ)/K - w i| ≤ 1/K := by
    rw [div_sub' hk₀.ne',abs_div, abs_of_pos hk₀]
    apply div_le_div_of_nonneg_right _ hk₀.le
    rw [abs_le]
    unfold z
    constructor <;> linarith [Int.floor_le (K*w i),Int.lt_floor_add_one (K*w i)]
  have h₂ (i) : |w i| ≤ 1 := by
    apply le_trans _ hw
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [sq_abs,EuclideanSpace.real_norm_sq_eq]
    exact single_le_sum (f := fun j => w j^2) (fun j _ => sq_nonneg _) (mem_univ i)
  have h₃ (i) : |(z i:ℝ)/K| ≤ L := by
    rw [abs_le]
    have hu := (div_le_one hk₀).mpr hk
    constructor <;> linarith [(abs_le.mp (h₁ i)).1,(abs_le.mp (h₁ i)).2,(abs_le.mp (h₂ i)).1,(abs_le.mp (h₂ i)).2]
  refine ⟨y,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [EuclideanSpace.real_norm_sq_eq,div_pow,sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _ : Fin d, (1/(K:ℝ))^2 := sum_le_sum fun i _ => by
      change (coord (z i : Axis L K) - w i)^2 ≤ _
      rw [coord_lift hK (h₃ i)]
      simpa using pow_le_pow_left₀ (abs_nonneg _) (h₁ i) 2
    _ = _ := by simp [div_eq_mul_inv]

lemma displacement (hK : 0 < K) (hL : (2:ℝ) ≤ L)
    (hA : 3 ≤ A) (hm : 1 ≤ m) {δ : ℝ} (hd : δ ≤ 1) (ht : A*m*√d ≤ K*δ)
    (w : Point d) (hw : ‖w‖ ≤ 2) :
    ∃ y : Grid d L K, ‖(A*m) • vec y - w‖ ≤ δ ∧ (A*m)*‖vec y‖ ≤ 3 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have ha : 3 ≤ A*m := by nlinarith
  have hp : 0 < A*m := by linarith
  have hw' : ‖(A*m)⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (A*m)⁻¹),inv_mul_le_iff₀ hp]
    linarith
  obtain ⟨y,hy⟩ := approximate hK hL _ hw'
  have h : ‖(A*m) • vec y - w‖ ≤ δ := by
    have hh := mul_le_mul_of_nonneg_left hy hp.le
    rw [← Real.norm_of_nonneg hp.le,← norm_smul,smul_sub,Real.norm_of_nonneg hp.le,smul_inv_smul₀ hp.ne'] at hh
    refine hh.trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [ht]
  refine ⟨y,h,?_⟩
  have := norm_sub_norm_le ((A*m) • vec y) w
  rw [norm_smul,Real.norm_of_nonneg hp.le] at this
  linarith

end LongTails.Proofs.PowerMarginRounding

end
