import LongTails.Proofs.PowerMarginExecution
import LongTails.Proofs.PowerMarginPrediction
import LongTails.Proofs.PowerMarginMatrix
import LongTails.Proofs.PowerMarginJoint

section

open scoped RealInnerProductSpace
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Setups.PowerMarginConvex

namespace LongTails.Proofs.PowerMarginTube
open ContinuousLinearMap

variable {n d : ℕ}

noncomputable def select (i : Fin n ↪ Fin d) : Point d →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun k => x (i k))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

lemma select_le (i : Fin n ↪ Fin d) (x : Point d) : ‖select i x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change (∑ j, x (i j) ^ 2) ≤ _
  rw [← Finset.sum_image (f := fun j => x j ^ 2) i.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

lemma extend_le (i : Fin n ↪ Fin d) (x : Point n) : ‖adjoint (select i) x‖ ≤ ‖x‖ := by
  refine ((adjoint (select i)).le_opNorm x).trans ?_
  rw [adjoint.norm_map]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (select i).opNorm_le_bound zero_le_one (fun y => by rw [one_mul]; exact select_le i y)

lemma adjoint_coord (i : Fin n ↪ Fin d) (x : Point n) (j : Fin d) :
    adjoint (select i) x j = ⟪select i (EuclideanSpace.single j 1),x⟫ := by
  simpa [EuclideanSpace.inner_single_left] using
    (adjoint_inner_right (select i) (EuclideanSpace.single j 1) x)

lemma select_extend (i : Fin n ↪ Fin d) (x : Point n) : select i (adjoint (select i) x) = x := by
  ext j
  change adjoint (select i) x (i j) = _
  have he : select i (EuclideanSpace.single (i j) 1) = EuclideanSpace.single j 1 := by
    ext k
    change EuclideanSpace.single (i j) (1:ℝ) (i k) = _
    simp [PiLp.single_apply]
  rw [adjoint_coord, he, EuclideanSpace.inner_single_left]
  simp

lemma select_other (i j : Fin n ↪ Fin d) (h : ∀ a b, i a ≠ j b) (x : Point n) :
    select i (adjoint (select j) x) = 0 := by
  ext a
  change adjoint (select j) x (i a) = 0
  have he : select j (EuclideanSpace.single (i a) 1) = 0 := by
    ext b
    change EuclideanSpace.single (i a) (1:ℝ) (j b) = 0
    simp [(h a b).symm]
  rw [adjoint_coord, he, inner_zero_left]

structure Split (d n : ℕ) where
  X : Point d →L[ℝ] Point n
  Y : Point d →L[ℝ] Point n
  left : ∀ z, ‖X z‖ ≤ ‖z‖
  right : ∀ z, ‖Y z‖ ≤ ‖z‖
  join : ∀ x y, ‖x‖ + ‖y‖ ≤ 1 → ∃ z : Ball d, X z.val = x ∧ Y z.val = y

lemma split_exists (hd : 2*n ≤ d) : Nonempty (Split d n) := by
  let i : Fin n ↪ Fin d := ⟨fun a => ⟨a.val,by omega⟩, by intro x y h; exact Fin.ext (congrArg (Fin.val (n := d)) h)⟩
  let j : Fin n ↪ Fin d := ⟨fun a => ⟨n+a.val,by omega⟩, by
    intro x y h
    have h' : n+x.val=n+y.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel h')⟩
  have h (a b) : i a ≠ j b := by
    intro he
    have : a.val = n+b.val := congrArg Fin.val he
    omega
  refine ⟨select i, select j, select_le i, select_le j, ?_⟩
  intro x y he
  let z := adjoint (select i) x + adjoint (select j) y
  have hz : z ∈ Ball d := mem_closedBall_zero_iff.mpr
    ((norm_add_le _ _).trans ((add_le_add (extend_le i x) (extend_le j y)).trans he))
  exact ⟨⟨z,hz⟩, by simp [z, select_extend, select_other i j h],
    by simp [z, select_extend, select_other j i (fun a b => (h b a).symm)]⟩

variable {p : Params}

noncomputable def residual (U : Split d n) (A : Point n →L[ℝ] Point n) : Point d →L[ℝ] Point n :=
  A.comp U.X - (4:ℝ) • U.Y

lemma residual_le (U : Split d n) {A : Point n →L[ℝ] Point n} (hA : ‖A‖ ≤ 1)
    (x : Point d) : ‖residual U A x‖ ≤ 5 * ‖x‖ := by
  change ‖A (U.X x) - (4:ℝ) • U.Y x‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  have hx := ((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)).trans (U.left x)
  linarith only [hx, U.right x]

noncomputable def valley (U : Split p.d n) (a : ℝ) (A : Point n →L[ℝ] Point n)
    (v : Point n) (z : Point p.d) :=
  max (a * ‖residual U A z‖ - 16*p.ε) (-(8*p.ε) * ⟪v,U.X z⟫)

lemma witness (hp : parameterRange p) (U : Split p.d n) (a : ℝ)
    {A : Point n →L[ℝ] Point n} (hA : ‖A‖ ≤ 1) {v : Point n} (hv : 1/3 ≤ ‖v‖) :
    ∃ z : Ball p.d, valley (p := p) U a A v z.val ≤ -(2*p.ε) := by
  have hpv : 0 < ‖v‖ := by linarith
  let x := (3/4:ℝ) • (‖v‖⁻¹ • v)
  let y := (1/4:ℝ) • A x
  have hx : ‖x‖ = 3/4 := by simp [x,norm_smul,inv_mul_cancel₀ hpv.ne']
  have hy : ‖y‖ ≤ 1/4 := by
    rw [show y = (1/4:ℝ) • A x from rfl, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    exact mul_le_of_le_one_right (by norm_num)
      (((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)).trans (by linarith))
  obtain ⟨z,hz,hz'⟩ := U.join x y (by linarith)
  have he : residual U A z.val = 0 := by
    change A (U.X z.val) - (4:ℝ) • U.Y z.val = _
    rw [hz, hz']
    simp [y, smul_smul]
  refine ⟨z, ?_⟩
  rw [valley, he, hz, norm_zero, max_le_iff]
  have hε := hp.2.2.2.2.2.2
  simp only [x,real_inner_smul_right,real_inner_self_eq_norm_sq,
    show ‖v‖⁻¹*‖v‖^2 = ‖v‖ by field_simp]
  constructor <;> linarith only [hε,mul_le_mul_of_nonneg_right hv hε.le]

lemma regularity (hp : parameterRange p) (U : Split p.d n)
    {a : ℝ} (he : 8*p.ε ≤ a) (hG : 5*a ≤ p.G)
    {A : Point n →L[ℝ] Point n} (hA : ‖A‖ ≤ 1) {v : Point n} (hv : ‖v‖ ≤ 1) :
    ConvexOn ℝ (Ball p.d) (valley (p := p) U a A v) ∧
      LipschitzOnWith p.G (valley (p := p) U a A v) (Ball p.d) := by
  have hε := hp.2.2.2.2.2.2
  have ha : 0 ≤ a := by linarith
  let F := valley (p := p) U a A v
  have h₁ x : a * ‖residual U A x‖ - 16*p.ε ≤ F x := le_max_left _ _
  have h₂ x : -(8*p.ε) * ⟪v,U.X x⟫ ≤ F x := le_max_right _ _
  constructor
  · refine ⟨convex_closedBall _ _, fun x _ y _ b c hb hc hbc => ?_⟩
    change F (b • x + c • y) ≤ b * F x + c * F y
    apply max_le
    · rw [map_add, map_smul, map_smul]
      have hn := norm_add_le (b • residual U A x) (c • residual U A y)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc] at hn
      linarith only [mul_le_mul_of_nonneg_left hn ha, mul_le_mul_of_nonneg_left (h₁ x) hb,
        mul_le_mul_of_nonneg_left (h₁ y) hc, congrArg (fun t : ℝ => t * (16*p.ε)) hbc]
    · rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      linarith only [mul_le_mul_of_nonneg_left (h₂ x) hb, mul_le_mul_of_nonneg_left (h₂ y) hc]
  have h (x y) : F x ≤ F y + p.G * ‖x-y‖ := by
    apply max_le
    · have hn := residual_le U hA (x-y)
      rw [map_sub] at hn
      have hh := (norm_sub_norm_le (residual U A x) (residual U A y)).trans hn
      linarith only [h₁ y, mul_le_mul_of_nonneg_left hh ha,
        mul_le_mul_of_nonneg_right hG (norm_nonneg (x-y))]
    · have hn := abs_real_inner_le_norm v (U.X (x-y))
      have hn := hn.trans (mul_le_of_le_one_left (norm_nonneg _) hv)
      have hh := (neg_le_abs _).trans (hn.trans (U.left _))
      rw [map_sub, inner_sub_right] at hh
      have he' : 8*p.ε ≤ p.G := by linarith
      linarith only [h₂ y, mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 8*p.ε),
        mul_le_mul_of_nonneg_right he' (norm_nonneg (x-y))]
  refine lipschitzOnWith_iff_norm_sub_le.mpr (fun x _ y _ => ?_)
  rw [Real.norm_eq_abs]
  have hh := h y x
  rw [norm_sub_rev] at hh
  change |F x - F y| ≤ _
  exact abs_le.mpr ⟨by linarith only [hh], by linarith only [h x y]⟩

lemma scalar_range {a b t e : ℝ} (he : 0 < e) (ha : 8*e ≤ a) (ht : t ∈ Set.Icc (0:ℝ) 5)
    (hb : |b| ≤ 1) :
    max (a*t-16*e) (-(8*e)*b) ∈ Set.Icc (-a) (5*a) := by
  have hn : 0 ≤ a := by linarith
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  constructor
  · exact le_max_of_le_right (by nlinarith only [ha, mul_le_mul_of_nonneg_left hb₂ he.le])
  · apply max_le
    · linarith only [he,mul_le_mul_of_nonneg_left ht.2 hn]
    · nlinarith only [ha, hn, mul_le_mul_of_nonneg_left hb₁ he.le]

lemma test_gap (hp : parameterRange p) (U : Split p.d n)
    {a : ℝ} {A : Point n →L[ℝ] Point n} {v : Point n} {z : Ball p.d}
    (hz : valley (p := p) U a A v z.val ≤ -(2*p.ε))
    (x : Ball p.d) (he : ⟪U.X x.val,v⟫ ≤ 1/16) :
    3/2*p.ε ≤ valley (p := p) U a A v x.val - valley (p := p) U a A v z.val := by
  rw [real_inner_comm] at he
  have hε := hp.2.2.2.2.2.2
  have ht : -(8*p.ε) * ⟪v,U.X x.val⟫ ≤ valley (p := p) U a A v x.val := le_max_right _ _
  linarith only [hz, ht, mul_le_mul_of_nonneg_left he hε.le]

end LongTails.Proofs.PowerMarginTube

end

section

open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Setups.PowerMarginConvex

namespace LongTails.Proofs.PowerMarginMasked

open PowerMarginLink PowerMarginExecution PowerMarginTube PowerMarginHistory

variable {p : Params} {n : ℕ}

structure Range (p : Params) (a : ℝ) : Prop where
  valid : parameterRange p
  lower : 8*p.ε ≤ a
  lipschitz : 5*a ≤ p.G
  window : 6*a ≤ p.ρ
  signal : p.κ * (6*a)^p.β ≤ 1/2
  transfer : Transfer p (power p)

variable {a : ℝ} (H : Range p a) (U : Split p.d n)

lemma point_unit (x : Ball p.d) : ‖U.X x.val‖ ≤ 1 :=
  (U.left _).trans (mem_closedBall_zero_iff.mp x.property)

lemma project {u : Point n} (hu : ‖u‖ ≤ 1) (x : Ball p.d) : |⟪u,U.X x.val⟫| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (point_unit U x))

include H in
lemma window_bound {A : Point n →L[ℝ] Point n} (hA : ‖A‖ ≤ 1)
    {u : Point n} (hu : ‖u‖ ≤ 1) (x y : Ball p.d) :
    |valley (p := p) U a A u x.val - valley (p := p) U a A u y.val| ≤ 6*a := by
  have ht z (hz : z ∈ Ball p.d) : ‖residual U A z‖ ≤ 5 :=
    (residual_le U hA z).trans (mul_le_of_le_one_right (by norm_num)
      (mem_closedBall_zero_iff.mp hz))
  have hr (z : Ball p.d) : valley (p := p) U a A u z.val ∈ Set.Icc (-a) (5*a) :=
    scalar_range H.valid.2.2.2.2.2.2 H.lower ⟨norm_nonneg _,ht z.val z.property⟩ (project U hu z)
  exact abs_le.mpr (by constructor <;> linarith [(hr x).1,(hr x).2,(hr y).1,(hr y).2])

noncomputable def reply (A : Point n →L[ℝ] Point n) (u : Point n) (z : Ball p.d × Ball p.d) :=
  (chance H.transfer (valley (p := p) U a A u) z : ℝ)

lemma reply_range {A : Point n →L[ℝ] Point n} (hA : ‖A‖ ≤ 1)
    {u : Point n} (hu : ‖u‖ ≤ 1) (z : Ball p.d × Ball p.d) :
    reply H U A u z ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have hk := H.valid.2.2.1
  have hb := H.valid.2.1.1
  have ht := window_bound H U hA hu z.1 z.2
  have hh := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht hb.le) hk.le).trans H.signal
  have hl := mul_nonneg hk.le (Real.rpow_nonneg
    (abs_nonneg (valley (p := p) U a A u z.1.val - valley (p := p) U a A u z.2.val)) p.β)
  unfold reply chance power
  simp only
  rw [ite_eq_left (ht.trans H.window)]
  split <;> constructor <;> linarith only [hl,hh]

def side (z : Ball p.d × Ball p.d) (b : Bool) : Ball p.d := if b then z.1 else z.2

open Real

lemma normalize_gap (hp : parameterRange p) {r x y h : ℝ} (hr : 0 < r) (hr' : r ≤ p.ρ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hh : |x-y| ≤ h) :
    |power p (r*x) - power p (r*y)| ≤ 2*p.κ*r^p.β*h^min p.β 1 := by
  let q : Params := {p with ρ := 1}
  have hq : parameterRange q := ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,
    ⟨one_pos,le_rfl⟩,hp.2.2.2.2.2⟩
  have hs (z : ℝ) (hz : |z| ≤ 1) : power p (r*z) = r^p.β * power q z := by
    have h₁ := (mul_le_of_le_one_right hr.le hz).trans hr'
    have h₂ : r*z < 0 ↔ z < 0 := by simpa using (show r*z < r*0 ↔ z < 0 from mul_lt_mul_iff_right₀ hr)
    simp only [power,q,abs_mul,abs_of_pos hr,ite_eq_left h₁,ite_eq_left hz,h₂,
      mul_rpow hr.le (abs_nonneg _)]
    split <;> ring
  rw [hs _ hx,hs _ hy,← mul_sub,abs_mul,abs_of_pos (rpow_pos_of_pos hr _)]
  exact (mul_le_mul_of_nonneg_left (power_continuity hq hx hy hh)
    (rpow_pos_of_pos hr p.β).le).trans_eq (by simp only [q]; ring)

noncomputable def strength (p : Params) (a : ℝ) := p.κ * (6*a)^(p.β - min p.β 1)

include H in
lemma strength_pos : 0 < strength p a := by
  have hk := H.valid.2.2.1
  have ha : 0 < a := by linarith only [H.lower,H.valid.2.2.2.2.2.2]
  unfold strength
  positivity

include H in
lemma local_change {x y h : ℝ} (hx : |x| ≤ 6*a) (hy : |y| ≤ 6*a) (hd : |x-y| ≤ h) :
    |power p x - power p y| ≤ 2 * strength p a * h ^ min p.β 1 := by
  have ha : 0 < 6*a := by linarith only [H.lower,H.valid.2.2.2.2.2.2]
  have hs (z : ℝ) (hz : |z| ≤ 6*a) : |z/(6*a)| ≤ 1 := by
    rw [abs_div, abs_of_pos ha, div_le_one ha]
    exact hz
  have hh : |x/(6*a) - y/(6*a)| ≤ h/(6*a) := by
    rw [← sub_div,abs_div,abs_of_pos ha]
    exact div_le_div_of_nonneg_right hd ha.le
  have hu := normalize_gap H.valid ha H.window (hs x hx) (hs y hy) hh
  rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ ha.ne',div_rpow ((abs_nonneg _).trans hd) ha.le] at hu
  refine hu.trans_eq ?_
  rw [strength, rpow_sub ha]
  ring

lemma reply_change {A B : Point n →L[ℝ] Point n} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {u v : Point n} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (z : Ball p.d × Ball p.d)
    {c : ℝ} (hc : ∀ j, |valley (p := p) U a A u (side z j).val -
      valley (p := p) U a B v (side z j).val| ≤ c) :
    |reply H U A u z - reply H U B v z| ≤ strength p a * (2*c) ^ min p.β 1 := by
  have hx := window_bound H U hA hu z.1 z.2
  have hy := window_bound H U hB hv z.1 z.2
  have h₁ := hc true
  have h₂ := hc false
  simp only [side, ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
  have hh := local_change H hx hy (h := 2*c) (abs_le.mpr (by
    constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]))
  unfold reply chance
  simp only
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2])

lemma matrix_change {A B : Point n →L[ℝ] Point n} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {u : Point n} (hu : ‖u‖ ≤ 1) (z : Ball p.d × Ball p.d) {τ : ℝ}
    (hc : ∀ j, |‖residual U A (side z j).val‖ - ‖residual U B (side z j).val‖| ≤ 32*τ) :
    |reply H U A u z - reply H U B u z| ≤ strength p a * (2*(a*(32*τ))) ^ min p.β 1 := by
  apply reply_change H U hA hB hu hu
  intro j
  have he := H.valid.2.2.2.2.2.2
  have ha : 0 ≤ a := by linarith only [he,H.lower]
  have h := mul_le_mul_of_nonneg_left (hc j) ha
  rw [← abs_of_nonneg ha, ← abs_mul, abs_of_nonneg ha, abs_le, mul_sub] at h
  unfold valley
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [h.1,h.2]

noncomputable def probe (s : ℝ) (x : Ball p.d) : Point n × Point n :=
  (U.X x.val, (4*s) • U.Y x.val)

include H in
lemma near {s r : ℝ} (hs : 0 < s) (hr : 96*p.ε*s ≤ a*r*Real.sqrt n)
    (W : Point n →L[ℝ] Point n) (x : Ball p.d)
    (ht : a * ‖residual U (s⁻¹ • W) x.val‖ ≤ 24*p.ε) : hits W r (probe U s x) := by
  have ha : 0 < a := by linarith only [H.lower,H.valid.2.2.2.2.2.2]
  refine ⟨point_unit U x, ?_⟩
  change ‖W (U.X x.val) - (4*s) • U.Y x.val‖ ≤ _
  have hh : W (U.X x.val) - (4*s) • U.Y x.val = s • residual U (s⁻¹ • W) x.val := by
    change _ = s • (s⁻¹ • W (U.X x.val) - (4:ℝ) • U.Y x.val)
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, smul_smul, mul_comm s]
  rw [hh,norm_smul,Real.norm_of_nonneg hs.le]
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [hr,mul_le_mul_of_nonneg_left ht hs.le]

lemma sign_change {s r : ℝ} (hs : 0 < s) (hr : 96*p.ε*s ≤ a*r*Real.sqrt n)
    (W : Point n →L[ℝ] Point n) (hW : ‖s⁻¹ • W‖ ≤ 1) {u v : Point n}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (z : Ball p.d × Ball p.d) {η : ℝ} (hη : 0 ≤ η)
    (hc : ∀ j, hits W r (probe U s (side z j)) → |⟪u-v,U.X (side z j).val⟫| ≤ η) :
    |reply H U (s⁻¹ • W) u z - reply H U (s⁻¹ • W) v z| ≤
      strength p a * (2*(8*p.ε*η)) ^ min p.β 1 := by
  have he := H.valid.2.2.2.2.2.2
  apply reply_change H U hW hW hu hv
  intro j
  unfold valley
  by_cases ht : a * ‖residual U (s⁻¹ • W) (side z j).val‖ ≤ 24*p.ε
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
    rw [← mul_sub, ← inner_sub_left, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 8*p.ε)]
    exact mul_le_mul_of_nonneg_left (hc j (near H U hs hr W _ ht)) (by positivity)
  · have hh w (hw : ‖w‖ ≤ 1) : -(8*p.ε) * ⟪w,U.X (side z j).val⟫ ≤
        a * ‖residual U (s⁻¹ • W) (side z j).val‖ - 16*p.ε := by
      nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp (project U hw (side z j))).1 he.le, ht]
    rw [max_eq_left (hh u hu), max_eq_left (hh v hv), sub_self, abs_zero]
    positivity

end LongTails.Proofs.PowerMarginMasked

end
