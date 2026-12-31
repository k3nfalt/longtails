import LongTails.Proofs.PowerMarginCalibration
import LongTails.Proofs.PowerMarginCone
import LongTails.Proofs.PowerMarginSeparation

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginWindow

open PowerMarginTrials PowerMarginBatch PowerMarginSlope PowerMarginSeparation PowerMarginSensitivity
open PowerMarginLocal PowerMarginCalibration PowerMarginContrast PowerMarginTranslation PowerMarginRay
open PowerMarginDensity PowerMarginLattice PowerMarginIsotropy DuelingReferenceDrift

variable {d L K m : ℕ} {A δ σ τ T κ β H a r l t e η : ℝ}
variable {x y : Ball d} {f : Point d → ℝ} {ψ : ℝ → ℝ} {p : Kernel (Pair d)}

structure GridData (d L K m : ℕ) (A δ σ τ T : ℝ) : Prop extends Mesh d L K m A δ where
  fine_tol : δ ≤ 1/16
  pos : 0 < σ
  thin : σ*(√d*L) ≤ 1/2
  tail : 0 ≤ T
  radius : 0 < τ
  rad_le : τ ≤ 1
  ratio : τ*(1+16*T) ≤ σ
  rare : m*(64 * exp (-(2*(1/(8*L)*T)))) ≤ δ

def Narrow (L K : ℕ) (σ : ℝ) (f : Point d → ℝ) (x : Ball d) (B : ℝ) : Prop := by
  classical
  exact 9/10 ≤ ∑ i : Grid d L K, if f (σ • vec i) ≤ f x.val+B ∧
    f (-(σ • vec i)) ≤ f x.val+B then prob i else 0

structure Ready (a r l : ℝ) (f : Point d → ℝ) (x y : Ball d) : Prop where
  pos : 0 < r
  cap : r ≤ 2
  time : l ∈ Set.Icc (0:ℝ) (3/4)
  high : f x.val+r ≤ path f x y (3/4)
  cut : path f x y l - f x.val ∈ Set.Icc (a*(a*r)) (2*(a*r))

variable (M : Model p f ψ κ β H) (R : Response κ β H a)
variable (G : GridData d L K m A δ σ τ T)

lemma inside_half {σ' : ℝ} (h : 0 < σ') (hs : σ'*(√d*L) ≤ 1/2) (i : Grid d L K) :
    ‖σ' • vec i‖ ≤ 1/2 := by
  rw [norm_smul,Real.norm_of_nonneg h.le]
  exact (mul_le_mul_of_nonneg_left (vec_le i) h.le).trans hs

include G in
lemma inner_half (i : Grid d L K) : ‖τ • vec i‖ ≤ 1/2 := by
  have h : τ ≤ σ := by linarith only [G.ratio,mul_nonneg G.radius.le G.tail]
  exact inside_half G.radius ((mul_le_mul_of_nonneg_right h (by positivity)).trans G.thin) i

include G M in
lemma typical {B : ℝ} (h : Narrow L K σ f x B) :
    ∃ b : Grid d L K → ℝ, (∀ i, 0 ≤ b i) ∧ m*(∑ i, prob i*b i) ≤ δ ∧
      ∀ i, b i < 4 → f (τ • vec i) ≤ f x.val+B ∧ f (-(τ • vec i)) ≤ f x.val+B := by
  classical
  let g := fun i : Grid d L K => f (σ • vec i) ≤ f x.val+B ∧ f (-(σ • vec i)) ≤ f x.val+B
  have hg : 9/10 ≤ ∑ i, if g i then prob i else 0 := h
  have hh (i) (hi : g i) (s : ℝ) (hs : |s| = 1) : (s*σ) • vec i ∈ Ball d ∧
      f ((s*σ) • vec i) ≤ f 0 + (f x.val+B-f 0) := by
    rw [add_sub_cancel, mul_smul]
    have hv := inside_half G.pos G.thin i
    rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp hs with rfl|rfl
    · rw [one_smul]
      exact ⟨mem_ball (by linarith),hi.1⟩
    · rw [neg_one_smul]
      exact ⟨mem_ball (by rw [norm_neg]; linarith),hi.2⟩
  have ht := probe_tail G.toMesh G.fine_tol hg M.convex M.lip G.pos hh G.radius
    (fun i => by linarith only [inner_half G i]) G.tail G.ratio
  rw [add_sub_cancel] at ht
  let q := fun i : Grid d L K => if f x.val+B < f (τ • vec i) then (4:ℝ) else 0
  have qn (i) : 0 ≤ q i := by unfold q; split <;> norm_num
  refine ⟨fun i => q i+q (-i),fun i => add_nonneg (qn _) (qn _),?_,?_⟩
  · have hq (i) : prob i*q i = 4*(if f x.val+B < f (τ • vec i) then prob i else 0) := by
      unfold q; split <;> ring
    have hneg (i : Grid d L K) : prob (-i) = prob i := by
      rw [ratio i (-i),vec_neg_norm]; simp
    have he := Equiv.sum_comp (Equiv.neg (Grid d L K)) (fun i => prob i*q i)
    simp only [Equiv.neg_apply,hneg] at he
    simp only [mul_add,sum_add_distrib,he]
    simp_rw [hq]
    rw [← mul_sum]
    linarith only [G.rare,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) m)]
  · intro i hi
    have he (j) (hj : q j < 4) : f (τ • vec j) ≤ f x.val+B := by
      unfold q at hj
      split at hj
      · linarith
      · exact le_of_not_gt (by assumption)
    have hh' := he (-i) (by linarith only [hi,qn i])
    rw [vec_neg G.grid,smul_neg] at hh'
    exact ⟨he i (by linarith only [hi,qn (-i)]),hh'⟩

include G M R in
lemma window (D : Ready a r l f x y) (P : Narrow L K σ f x (2*r/a))
    {w z : Point d} (hw : w ∈ Ball d) (hz : z ∈ Ball d)
    (ht : 0 < t) (ht' : t ≤ 1/2) (he : 0 < e) (hd : δ ≤ e)
    (W : Grid d L K → Point d) (hW : ∀ i, W i = (1-t) • w + t • (τ • vec i))
    (hgood : ∀ i, f (τ • vec i) ≤ f x.val+2*r/a → f (-(τ • vec i)) ≤ f x.val+2*r/a →
      f z+4*e ≤ f (W i) ∧ t*(f (τ • vec i)-f (W i)) ≤ e ∧ |f (W i)-f x.val|+δ ≤ a^2*r/2)
    (hη : η ≤ 1) (hη' : 2*η ≤ t*τ*e*(a*r)) (hd' : 8*A*δ ≤ η) :
    η ≤ ⟪mean (fieldAt p x y l W),w-z⟫ := by
  have hI (i) : ‖W i‖ < 1 := by
    rw [hW]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg (by linarith : 0 ≤ 1-t)]
    linarith only [ht,mul_le_mul_of_nonneg_left (inner_half G i) ht.le,
      mul_le_mul_of_nonneg_left (norm_ball hw) (by linarith : 0 ≤ 1-t)]
  obtain ⟨b,hb,hb₁,hb₂⟩ := typical M G P
  refine signal G.toMesh (by simp : ((1:NNReal):ℝ) ≤ 1) M.convex M.lip hw hz ht ht'
    G.radius G.rad_le he hd W hW hI (r := a^2*r/2) (a := f x.val) (mul_pos R.pos D.pos)
    b hb hb₁ ?_ _ (field_bound p) ?_ hη hη' hd'
  · intro i hi
    exact ⟨mem_ball (by linarith [inner_half G i]),hgood i (hb₂ i hi).1 (hb₂ i hi).2⟩
  · intro i j hi hj hij
    have h := contrast M R x y D.pos D.cap D.time D.high D.cut (retract (W i)) (retract (W j))
    rw [retract_eq (mem_ball (hI i).le),retract_eq (mem_ball (hI j).le)] at h
    exact h hi hj hij

end LongTails.Proofs.PowerMarginWindow

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginMixture

open PowerMarginWindow PowerMarginTrials PowerMarginBatch PowerMarginSlope
open PowerMarginLocal PowerMarginCalibration DuelingReferenceDrift

variable {d L K m : ℕ} {A δ σ τ T κ β H a r l t e η : ℝ}
variable {x y : Ball d} {f : Point d → ℝ} {ψ : ℝ → ℝ} {p : Kernel (Pair d)}

lemma line_upper (hf : ConvexOn ℝ (Ball d) f) (x y : Ball d)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    f (line x y s).val ≤ (1-s)*f x.val + s*f y.val := by
  rw [line_eq x y hs]
  exact hf.2 x.property y.property (sub_nonneg.mpr hs.2) hs.1 (by ring)

lemma compose (x y : Ball d) {s v : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) :
    line x (line x y s) v = line x y (s*v) := by
  ext1
  have hh : s*v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hs.1 hv.1,(mul_le_of_le_one_left hv.1 hs.2).trans hv.2⟩
  rw [line_eq _ _ hv,line_eq _ _ hs,line_eq _ _ hh]
  module

lemma combine (hf : ConvexOn ℝ (Ball d) f) (x : Ball d)
    {w U : Point d} (hw : w ∈ Ball d) (hu : U ∈ Ball d)
    (ht : 0 < t) (ht' : t ≤ 1/2)
    (h₀ : f w ≤ f x.val+a^2*r/4)
    (h₁ : f U ≤ f x.val+2*r/a)
    (h₂ : f (-U) ≤ f x.val+2*r/a)
    (h₃ : f x.val-e ≤ f (((1-t)/(1+t)) • w))
    (he : 0 < e) (hb : t*(2*r/a) ≤ e/4)
    (hd : δ ≤ e) (hs : 16*e ≤ a^2*r) :
    let q := (1-t) • w + t • U
    f x.val-2*e ≤ f q ∧ t*(f U-f q) ≤ 2*e ∧ |f q-f x.val|+δ ≤ a^2*r/2 := by
  intro q
  have hp : 0 < 1+t := by linarith
  have hq : q ∈ Ball d := convex_ball hw hu ht.le (by linarith)
  have hu' : -U ∈ Ball d := mem_ball (by rw [norm_neg]; exact norm_ball hu)
  have hz : 1/(1+t)+t/(1+t)=1 := by field_simp
  have ht₁ := hf.2 hq hu' (by positivity : 0 ≤ 1/(1+t)) (by positivity : 0 ≤ t/(1+t)) hz
  rw [show (1/(1+t)) • q + (t/(1+t)) • -U = ((1-t)/(1+t)) • w by
    unfold q
    simp only [smul_add,smul_smul,smul_neg]
    rw [show 1/(1+t)*t = t/(1+t) by ring,show 1/(1+t)*(1-t) = (1-t)/(1+t) by ring]
    abel] at ht₁
  simp only [smul_eq_mul] at ht₁
  have ht₂ := h₃.trans ht₁
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,le_div_iff₀ hp] at ht₂
  have hlo : f x.val-2*e ≤ f q := by
    linarith only [ht₂,mul_le_mul_of_nonneg_left h₂ ht.le,hb,mul_le_mul_of_nonneg_right ht' he.le,he]
  have hhi : f q ≤ f x.val+a^2*r/4+e/4 := by
    have ht₃ : f q ≤ (1-t)*f w + t*f U := hf.2 hw hu (by linarith) ht.le (by ring)
    linarith only [ht₃,mul_le_mul_of_nonneg_left h₀ (by linarith : 0 ≤ 1-t),
      mul_le_mul_of_nonneg_left h₁ ht.le,hb,mul_nonneg ht.le (by linarith : 0 ≤ a^2*r)]
  refine ⟨hlo,?_,?_⟩
  · linarith only [hb,he,mul_le_mul_of_nonneg_left hlo ht.le,mul_le_mul_of_nonneg_left h₁ ht.le,
      mul_le_mul_of_nonneg_right ht' he.le]
  · rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith only [hlo,hhi,hs,hd,he]

variable (M : Model p f ψ κ β H) (R : Response κ β H a)
variable (G : GridData d L K m A δ σ τ T)

include M R G in
lemma direction (D : Ready a r l f x y) (P : Narrow L K σ f x (2*r/a))
    {w z : Point d} (hw : w ∈ Ball d) (hz : z ∈ Ball d)
    (ht : 0 < t) (ht' : t ≤ 1/2)
    (h₀ : f w ≤ f x.val+a^2*r/4)
    (h₃ : f x.val-e ≤ f (((1-t)/(1+t)) • w))
    (he : 0 < e) (hb : t*(2*r/a) ≤ e/4)
    (hd : δ ≤ e) (hs : 16*e ≤ a^2*r)
    {b : ℝ} (he' : 2*e ≤ b) (h₄ : f z+6*b ≤ f x.val)
    (W : Grid d L K → Point d) (hW : ∀ i, W i = (1-t) • w + t • (τ • vec i))
    (hη : η ≤ 1) (hη' : 2*η ≤ t*τ*b*(a*r)) (hd' : 8*A*δ ≤ η) :
    η ≤ ⟪mean (fieldAt p x y l W),w-z⟫ := by
  refine window M R G D P hw hz ht ht' (by linarith : 0 < b) (by linarith) W hW ?_ hη hη' hd'
  intro i h₁ h₂
  have hu : τ • vec i ∈ Ball d := mem_ball (by linarith [inner_half G i])
  obtain ⟨hlo,ht₁,hs₁⟩ := combine M.convex x hw hu ht ht' h₀ h₁ h₂ h₃ he hb hd hs
  rw [hW]
  exact ⟨by linarith only [hlo,he',he,h₄],ht₁.trans he',hs₁⟩

end LongTails.Proofs.PowerMarginMixture

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBoost

open PowerMarginWindow PowerMarginTrials PowerMarginBatch PowerMarginSlope PowerMarginMixture
open PowerMarginLocal PowerMarginCalibration DuelingReferenceDrift PowerMarginCone

variable {d L K m : ℕ} {A δ σ τ T κ β H a r l Δ : ℝ}
variable {x y z : Ball d} {f : Point d → ℝ} {ψ : ℝ → ℝ} {p : Kernel (Pair d)}

lemma pow_le {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/64) (n : ℕ) :
    a^(n+1) ≤ a := by
  rw [pow_succ]
  exact mul_le_of_le_one_left ha.le (pow_le_one₀ ha.le (by linarith))

structure Early (x z : Ball d) (f : Point d → ℝ) (a r Δ δ τ A : ℝ) : Prop where
  center : x.val = 0
  gap : f z.val+Δ ≤ f x.val
  scale : r ≤ a^3*Δ
  pos : 0 < Δ
  small : Δ ≤ 1
  precision : δ ≤ a^3*r
  error : 8*A*δ ≤ a^4*τ*r^2/256

variable (M : Model p f ψ κ β H) (R : Response κ β H a)
variable (G : GridData d L K m A δ σ τ T)
variable (D : Ready a r l f x y) (P : Narrow L K σ f x (2*r/a))

variable {W : Grid d L K → Point d} (hW : ∀ i, W i = (a^4/8) • (τ • vec i))
variable (E : Early x z f a r Δ δ τ A)

include R E in
lemma small : r/a ≤ Δ/4096 := by
  have ha := R.pos
  rw [div_le_iff₀ ha]
  linarith only [E.scale,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le R.small 2)
    (mul_pos ha E.pos).le]

include M R G D P hW E in
lemma uphill (v : Ball d) (b : ℝ) (hb : 2*a^3*r ≤ b)
    (hv : f v.val + 6*b ≤ f x.val) {η : ℝ}
    (hη : η ≤ 1) (hs : 2*η ≤ (a^4/8)*τ*b*(a*r)) (he : 8*A*δ ≤ η) :
    η ≤ ⟪mean (fieldAt p x y l W),x.val-v.val⟫ := by
  have ha := R.pos
  have hr := D.pos
  have hu : a^4 ≤ a := pow_le ha R.small 3
  refine direction M R G D P x.property v.property (by positivity) (by linarith [R.small] : a^4/8 ≤ 1/2)
    (by linarith only [show 0 < a^2*r by positivity]) ?_ (by positivity : 0 < a^3*r)
    ?_ E.precision ?_ (by linarith only [hb]) hv W (fun i => by rw [E.center,smul_zero,zero_add,hW]) hη hs he
  · rw [E.center,smul_zero]; exact sub_le_self _ (by positivity)
  · field_simp; norm_num
  · linarith only [mul_le_mul_of_nonneg_right R.small (show 0 ≤ a^2*r by positivity),
      show 0 < a^2*r by positivity]

include M R G D P hW E in
lemma magnitude :
    a^5*τ*Δ*r/256 ≤ ‖mean (fieldAt p x y l W)‖ := by
  have ha := R.pos
  have hr := D.pos
  have hτ := G.radius
  have hΔ := E.pos
  have ht : a^5 ≤ a := pow_le ha R.small 4
  have h₀ : r ≤ a*Δ := E.scale.trans (mul_le_mul_of_nonneg_right (show a^3 ≤ a from pow_le ha R.small 2) hΔ.le)
  have hr' : r ≤ Δ := h₀.trans (mul_le_of_le_one_left hΔ.le (by linarith [R.small]))
  have h₁ : a^5*τ*Δ*r/256 ≤ 1 := by
    have hu : a^5*τ*Δ*r ≤ 1*1*1*1 := by
      have := E.small
      have := G.rad_le
      have hh : a^5 ≤ 1 := by linarith [R.small]
      have : r ≤ 1 := hr'.trans E.small
      gcongr
    linarith
  have h₂ : 8*A*δ ≤ a^5*τ*Δ*r/256 := by
    linarith only [E.error,mul_le_mul_of_nonneg_left h₀ (show 0 ≤ a^4*τ*r by positivity)]
  have h₃ : 2*a^3*r ≤ Δ/8 := by
    linarith only [mul_le_mul_of_nonneg_right (show a^3 ≤ a from pow_le ha R.small 2) hr.le,
      mul_le_mul_of_nonneg_right R.small hr.le,hr',hΔ]
  have hh := uphill M R G D P hW E z _ h₃ (by linarith only [E.gap,hΔ])
    h₁ (by linarith only [show 0 < a^5*τ*Δ*r by positivity]) h₂
  rw [E.center,zero_sub] at hh
  exact hh.trans ((real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (by rw [norm_neg]; exact norm_ball z.property)))

include M R G D P hW E in
lemma shallow (v : Ball d) (hv : f (line x v (1/4)).val - f x.val ≤ 2*r/a) :
    let g := mean (fieldAt p x y l W)
    ⟪v.val,g⟫ ≤ 128*r/(a*Δ)*‖g‖ := by
  intro g
  have ha := R.pos
  have hr := D.pos
  have hτ := G.radius
  have hΔ := E.pos
  let θ := 16*r/(a*Δ)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ ≤ 1/2 := by
    unfold θ
    rw [div_le_iff₀ (by positivity)]
    have hh := (div_le_iff₀ ha).mp (small R E)
    linarith only [hh,mul_pos ha hΔ]
  have hθ₀ : θ*Δ = 16*(r/a) := by unfold θ; field_simp
  let w := line (line x v (1/4)) z θ
  have hw : f w.val + 6*(r/a) ≤ f x.val := by
    have h₀ := line_upper M.convex (line x v (1/4)) z (show θ ∈ Set.Icc (0:ℝ) 1 from ⟨hθ.le,by linarith⟩)
    unfold w
    rw [show 2*r/a = 2*(r/a) by ring] at hv
    linarith only [h₀,mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1-θ),
      mul_le_mul_of_nonneg_left E.gap hθ.le,hθ₀,mul_pos hθ (div_pos hr ha),div_pos hr ha]
  have hb : 2*a^3*r ≤ r/a := by
    field_simp
    linarith only [show a^4 ≤ a from pow_le ha R.small 3,R.small]
  have hsmall : a^4*τ*r^2/256 ≤ 1 := by
    have ht : a^4*τ*r^2 ≤ 1*1*2^2 := by
      have hh : a^4 ≤ 1 := by linarith [show a^4 ≤ a from pow_le ha R.small 3,R.small]
      have := G.rad_le
      have := D.cap
      gcongr
    linarith
  have hi := uphill M R G D P hW E w _ hb hw hsmall (by
    field_simp; norm_num) E.error
  have hi' : 0 ≤ ⟪g,x.val-w.val⟫ := (by positivity : 0 ≤ a^4*τ*r^2/256).trans hi
  unfold w at hi'
  rw [line_eq _ _ (show θ ∈ Set.Icc (0:ℝ) 1 from ⟨hθ.le,by linarith⟩),
    line_eq _ _ (by constructor <;> norm_num : (1/4:ℝ) ∈ Set.Icc (0:ℝ) 1),E.center,
    smul_zero,zero_add,zero_sub,inner_neg_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm v.val g] at hi'
  have hz := (abs_real_inner_le_norm g z.val).trans (mul_le_of_le_one_right
    (norm_nonneg _) (norm_ball z.property))
  rw [show 128*r/(a*Δ) = 8*θ by unfold θ; ring]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-θ)
  linarith only [hi',mul_nonneg hθ.le (show 0 ≤ ‖g‖+⟪g,z.val⟫ by linarith [(abs_le.mp hz).1]),
    mul_le_mul_of_nonneg_right hθ' (show 0 ≤ θ*‖g‖ by positivity)]

end LongTails.Proofs.PowerMarginBoost

end
