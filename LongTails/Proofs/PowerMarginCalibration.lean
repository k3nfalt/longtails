import LongTails.Proofs.PowerMarginLink
import LongTails.Proofs.PowerMarginTrials
import LongTails.Proofs.DuelingReferenceSampling
import LongTails.Proofs.PowerMarginStep
import LongTails.Algorithms.PowerMarginEscalation
import LongTails.Proofs.PowerMarginDescent
import LongTails.Proofs.PowerMarginChord

section

open MeasureTheory Set
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball score)
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginProfile

open PowerMarginTrials DuelingReferenceSampling DuelingReferenceDrift
variable {d : ℕ} {G : NNReal} {f : Point d → ℝ}

lemma selector (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d)) :
    ∃ (x : ℝ → Ball d) (z : Ball d), Measurable x ∧
      ∀ y w : Ball d, f w.val ≤ f y.val →
        f (x (f y.val-f w.val)).val-f z.val = f y.val-f w.val := by
  have hb : (Ball d).Nonempty := ⟨0,by simp [Ball]⟩
  obtain ⟨u,hu,hu'⟩ := (isCompact_closedBall (0:Point d) 1).exists_isMinOn hb hl.continuousOn
  obtain ⟨v,hv,hv'⟩ := (isCompact_closedBall (0:Point d) 1).exists_isMaxOn hb hl.continuousOn
  let F := fun t : ℝ => (1-t) • u+t • v
  have hF (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : F t ∈ Ball d :=
    hf.1 hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let H := f ∘ F
  have hh : ConvexOn ℝ (Icc (0:ℝ) 1) H := by
    have he : F = ⇑(AffineMap.lineMap u v (k := ℝ)) := by
      funext t; rw [AffineMap.lineMap_apply_module]
    unfold H
    rw [he]
    refine (hf.comp_affineMap _).subset ?_ (convex_Icc _ _)
    exact fun t ht => by rw [mem_preimage,← he]; exact hF t ht
  have he : H 0 = f u := by simp [H,F]
  have hc : ContinuousOn H (Icc (0:ℝ) 1) :=
    hl.continuousOn.comp (by unfold F; fun_prop) hF
  have h₀ : f u ≤ f v := hu' hv
  have hx (r : Icc (f u) (f v)) : ∃ t ∈ Icc (0:ℝ) 1, H t = r.val := by
    apply intermediate_value_Icc zero_le_one hc
    simp [H,F]
  choose s hs ht using hx
  have hm : Monotone s := by
    intro a b hab
    rcases hab.eq_or_lt with h|h
    · rw [h]
    by_contra! h'
    have hb₀ : 0 < s b := lt_of_le_of_ne (hs b).1 fun he₀ => by
      have := ht b
      rw [← he₀,he] at this
      exact (not_le.mpr (show a.val < b.val from h)) (this ▸ a.property.1)
    have ha₀ := hb₀.trans h'
    have hi := hh.secant_mono (left_mem_Icc.mpr zero_le_one) (hs b) (hs a)
      hb₀.ne' ha₀.ne' h'.le
    rw [ht,ht,he,sub_zero,sub_zero,div_le_div_iff₀ hb₀ ha₀] at hi
    nlinarith only [hi,mul_pos (sub_pos.mpr (show a.val < b.val from h)) hb₀,
      mul_nonneg (sub_nonneg.mpr b.property.1) (sub_nonneg.mpr h'.le)]
  let r := fun w : ℝ => Set.projIcc (f u) (f v) h₀ (w+f u)
  have hr : Measurable r := ((continuous_projIcc).comp
    (continuous_id.add continuous_const)).measurable
  refine ⟨fun w => retract (F (s (r w))),⟨u,hu⟩,measurable_retract.comp
    ((show Measurable F by unfold F; fun_prop).comp (hm.measurable.comp hr)),?_⟩
  intro y w h
  dsimp only
  rw [retract_eq (hF _ (hs _))]
  change H _ - f u = _
  rw [ht]
  have hi : f y.val-f w.val+f u ∈ Icc (f u) (f v) :=
    ⟨by linarith,by linarith [show f u ≤ f w.val from hu' w.property, show f y.val ≤ f v from hv' y.property]⟩
  unfold r
  rw [Set.projIcc_of_mem h₀ hi]
  simp

lemma representative (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    {ψ : ℝ → ℝ} (hm : Measurable (fun q : Ball d × Ball d => ψ (f q.1.val-f q.2.val))) :
    ∃ φ : ℝ → ℝ, Measurable φ ∧ ∀ x y : Ball d, φ (f x.val-f y.val) = ψ (f x.val-f y.val) := by
  obtain ⟨X,z,hX,he⟩ := selector hf hl
  let Q := fun q : Ball d × Ball d => ψ (f q.1.val-f q.2.val)
  refine ⟨fun r => if 0 ≤ r then Q (X r,z) else Q (z,X (-r)),
    Measurable.ite measurableSet_Ici (hm.comp (hX.prodMk measurable_const))
      (hm.comp (measurable_const.prodMk (hX.comp measurable_neg))),?_⟩
  intro x y
  dsimp only [Q]
  split
  next h => rw [he x y (sub_nonneg.mp h)]
  next h =>
    rw [neg_sub,← neg_sub (f (X _).val) (f z.val),he y x (by linarith),neg_sub]

end LongTails.Proofs.PowerMarginProfile

end

section

open MeasureTheory LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Ball Point score)
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginLocal

open PowerMarginTrials PowerMarginSchedule PowerMarginProfile PowerMarginLink

structure Model {d : ℕ} (p : Kernel (Pair d)) (f : Point d → ℝ)
    (ψ : ℝ → ℝ) (κ β K : ℝ) : Prop where
  convex : ConvexOn ℝ (Ball d) f
  lip : LipschitzOnWith 1 f (Ball d)
  measurable : Measurable ψ
  odd : ∀ x y : Ball d, ψ (f x.val-f y.val) = -ψ (f y.val-f x.val)
  bound : ∀ x y : Ball d, |ψ (f x.val-f y.val)| ≤ 1
  power : ∀ x y : Ball d, f y.val < f x.val →
    κ*(f x.val-f y.val)^β ≤ ψ (f x.val-f y.val) ∧ ψ (f x.val-f y.val) ≤ K*(f x.val-f y.val)^β
  law : ∀ q : I → Pair d, Measurable q →
    (p q:ℝ)-p (fun i => ((q i).2,(q i).1)) =
      ∫ i : I, ψ (f (q i).1.val - f (q i).2.val)

variable {d : ℕ} {p : Kernel (Pair d)} {f : Point d → ℝ} {ψ : ℝ → ℝ} {κ β K : ℝ}

lemma at_pair (M : Model p f ψ κ β K) (x y : Ball d) :
    bias p x y = ψ (f x.val-f y.val) := by
  simpa [bias] using M.law (fun _ => (x,y)) measurable_const

lemma zero (M : Model p f ψ κ β K) : ψ 0 = 0 := by
  let x := LongTails.Algorithms.DuelingReferenceDescent.retract (0 : Point d)
  have h := M.odd x x
  rw [sub_self] at h
  linarith only [h]

end LongTails.Proofs.PowerMarginLocal

end

section

open Real LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginRay
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginCalibration

open Trial PowerMarginTrials PowerMarginLocal PowerMarginConfidence PowerMarginVotes
open PowerMarginWalk PowerMarginDraw PowerMarginSchedule DuelingReferenceDrift

variable {d n : ℕ} {p : Kernel (Pair d)} {f : Point d → ℝ} {ψ : ℝ → ℝ} {κ β K a r e : ℝ}
variable (M : Model p f ψ κ β K)

structure Response (κ β K a : ℝ) : Prop where
  small : a ≤ 1/64
  pos : 0 < a
  lower : 1 < β
  upper : β ≤ 2
  margin : 16*a ≤ κ
  ratio : 8*K*a ≤ κ
  cap : 0 < K
  flat : 16*K*(8*a)^(β-1) ≤ κ

structure Sample (κ β r e : ℝ) (n : ℕ) : Prop where
  pos : 0 < r
  count : 0 < n
  error : 2*exp (-(n:ℝ)*(κ*r^β/4)^2/8) ≤ e

variable (R : Response κ β K a) (S : Sample κ β r e n)

include R in
lemma kpos : 0 < κ := by linarith [R.pos,R.margin]

include M R in
lemma detect (hr : 0 < r) (x y : Ball d) (u : ℝ)
    (hu : |u-bias p x y| ≤ κ*r^β/4) :
    if κ*r^β/2 ≤ u then a*r ≤ f x.val-f y.val else f x.val-f y.val ≤ r := by
  have ht := kpos R
  have hκ : 0 < κ*r^β := by positivity
  have hk := R.cap
  have hb : 0 ≤ β := by linarith [R.lower]
  rw [at_pair M] at hu
  split
  next h =>
    have hq : κ*r^β/4 ≤ ψ (f x.val-f y.val) := by linarith [(abs_le.mp hu).2]
    have hy : f y.val < f x.val := by
      rcases lt_trichotomy (f y.val) (f x.val) with h'|h'|h'
      · exact h'
      · rw [h',sub_self,PowerMarginLocal.zero M] at hq
        linarith
      · rw [M.odd] at hq
        linarith only [hq,(M.power y x h').1,hκ,
          mul_nonneg ht.le (rpow_nonneg (sub_nonneg.mpr h'.le) β)]
    by_contra! h'
    have ha := R.pos
    have he : a^β ≤ a := by
      simpa using rpow_le_rpow_of_exponent_ge ha (by linarith [R.small]) R.lower.le
    have hv : (f x.val-f y.val)^β ≤ a*r^β := by
      refine (rpow_le_rpow (sub_nonneg.mpr hy.le) h'.le hb).trans ?_
      rw [mul_rpow ha.le hr.le]
      gcongr
    linarith only [mul_le_mul_of_nonneg_left hv hk.le,hκ,(M.power x y hy).2,hq,
      mul_le_mul_of_nonneg_right R.ratio (rpow_nonneg hr.le β)]
  next h =>
    by_contra! h'
    have hx : f y.val < f x.val := by linarith
    linarith only [h,(abs_le.mp hu).1,hκ,(M.power x y hx).1,
      mul_le_mul_of_nonneg_left (rpow_le_rpow hr.le h'.le hb) ht.le]

include M R S in
lemma test_bill (x y : Ball d) (F : Bool → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ i, F i ≤ 1)
    (hy : a*r ≤ f x.val-f y.val → F true ≤ B)
    (hn : f x.val-f y.val ≤ r → F false ≤ B) :
    bill p 0 F (test κ β r n x y) ≤ B+e := by
  have hk := kpos R
  have hr := S.pos
  rw [test,map_bill,← one_mul e]
  refine control p _ (m := bias p x y) (vote_mgf p measurable_const measurable_const)
    (by positivity : 0 < κ*r^β/4) S.count zero_le_one S.error _ ?_
    (fun _ => (hh _).trans (by linarith))
  intro u hu
  have h := detect M R hr x y u hu
  split at h
  next h' => simpa [h'] using hy h
  next h' => simpa [h'] using hn h

lemma test_depth (x y : Ball d) :
    (test κ β r n x y).depth ≤ n := by
  have he : ∀ (m : ℕ) (u : Trial (Pair d) ℝ), u.depth = 1 → (total u m).depth ≤ m := by
    intro m u hu
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [total,add_comm m 1,← hu]
      exact bind_depth _ _ fun x => by rw [map_depth]; exact ih
  simp only [test,average,map_depth]
  exact he _ _ (by simp [duel,vote,depth])

lemma bisect_depth (x y : Ball d) (k : ℕ) (l u : ℝ) :
    (bisect κ β r n x y k l u).depth ≤ k*n := by
  induction k generalizing l u with
  | zero => simp [bisect,depth]
  | succ k ih =>
    rw [bisect,Nat.succ_mul,add_comm (k*n) n]
    exact le_trans (bind_depth _ _ fun b => by split <;> exact ih _ _) (Nat.add_le_add_right (test_depth _ _) _)

lemma line_eq (x y : Ball d) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    (line x y s).val = (1-s) • x.val + s • y.val :=
  retract_eq (convex_ball x.property y.property hs.1 hs.2)

include M R S in
lemma bisect_bill (x y : Ball d) (k : ℕ) (l u : ℝ)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 3/4) (hw : 2*(u-l) ≤ 2^k*r)
    (hl' : f (line x y l).val-f x.val ≤ r) (hu' : a*r ≤ f (line x y u).val-f x.val)
    (F : ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hh : ∀ i, F i ≤ 1)
    (h : ∀ s ∈ Set.Icc (0:ℝ) (3/4), f (line x y s).val-f x.val ∈ Set.Icc (a*r) (2*r) → F s ≤ B) :
    bill p 0 F (bisect κ β r n x y k l u) ≤ B+k*e := by
  induction k generalizing l u with
  | zero =>
    rw [bisect,bill,Nat.cast_zero,zero_mul,add_zero]
    refine h u ⟨by linarith,hu⟩ ⟨hu',?_⟩
    have hh' := M.lip.dist_le_mul _ (line x y u).property _ (line x y l).property
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm,line_eq x y (show u ∈ Set.Icc (0:ℝ) 1 by
      constructor <;> linarith),line_eq x y (show l ∈ Set.Icc (0:ℝ) 1 by constructor <;> linarith),
      show ((1-u) • x.val + u • y.val)-((1-l) • x.val + l • y.val) = (u-l) • (y.val-x.val) by module,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hlu)] at hh'
    have ht := (norm_sub_le y.val x.val).trans (by linarith [norm_ball x.property,norm_ball y.property] :
      ‖y.val‖ + ‖x.val‖ ≤ 2)
    rw [pow_zero] at hw
    have hline (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) := line_eq x y hs
    rw [hline l ⟨hl,by linarith⟩] at hl'
    rw [hline u ⟨by linarith,by linarith⟩]
    linarith only [hw,hl',(abs_le.mp hh').2,mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hlu)]
  | succ k ih =>
    have he := (by positivity : 0 ≤ 2*exp (-(n:ℝ)*(κ*r^β/4)^2/8)).trans S.error
    rw [bisect,bind_bill,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    rw [pow_succ] at hw
    refine test_bill M R S _ _ _ (by positivity) ?_ ?_ ?_
    · intro b
      exact (mono p 0 F (fun _ => 1) _ hh).trans_eq (constant p _ _)
    · intro hc
      simp only [ite_true]
      exact ih l _ hl (by linarith) (by linarith) (by linarith) hl' hc
    · intro hc
      simp only [Bool.false_eq_true,ite_false]
      exact ih _ u (by linarith) (by linarith) hu (by linarith) hc hu'

end LongTails.Proofs.PowerMarginCalibration

end

section

open Real MeasureTheory Set
open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginRay
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped unitInterval

namespace LongTails.Proofs.PowerMarginRay

open PowerMarginTrials PowerMarginLocal PowerMarginVotes PowerMarginCalibration PowerMarginChord

variable {d : ℕ} {p : Kernel (Pair d)} {f : Point d → ℝ} {ψ : ℝ → ℝ} {κ β K a r e : ℝ}
variable (M : Model p f ψ κ β K) (R : Response κ β K a)
variable (x y : Ball d)

noncomputable def path (f : Point d → ℝ) (x y : Ball d) (s : ℝ) := f (line x y s).val

include M in
lemma path_measurable : Measurable (path f x y) :=
  M.lip.continuousOn.domRestrict.measurable.comp (line_measurable x y)

include M in
lemma path_data :
    ConvexOn ℝ (Icc (0:ℝ) 1) (path f x y) ∧ ContinuousOn (path f x y) (Icc (0:ℝ) 1) := by
  let h := AffineMap.lineMap (k := ℝ) x.val y.val
  have hm : MapsTo h (Icc (0:ℝ) 1) (Ball d) := fun t ht => by
    rw [show h t = _ from AffineMap.lineMap_apply_module x.val y.val t,← line_eq x y ht]
    exact (line x y t).property
  have he : EqOn (f ∘ h) (path f x y) (Icc (0:ℝ) 1) := fun t ht => by
    simp only [Function.comp_apply,h,AffineMap.lineMap_apply_module,path,line_eq x y ht]
  have hc : Continuous h := by
    change Continuous (fun t => AffineMap.lineMap x.val y.val t)
    simp_rw [AffineMap.lineMap_apply_module]
    fun_prop
  exact ⟨((M.convex.comp_affineMap h).subset hm (convex_Icc _ _)).congr he,
    (M.lip.continuousOn.comp hc.continuousOn hm).congr he.symm⟩

include M in
lemma integral_ray (z : Ball d) {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    bill p 0 id (ray x y z l) = -(∫ s in Icc l 1, ψ (path f x y s - f z.val)) := by
  rw [ray,vote_mean,M.law (fun s => (z,target x y z l s))
    (measurable_const.prodMk (target_measurable _ _ _ _))]
  let g := fun s => ψ (path f x y s-f z.val)
  let U := Icc l (1:ℝ)
  have hh (i : I) : ψ (f z.val-f (target x y z l i).val) = -U.indicator g i.val := by
    rw [M.odd]
    by_cases h : l ≤ i.val
    · rw [indicator_of_mem (show i.val ∈ U from ⟨h,i.property.2⟩)]
      simp [target,h,g,path]
    · rw [indicator_of_notMem (show i.val ∉ U from fun he => h he.1)]
      simp [target,h,PowerMarginLocal.zero M]
  simp only [hh]
  rw [integral_neg,unitInterval.measurePreserving_coe.integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Icc),
    integral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (show U ⊆ unitInterval from Icc_subset_Icc_left hl.1)]

lemma cut_cost (R : Response κ β K a) (hr : 0 < r)
    {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 2*a*r) (hv : 0 ≤ v) (hv' : v ≤ 2*u) :
    K*v^β ≤ u*(κ*(r/2)^(β-1)/8) := by
  have hβ := sub_pos.mpr R.lower
  have ha := R.pos
  have hK := R.cap
  have hh : v^(β-1) ≤ (8*a)^(β-1)*(r/2)^(β-1) := by
    rw [← mul_rpow (by positivity) (by positivity)]
    exact rpow_le_rpow hv (by linarith) hβ.le
  have he : v^β = v*v^(β-1) := by
    conv_lhs => rw [show β = 1+(β-1) by ring,rpow_add_of_nonneg hv (by norm_num) hβ.le,rpow_one]
  rw [he]
  have ht := mul_le_mul hv' hh (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left ht hK.le,
    mul_le_mul_of_nonneg_right R.flat (show 0 ≤ u*(r/2)^(β-1) by positivity)]

lemma strictly {h : ℝ → ℝ} (hc : ConvexOn ℝ (Icc (0:ℝ) 1) h)
    {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) (hu : h 0 < h l) :
    StrictMonoOn h (Icc l 1) ∧ ∀ s ∈ Icc l 1, (h l-h 0)*(s-l) ≤ h s - h l := by
  have hp : 0 < l := lt_of_le_of_ne hl.1 fun h' => (ne_of_lt hu) (congrArg h h')
  have he (s t : ℝ) (hs : s ∈ Icc l 1) (ht : t ∈ Icc l 1) (hst : s < t) :
      (h l-h 0)*(t-s) ≤ h t - h s := by
    have hs' := hp.trans_le hs.1
    have ht' := hs'.trans hst
    have ha : h l ≤ h s := by
      have hh := hc.secant_mono (left_mem_Icc.mpr zero_le_one) hl ⟨hs'.le,hs.2⟩ hp.ne' hs'.ne' hs.1
      rw [sub_zero,sub_zero,div_le_div_iff₀ hp hs'] at hh
      have tmp := mul_le_mul_of_nonneg_left hs.1 (sub_nonneg.mpr hu.le)
      exact le_of_mul_le_mul_right (by linarith only [hh,tmp]) hp
    have hh := hc.secant_mono (left_mem_Icc.mpr zero_le_one) ⟨hs'.le,hs.2⟩ ⟨ht'.le,ht.2⟩
      hs'.ne' ht'.ne' hst.le
    rw [sub_zero,sub_zero,div_le_div_iff₀ hs' ht'] at hh
    have hb : 0 < (h l-h 0)*(t-s) := mul_pos (sub_pos.mpr hu) (sub_pos.mpr hst)
    apply le_of_mul_le_mul_left _ hs'
    linarith only [hh,mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hst.le),
      mul_le_mul_of_nonneg_right hs.2 hb.le]
  constructor
  · intro s hs t ht hst
    exact sub_pos.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hst)) (he s t hs ht hst))
  · intro s hs
    rcases hs.1.eq_or_lt with h|h
    · simp [h]
    · exact he l s (left_mem_Icc.mpr hl.2) hs h

end LongTails.Proofs.PowerMarginRay

end

section

open Real MeasureTheory Set
open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginRay
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginContrast

open PowerMarginTrials PowerMarginLocal PowerMarginRay PowerMarginCalibration PowerMarginChord

variable {d : ℕ} {p : Kernel (Pair d)} {f : Point d → ℝ} {ψ : ℝ → ℝ} {κ β K a r l : ℝ}
variable (M : Model p f ψ κ β K) (R : Response κ β K a) (x y : Ball d)

include M R in
lemma contrast (hr : 0 < r) (hr' : r ≤ 2) (hl : l ∈ Icc (0:ℝ) (3/4))
    (hy : f x.val+r ≤ path f x y (3/4))
    (hc : path f x y l - f x.val ∈ Icc (a*(a*r)) (2*(a*r)))
    (z w : Ball d) (hz : |f z.val-f x.val| ≤ a^2*r/2)
    (hw : |f w.val-f x.val| ≤ a^2*r/2) (hzw : f z.val ≤ f w.val) :
    a*r*(f w.val-f z.val) ≤ bill p 0 id (ray x y w l) - bill p 0 id (ray x y z l) := by
  have ha := R.pos
  have hk := kpos R
  have hb := R.lower
  let F := path f x y
  let D := f w.val-f z.val
  have hD := sub_nonneg.mpr hzw
  have h₀ : F 0 = f x.val := by
    unfold F path
    rw [line_eq x y (left_mem_Icc.mpr zero_le_one)]
    simp
  have hl' : l ∈ Icc (0:ℝ) 1 := ⟨hl.1,by linarith [hl.2]⟩
  let L := F l - F 0
  have hL : 0 < L := by
    unfold L
    rw [h₀]
    exact lt_of_lt_of_le (by positivity : 0 < a*(a*r)) hc.1
  obtain ⟨hF,hcont⟩ := path_data M x y
  obtain ⟨hm,hs⟩ := strictly hF hl' (sub_pos.mp hL)
  have hsub : Icc l 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hl.1
  have hup : f w.val < F l := by
    change F l-f x.val ∈ _ at hc
    linarith only [hc.1,(abs_le.mp hw).2,show 0 < a^2*r by positivity]
  have hp (s : ℝ) (h : s ∈ Icc l 1) : 0 < F s-D-f z.val := by
    have hu : F l ≤ F s := hm.monotoneOn (left_mem_Icc.mpr hl'.2) h h.1
    unfold D
    linarith only [hu,hup]
  have ht : a^2*r ≤ r := mul_le_of_le_one_left hr.le (by
    nlinarith only [pow_le_pow_left₀ ha.le R.small 2])
  have hfar (s : ℝ) (h : s ∈ Icc (3/4:ℝ) 1) : r/2 ≤ F s-D-f z.val := by
    have hu : F (3/4) ≤ F s := hm.monotoneOn ⟨hl.2,by norm_num⟩ (Icc_subset_Icc_left hl.2 h) h.1
    change f x.val+r ≤ F (3/4) at hy
    unfold D
    linarith only [hu,hy,ht,(abs_le.mp hw).2]
  have hi (t : Ball d) : IntegrableOn (fun s => ψ (F s-f t.val)) (Icc l 1) := by
    have : IsFiniteMeasure (volume.restrict (Icc l 1)) := by infer_instance
    exact Integrable.of_bound (M.measurable.comp ((path_measurable M x y).sub measurable_const)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact M.bound _ _)
  have he (s : ℝ) : F s-D-f z.val = F s-f w.val := by unfold D; ring
  have hj : IntegrableOn (fun s => ψ (F s-D-f z.val)) (Icc l 1) := by
    simp_rw [he]
    exact hi w
  have hcut : K*(F l-f z.val)^β ≤ L*(κ*(r/2)^(β-1)/8) := by
    have hu : F l - f x.val ∈ Icc (a*(a*r)) (2*(a*r)) := hc
    refine cut_cost R hr hL ?_ (sub_nonneg.mpr (hzw.trans hup.le)) ?_
    · unfold L; rw [h₀]; linarith only [hu.2]
    · unfold L; rw [h₀]; linarith only [hu.1,(abs_le.mp hz).1,show 0 < a^2*r by positivity]
  have h₁ (s : ℝ) (h : s ∈ Icc l 1) : κ*(F s - f z.val)^β ≤ ψ (F s-f z.val) := by
    have hu := hp s h
    rw [he] at hu
    exact (M.power (line x y s) z (hzw.trans_lt (sub_pos.mp hu))).1
  have h₂ (s : ℝ) (h : s ∈ Icc l 1) : ψ (F s-D-f z.val) ≤ K*(F s-D-f z.val)^β := by
    have hu := hp s h
    rw [he] at hu ⊢
    exact (M.power (line x y s) w (sub_pos.mp hu)).2
  have hmain := averaged_margin (hF.subset hsub (convex_Icc _ _)) hm (hcont.mono hsub)
    (path_measurable M x y) hb.le hk R.cap hD hl.2 hL (by positivity : 0 < r/2)
    hs hp hfar M.measurable (hi z) hj h₁ h₂ hcut
  have hs' : a*r ≤ κ*(r/2)^(β-1)/8 := by
    have hh : r/2 ≤ (r/2)^(β-1) := by
      simpa using rpow_le_rpow_of_exponent_ge (by positivity : 0 < r/2)
        (by linarith) (by linarith [R.upper] : β-1 ≤ 1)
    linarith only [mul_le_mul_of_nonneg_left hh hk.le,mul_le_mul_of_nonneg_right R.margin hr.le]
  rw [integral_ray M x y w hl',integral_ray M x y z hl',neg_sub_neg]
  change D*(κ*(r/2)^(β-1)/8) ≤ (∫ s in Icc l 1, ψ (F s - f z.val)) -
      ∫ s in Icc l 1, ψ (F s - D - f z.val) at hmain
  simp_rw [he] at hmain
  exact (mul_le_mul_of_nonneg_right hs' hD).trans (by rw [mul_comm]; exact hmain)

end LongTails.Proofs.PowerMarginContrast

end
