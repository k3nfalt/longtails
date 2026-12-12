import LongTails.Proofs.SeparableLogisticBoxInverse
import LongTails.Proofs.SeparableLogisticExtremeMargin.FamilySolve
import Mathlib.Analysis.InnerProductSpace.Basic
import LongTails.Proofs.SeparableLogisticControlledSchedule
import LongTails.Proofs.SeparableLogisticRelayGeometry

namespace LongTails.Proofs.SeparableLogisticSecants

noncomputable def slope (x : ℝ) := Real.sigmoid x*(1-Real.sigmoid x)

lemma positive (x : ℝ) : 0 < slope x := mul_pos (Real.sigmoid_pos _) (sub_pos.mpr (Real.sigmoid_lt_one _))

lemma log_slope (x : ℝ) : HasDerivAt (fun t => Real.log (slope t)) (1-2*Real.sigmoid x) x := by
  have h₁ := Real.hasDerivAt_sigmoid x
  have h₂ := h₁.mul ((hasDerivAt_const x (1:ℝ)).sub h₁)
  have h := h₂.log (positive x).ne'
  change HasDerivAt (fun t => Real.log (slope t)) ((slope x*(1-Real.sigmoid x)+Real.sigmoid x*(0-slope x))/slope x) x at h
  convert h using 1; dsimp only [slope]; field_simp [(Real.sigmoid_pos x).ne',(sub_pos.mpr (Real.sigmoid_lt_one x)).ne']; ring

lemma log_sigmoid (x : ℝ) : HasDerivAt (fun t => Real.log (Real.sigmoid t)) (1-Real.sigmoid x) x := by
  convert (Real.hasDerivAt_sigmoid x).log (Real.sigmoid_pos x).ne' using 1
  field_simp [(Real.sigmoid_pos x).ne']

lemma lipschitz (f f' : ℝ → ℝ) (hd : ∀ x,HasDerivAt f (f' x) x) (hb : ∀ x,|f' x| ≤ 1) (x y : ℝ) :
    |f x-f y| ≤ |x-y| := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (f := f) (f' := f')
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => show ‖f' t‖ ≤ 1 from hb t) convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs,one_mul] using hh

lemma log_change (x y : ℝ) :
    |Real.log (slope x)-Real.log (slope y)| ≤ |x-y| ∧
      |Real.log (Real.sigmoid x)-Real.log (Real.sigmoid y)| ≤ |x-y| := by
  have h (x : ℝ) : |1-2*Real.sigmoid x| ≤ 1 := abs_le.mpr ⟨by linarith [Real.sigmoid_le_one x],by linarith [Real.sigmoid_nonneg x]⟩
  have h' (x : ℝ) : |1-Real.sigmoid x| ≤ 1 := abs_le.mpr ⟨by linarith [Real.sigmoid_le_one x],by linarith [Real.sigmoid_nonneg x]⟩
  exact ⟨lipschitz _ _ log_slope h x y,lipschitz _ _ log_sigmoid h' x y⟩

lemma relative {x y e : ℝ} (hx : 0 < x) (hy : 0 < y) (h : |Real.log x-Real.log y| ≤ e) :
    Real.exp (-e)*y ≤ x ∧ x ≤ Real.exp e*y := by
  have h₁ := (abs_le.mp h).1
  have h₂ := (abs_le.mp h).2
  constructor
  · rw [← Real.exp_log hy,← Real.exp_add,← Real.exp_log hx,Real.exp_le_exp]
    linarith only [h₁]
  · rw [← Real.exp_log hx,← Real.exp_log hy,← Real.exp_add,Real.exp_le_exp]
    linarith only [h₂]

lemma secant (x y : ℝ) : ∃ z : ℝ,min x y ≤ z ∧ z ≤ max x y ∧
    Real.sigmoid x-Real.sigmoid y=slope z*(x-y) := by
  have aux (a b : ℝ) (h : a < b) : ∃ z ∈ Set.Ioo a b,Real.sigmoid b-Real.sigmoid a=slope z*(b-a) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope Real.sigmoid slope h
      (fun t _ => (Real.hasDerivAt_sigmoid t).continuousAt.continuousWithinAt) (fun t _ => Real.hasDerivAt_sigmoid t)
    exact ⟨z,hz,((eq_div_iff (sub_ne_zero.mpr h.ne')).mp he).symm⟩
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,hz,he⟩ := aux x y h
    exact ⟨z,(min_le_left _ _).trans hz.1.le,hz.2.le.trans (le_max_right _ _),by linarith only [he]⟩
  · subst y; exact ⟨x,by simp,by simp,by simp⟩
  · obtain ⟨z,hz,he⟩ := aux y x h
    exact ⟨z,(min_le_right _ _).trans hz.1.le,hz.2.le.trans (le_max_left _ _),he⟩

lemma local_slope {x y o r : ℝ} (hx : |x-o| ≤ r) (hy : |y-o| ≤ r) :
    ∃ z, |z-o| ≤ r ∧ Real.sigmoid x-Real.sigmoid y=slope z*(x-y) := by
  obtain ⟨z,hlo,hhi,he⟩ := secant x y
  refine ⟨z,abs_le.mpr ⟨?_,?_⟩,he⟩
  · have lower : o-r ≤ min x y := le_min (by linarith only [(abs_le.mp hx).1]) (by linarith only [(abs_le.mp hy).1])
    linarith only [lower,hlo]
  · have upper : max x y ≤ o+r := max_le (by linarith only [(abs_le.mp hx).2]) (by linarith only [(abs_le.mp hy).2])
    linarith only [upper,hhi]

open scoped RealInnerProductSpace in
lemma quiet_score_change {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w v a b : E) {A : ℝ} (ha : ‖a‖ ≤ 1) (hx : A ≤ ⟪w,a⟫) (hy : A ≤ ⟪v,b⟫) :
    |Real.sigmoid (-⟪w,a⟫)-Real.sigmoid (-⟪v,b⟫)| ≤ Real.exp (-A)*(‖w-v‖+‖v‖*‖a-b‖) := by
  have h := SeparableLogisticBoxInverse.sigmoid_tail_lip (neg_le_neg hx) (neg_le_neg hy)
  rw [neg_sub_neg,abs_sub_comm ⟪v,b⟫] at h
  apply h.trans (mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le)
  rw [show ⟪w,a⟫-⟪v,b⟫=⟪w-v,a⟫+⟪v,a-b⟫ by rw [inner_sub_left,inner_sub_right]; ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_real_inner_le_norm ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) ha)) (abs_real_inner_le_norm ..))

lemma multiplicative {x y r : ℝ} (h : |x-y| ≤ r) :
    Real.exp (-r)*slope y ≤ slope x ∧ slope x ≤ Real.exp r*slope y :=
  relative (positive x) (positive y) ((log_change x y).1.trans h)

lemma local_secant {x y o m : ℝ} (hm : 0 < m) (hx : |x-o| ≤ 1/8) (hy : |y-o| ≤ 1/8) :
    ∃ a : ℝ,m*(Real.sigmoid x-Real.sigmoid y)=a*(x-y) ∧
      (7/8)*(m*slope o) ≤ a ∧ a ≤ (8/7)*(m*slope o) := by
  obtain ⟨z,hz,he⟩ := local_slope hx hy
  have hneg := Real.add_one_le_exp (-(1/8:ℝ))
  have hlower : 7/8 ≤ Real.exp (-(1/8:ℝ)) := by linarith only [hneg]
  have hupper : Real.exp (1/8:ℝ) ≤ 8/7 := by
    rw [← neg_neg (1/8:ℝ),Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<7/8)).mpr hlower |>.trans_eq (by norm_num)
  obtain ⟨ha,hb⟩ := multiplicative hz
  refine ⟨m*slope z,by rw [he]; ring,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_right hlower (positive o).le).trans ha
    linarith only [mul_le_mul_of_nonneg_left hh hm.le]
  · have hh := hb.trans (mul_le_mul_of_nonneg_right hupper (positive o).le)
    linarith only [mul_le_mul_of_nonneg_left hh hm.le]

end LongTails.Proofs.SeparableLogisticSecants

namespace LongTails.Proofs.SeparableLogisticRankInverse

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rank (x : E) (d : ℝ) (v : E) := v-(d*⟪v,x⟫) • x

noncomputable def inverse (x : E) (d : ℝ) (v : E) := rank x (d/(d-1)) v

lemma add (x : E) (d : ℝ) (u v : E) : inverse x d (u+v)=inverse x d u+inverse x d v := by
  simp only [inverse,rank,inner_add_left,mul_add,add_smul]; abel

lemma sub (x : E) (d : ℝ) (u v : E) : inverse x d (u-v)=inverse x d u-inverse x d v := by
  simp only [inverse,rank,inner_sub_left,mul_sub,sub_smul]; abel

lemma axis (x : E) (d t : ℝ) (hx : ‖x‖=1) (hd : 1 < d) : inverse x d (t • x)=(-t/(d-1)) • x := by
  rw [inverse,rank,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,one_pow,mul_one,← sub_smul]
  congr 1; field_simp [(by linarith : d-1 ≠ 0)]; ring

lemma cancel (x : E) (d : ℝ) (hx : ‖x‖=1) (hd : 1 < d) (v : E) :
    inverse x d (rank x d v)=v ∧ rank x d (inverse x d v)=v := by
  have h (p q : ℝ) (hc : q+p*(1-q)=0) : rank x p (rank x q v)=v := by
    rw [rank,rank,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,one_pow,mul_one,
      sub_sub,← add_smul,show q*⟪v,x⟫+p*(⟪v,x⟫-q*⟪v,x⟫)=(q+p*(1-q))*⟪v,x⟫ by ring,hc,zero_mul,zero_smul,sub_zero]
  exact ⟨h _ _ (by field_simp [(by linarith : d-1 ≠ 0)]; ring),h _ _ (by field_simp [(by linarith : d-1 ≠ 0)]; ring)⟩

lemma norm_le (x : E) (d : ℝ) (hx : ‖x‖=1) (hd : 2 ≤ d) (v : E) : ‖inverse x d v‖ ≤ ‖v‖ := by
  let a := d/(d-1)
  have hp : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have ha : a ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hh : ‖inverse x d v‖^2 ≤ ‖v‖^2 := by
    change ‖v-(a*⟪v,x⟫) • x‖^2 ≤ _
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hx,mul_one,sq_abs]
    nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr ha)) (sq_nonneg ⟪v,x⟫)]
  nlinarith only [hh,norm_nonneg v,norm_nonneg (inverse x d v)]

omit [InnerProductSpace ℝ E] in
lemma fixed_ball [CompleteSpace E] (f : E → E) (hzero : ‖f 0‖ ≤ 1/16)
    (hlip : ∀ v,‖v‖ ≤ 1/8 → ∀ w,‖w‖ ≤ 1/8 → ‖f v-f w‖ ≤ (1/4)*‖v-w‖) :
    ∃ v : E,‖v‖ ≤ 1/8 ∧ f v=v := by
  apply SeparableLogisticExtremeMargin.FixedMain.fixed_point_in_ball f (r := 1/8) (by norm_num) (by linarith)
  intro v w hv hw
  linarith only [hlip v hv w hw,norm_nonneg (v-w)]

end LongTails.Proofs.SeparableLogisticRankInverse

namespace LongTails.Proofs.SeparableLogisticPhysicalInverse

open LongTails.Proofs.SeparableLogisticSecants
open LongTails.Proofs.SeparableLogisticRankInverse
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def grad (x : ι → E) (m : ι → ℝ) (v : E) (i : ι) :=
  m i*Real.sigmoid (-⟪v,x i⟫)

noncomputable def curvature (x : ι → E) (m : ι → ℝ) (v : E) (i : ι) :=
  m i*slope (-⟪v,x i⟫)

noncomputable def forward (x : ι → E) (m : ι → ℝ) (v : E) :=
  v+∑ i,grad x m v i • x i

omit [Fintype ι] [DecidableEq ι] in
lemma friction (x : ι → E) (m : ι → ℝ) (hm : ∀ i,0 < m i) (hx : ∀ i,‖x i‖=1)
    (o u v : E) (hu : ‖u‖ ≤ 1/8) (hv : ‖v‖ ≤ 1/8) :
    ∃ a : ι → ℝ,(∀ i,(7/8)*curvature x m o i ≤ a i ∧ a i ≤ (8/7)*curvature x m o i) ∧
      ∀ i,grad x m (o+u) i-grad x m (o+v) i= -(a i*⟪u-v,x i⟫) := by
  have hab (w : E) (hw : ‖w‖ ≤ 1/8) (i : ι) : |-⟪o+w,x i⟫-(-⟪o,x i⟫)| ≤ 1/8 := by
    rw [inner_add_left,show -(⟪o,x i⟫+⟪w,x i⟫)-(-⟪o,x i⟫)= -⟪w,x i⟫ by ring,abs_neg]
    exact (abs_real_inner_le_norm ..).trans (by simpa only [hx,mul_one] using hw)
  choose a he hl hh using fun i => local_secant (hm i) (hab u hu i) (hab v hv i)
  refine ⟨a,fun i => ⟨hl i,hh i⟩,?_⟩
  intro i
  rw [grad,grad,← mul_sub,he i,inner_sub_left,inner_add_left,inner_add_left]; ring

lemma rest_bound (x : ι → E) (hx : ∀ i,‖x i‖=1) (a : ι → ℝ) (ha : ∀ i,0 ≤ a i)
    (i : ι) (u : E) :
    ‖∑ j ∈ Finset.univ.erase i,(a j*⟪u,x j⟫) • x j‖ ≤ (∑ j ∈ Finset.univ.erase i,a j)*‖u‖ := by
  apply (norm_sum_le ..).trans
  rw [Finset.sum_mul]; apply Finset.sum_le_sum; intro j _
  rw [norm_smul,Real.norm_eq_abs,hx,mul_one,abs_mul,abs_of_nonneg (ha j)]
  apply mul_le_mul_of_nonneg_left _ (ha j)
  simpa only [hx,mul_one] using abs_real_inner_le_norm u (x j)

lemma decompose (x : ι → E) (m : ι → ℝ) (o u v : E) (a : ι → ℝ) (j : ι) (d : ℝ)
    (he : ∀ i,grad x m (o+u) i-grad x m (o+v) i= -(a i*⟪u-v,x i⟫)) :
    rank (x j) d (u-v)-(forward x m (o+u)-forward x m (o+v))=
      ((a j-d)*⟪u-v,x j⟫) • x j +∑ i ∈ Finset.univ.erase j,(a i*⟪u-v,x i⟫) • x i := by
  have hh (i : ι) : grad x m (o+u) i • x i-grad x m (o+v) i • x i= -((a i*⟪u-v,x i⟫) • x i) := by
    rw [← sub_smul,he i,neg_smul]
  have hsum : (∑ i,grad x m (o+u) i • x i)-(∑ i,grad x m (o+v) i • x i)= -∑ i,(a i*⟪u-v,x i⟫) • x i := by
    rw [← Finset.sum_sub_distrib]; simp_rw [hh,Finset.sum_neg_distrib]
  have hf : forward x m (o+u)-forward x m (o+v)= (u-v)+((∑ i,grad x m (o+u) i • x i)-(∑ i,grad x m (o+v) i • x i)) := by
    dsimp only [forward]; abel
  rw [hf,hsum,← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j),rank,sub_mul,sub_smul]; abel

lemma inverse_lip (x : ι → E) (m : ι → ℝ) (hm : ∀ i,0 < m i) (hx : ∀ i,‖x i‖=1)
    (o u v : E) (j : ι) (hu : ‖u‖ ≤ 1/8) (hv : ‖v‖ ≤ 1/8)
    (hd : 16 ≤ curvature x m o j) (hc : (∑ i ∈ Finset.univ.erase j,curvature x m o i) ≤ 1/64) :
    ‖(u-v)-inverse (x j) (curvature x m o j) (forward x m (o+u)-forward x m (o+v))‖ ≤
      (1/4)*‖u-v‖ := by
  let d := curvature x m o j
  have hdp : 0 < d-1 := by change 0 < curvature x m o j-1; linarith
  have hpos (i : ι) : 0 ≤ curvature x m o i := mul_nonneg (hm i).le (positive _).le
  obtain ⟨a,ha,he⟩ := friction x m hm hx o u v hu hv
  have ha' (i : ι) : 0 ≤ a i := (mul_nonneg (by norm_num) (hpos i)).trans (ha i).1
  let z := ∑ i ∈ Finset.univ.erase j,(a i*⟪u-v,x i⟫) • x i
  let c := (a j-d)*⟪u-v,x j⟫
  have hmain : |a j-d|/(d-1) ≤ 1/6 := by
    rw [div_le_iff₀ hdp,abs_le]; change 16 ≤ d at hd
    have ha_j := ha j
    change 7/8*d ≤ a j ∧ a j ≤ 8/7*d at ha_j
    constructor <;> linarith only [hd,ha_j.1,ha_j.2]
  have hnorm : ‖inverse (x j) d (c • x j)‖ ≤ (1/6)*‖u-v‖ := by
    rw [axis _ _ _ (hx j) (by linarith),norm_smul,hx,mul_one,Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos hdp]
    dsimp only [c]; rw [abs_mul,mul_div_right_comm]
    apply mul_le_mul hmain _ (abs_nonneg _) (by norm_num)
    simpa only [hx,mul_one] using abs_real_inner_le_norm (u-v) (x j)
  have hsum := Finset.sum_le_sum (s := Finset.univ.erase j) (fun i _ => (ha i).2)
  rw [← Finset.mul_sum] at hsum
  have hrest : ‖inverse (x j) d z‖ ≤ (1/28)*‖u-v‖ := by
    apply (norm_le _ _ (hx j) (by dsimp only [d]; linarith) _).trans
    apply (rest_bound x hx a ha' j _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [hsum,hc]
  have hcomp := decompose x m o u v a j d he
  change _=c • x j+z at hcomp
  have hh := congrArg (inverse (x j) d) hcomp
  rw [sub,(cancel _ _ (hx j) (by linarith) _).1,add] at hh
  change ‖(u-v)-inverse (x j) d _‖ ≤ _
  rw [hh]; exact (norm_add_le ..).trans (by linarith only [hnorm,hrest,norm_nonneg (u-v)])

lemma solve [CompleteSpace E] (x : ι → E) (m : ι → ℝ) (hm : ∀ i,0 < m i) (hx : ∀ i,‖x i‖=1)
    (o z : E) (j : ι) (hz : ‖z‖ ≤ 1/16) (hd : 16 ≤ curvature x m o j)
    (hc : (∑ i ∈ Finset.univ.erase j,curvature x m o i) ≤ 1/64) :
    ∃ u : E,‖u‖ ≤ 1/8 ∧ forward x m (o+u)=forward x m o+z := by
  let d := curvature x m o j
  let f := fun u => u-inverse (x j) d ((forward x m (o+u)-forward x m o)-z)
  have hdiff (u v : E) : f u-f v=(u-v)-inverse (x j) d (forward x m (o+u)-forward x m (o+v)) := by
    dsimp only [f]
    simp only [SeparableLogisticRankInverse.sub]; abel
  have hzero : ‖f 0‖ ≤ 1/16 := by
    dsimp only [f]; rw [add_zero,sub_self,zero_sub,zero_sub,norm_neg]
    exact (norm_le _ _ (hx j) (by dsimp only [d]; linarith) _).trans (by simpa using hz)
  obtain ⟨u,hu,he⟩ := fixed_ball f hzero (fun u hu v hv => hdiff u v ▸ inverse_lip x m hm hx o u v j hu hv hd hc)
  have hh : inverse (x j) d ((forward x m (o+u)-forward x m o)-z)=0 := by
    change u-_=u at he; exact sub_eq_self.mp he
  have h := (cancel (x j) d (hx j) (by dsimp only [d]; linarith) ((forward x m (o+u)-forward x m o)-z)).2
  rw [hh,rank,inner_zero_left,mul_zero,zero_smul,sub_zero] at h
  refine ⟨u,hu,?_⟩
  calc
    _ = ((forward x m (o+u)-forward x m o)-z)+(forward x m o+z) := by abel
    _ = _ := by rw [← h,zero_add]

end LongTails.Proofs.SeparableLogisticPhysicalInverse

namespace LongTails.Proofs.SeparableLogisticActiveLift

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticCenteredStep
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticChainRows
open LongTails.Proofs.SeparableLogisticGramInverse
open scoped RealInnerProductSpace

variable {k : ℕ}

noncomputable def rowVec (F : Model k) (i : Site k) := row (conductance F.K (fun j => F.π j.1)) (fun j => F.π j.1) F.s i

lemma product (F : Model k) (i j : Site k) :
    ⟪rowVec F i,rowVec F j⟫=(if i=j then 1 else -(F.K i j)) := by
  apply gram F.K (fun i => F.π i.1) F.hs.le (fun i => F.hp _) F.nonneg
    (SeparableLogisticLevelGram.symmetric F.π F.s F.b) (SeparableLogisticLevelGram.diagonal F.π F.s F.b)
  intro l; exact SeparableLogisticLevelGram.balance F.π F.hp l

lemma unit_length (F : Model k) (i : Site k) : ‖rowVec F i‖=1 := by
  have hh := product F i i
  rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at hh
  nlinarith [norm_nonneg (rowVec F i)]

noncomputable def score (F : Model k) (x : Node F) (i : Site k) := offset (F.m i) (F.w i.1)+x.Y i

lemma image (F : Model k) (q : Site k → ℝ) (i : Site k) :
    ⟪∑ j,q j • rowVec F j,rowVec F i⟫=q i-off F.K q i := by
  rw [sum_inner,← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),real_inner_smul_left,product,ite_eq_left rfl,mul_one]
  have he (j : Site k) (hj : j ∈ Finset.univ.erase i) : ⟪q j • rowVec F j,rowVec F i⟫= -(F.K i j*q j) := by
    rw [real_inner_smul_left,product,ite_eq_right (Finset.mem_erase.mp hj).1,
      show F.K j i=F.K i j from SeparableLogisticLevelGram.symmetric ..]; ring
  rw [Finset.sum_congr rfl he,Finset.sum_neg_distrib,off]; ring

lemma lift (F : Model k) (x : ℕ → Node F) (T : ℕ) (hm : ∀ t < T,Move F (x t) (x (t+1))) :
    ∃ y : ℕ → Space (Site k),(∀ t ≤ T,∀ i,⟪y t,rowVec F i⟫=score F (x t) i) ∧
      ∀ t < T,forward (rowVec F) F.m (y (t+1))=y t := by
  let g := forward (rowVec F) F.m
  let yT := calibrator (fun i : Site k => F.π i.1) F.s (score F (x T)) 0
  let y := fun t => g^[T-t] yT
  have hh (i : Site k) : ⟪y T,rowVec F i⟫=score F (x T) i := by
    simp only [y,Nat.sub_self,Function.iterate_zero,Function.id_def]
    exact prescribed _ _ F.hs (fun i => F.hp _) _ _ i
  have hg (t : ℕ) (ht : t < T) : g (y (t+1))=y t := by
    dsimp only [y]; rw [show T-t=T-(t+1)+1 by omega,Function.iterate_succ_apply']
  have hback (n : ℕ) (hn : n ≤ T) : ∀ i,⟪y (T-n),rowVec F i⟫=score F (x (T-n)) i := by
    induction n with
    | zero => simpa using hh
    | succ n ih =>
      let t := T-(n+1)
      have ht : t < T := by dsimp only [t]; omega
      have he : T-n=t+1 := by dsimp only [t]; omega
      have hi := ih (by omega : n ≤ T)
      rw [he] at hi
      intro i
      change ⟪y t,rowVec F i⟫=score F (x t) i
      rw [← hg t ht]
      have hq : grad (rowVec F) F.m (y (t+1))=mass F (x (t+1)) := by
        funext j; rw [grad,hi j]; rfl
      dsimp only [g,forward]
      rw [hq,inner_add_left,image,hi i,score,score,(hm t ht).update]
      unfold reverseStep; ring
  exact ⟨y,fun t ht => by simpa only [Nat.sub_sub_self ht] using hback (T-t) (Nat.sub_le ..),hg⟩

end LongTails.Proofs.SeparableLogisticActiveLift

namespace LongTails.Proofs.SeparableLogisticHaltRange

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticCenteredStep
open LongTails.Proofs.SeparableLogisticGeometricSites

variable {k : ℕ}

lemma mass_room (F : Model k) (i : Site k) : 8*F.w i.1 ≤ F.m i := by
  have hh := F.capacity i.1
  have hpi : F.m (i.1,false)=F.m i := by obtain ⟨i,b⟩ := i; cases b <;> simp [F.pairs]
  rw [hpi] at hh
  have hs := one_le_pow₀ (show 1 ≤ 1+5*(96*F.b) by linarith [F.hb]) (n := i.1.val)
  have h := one_le_mul_of_one_le_of_one_le (show 1 ≤ F.B by linarith [F.sizeBound]) hs
  change 4*(F.B*_)*F.w i.1 ≤ F.m i/2 at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_right h (F.wp i.1).le]

lemma nonnegative (F : Model k) (v u : Node F) (hm : Move F v u) (i : Site k) : 0 ≤ score F u i := by
  have hh : mass F u i ≤ F.m i/2 := by
    by_cases hi : i=u.p
    · subst i; exact hm.upper.trans (amplitude_cap F v u.p)
    · have hw : 8 ≤ F.w i.1 := SeparableLogisticWarmState.weight F.env _
      have hd := (div_le_one (pow_pos (F.wp _) 8)).mpr (one_le_pow₀ (show 1 ≤ F.w i.1 by linarith))
      linarith only [hm.cold i hi,hd,mass_room F i,hw]
  have hs : Real.sigmoid (-(score F u i)) ≤ Real.sigmoid 0 := by
    rw [Real.sigmoid_zero]
    apply le_of_mul_le_mul_left (a := F.m i) _ (F.positive i)
    change mass F u i ≤ F.m i*(2:ℝ)⁻¹; linarith only [hh]
  linarith only [Real.sigmoid_le_iff.mp hs]

lemma range (F : Model k) (x : ℕ → Node F) (T : ℕ) (D h P : ℝ) (hD : 0 ≤ D)
    (hx : (x 0).Y=SeparableLogisticInitialCharge.start F D) (hm : ∀ t < T,Move F (x t) (x (t+1)))
    (halt : ¬∃ i,eligible F.w (x T).Y i) (hmh : ∀ i,F.m i ≤ h) (hP : F.w 0+Real.log h ≤ P)
    (i : Site k) : 0 ≤ score F (x T) i ∧ score F (x T) i ≤ P := by
  have hw := F.wp i.1
  have hpos : 0 < h := (F.positive i).trans_le (hmh _)
  have hofs : 0 ≤ offset (F.m i) (F.w i.1) := Real.log_nonneg ((one_le_div (by positivity)).mpr (mass_room F i))
  constructor
  · by_cases hT : T=0
    · subst T; rw [score,hx,SeparableLogisticInitialCharge.start]; split <;> linarith [mul_nonneg F.hb.le hw.le]
    · simpa only [Nat.sub_add_cancel (show 1 ≤ T by omega)] using nonnegative F (x (T-1)) (x (T-1+1)) (hm (T-1) (by omega)) i
  · have hq : F.m i/(8*F.w i.1) ≤ h := (div_le_iff₀ (by positivity)).mpr (by
      have hh := SeparableLogisticWarmState.weight F.env i.1
      change 8 ≤ F.w i.1 at hh
      nlinarith only [hmh i,mul_le_mul_of_nonneg_left hh hpos.le,hpos.le])
    have hlo := Real.log_le_log (div_pos (F.positive i) (by positivity)) hq
    have htop : F.w i.1 ≤ F.w 0 := by
      rw [SeparableLogisticCutEvolution.Frame.w,compare_size F.M 0 i.1 (Fin.zero_le _)]
      exact le_mul_of_one_le_right (F.wp _).le (one_le_pow₀ (by norm_num))
    have hv : (x T).Y i < F.w i.1 := lt_of_not_ge (fun hh => halt ⟨i,hh⟩)
    dsimp only [score,offset]; linarith only [hlo,htop,hv,hP]

end LongTails.Proofs.SeparableLogisticHaltRange
