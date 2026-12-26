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

namespace LongTails.Proofs.SeparableLogisticPhysicalInverse

open LongTails.Proofs.SeparableLogisticSecants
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
