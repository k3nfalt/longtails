import LongTails.Proofs.SeparableLogisticLiftedInverse
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticReplicaResponse

open LongTails.Proofs.SeparableLogisticSecants

lemma slope_lip (a b : ℝ) : |slope a-slope b| ≤ |a-b| := by
  have h : slope a-slope b=(Real.sigmoid a-Real.sigmoid b)*(1-Real.sigmoid a-Real.sigmoid b) := by
    unfold SeparableLogisticSecants.slope; ring
  have hc : |1-Real.sigmoid a-Real.sigmoid b| ≤ 1 := abs_le.mpr
    ⟨by linarith [Real.sigmoid_le_one a,Real.sigmoid_le_one b],by linarith [Real.sigmoid_nonneg a,Real.sigmoid_nonneg b]⟩
  rw [h,abs_mul]; apply (mul_le_of_le_one_right (abs_nonneg _) hc).trans
  apply lipschitz Real.sigmoid slope Real.hasDerivAt_sigmoid
  intro x; rw [abs_of_pos (positive _)]
  exact (mul_le_of_le_one_right (Real.sigmoid_nonneg x) (by linarith [Real.sigmoid_nonneg x])).trans (Real.sigmoid_le_one _)

end LongTails.Proofs.SeparableLogisticReplicaResponse

namespace LongTails.Proofs.SeparableLogisticTrajectoryNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]

lemma solve (L : E →ₗ[ℝ] E) (f : E → E) {K r : ℝ} (_hK : 0 < K) (hr : 0 < r)
    (hinv : ∀ v,‖v‖ ≤ K*‖L v‖) (hzero : K*‖f 0‖ ≤ r/2)
    (hres : ∀ u,‖u‖ ≤ r → ∀ v,‖v‖ ≤ r → K*‖f u-f v-L (u-v)‖ ≤ ‖u-v‖/2) :
    ∃ v,‖v‖ ≤ r ∧ f v=0 := by
  have inj : Function.Injective L := by
    intro x y he; have h := hinv (x-y)
    rw [map_sub,he,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  let A := LinearEquiv.ofBijective L ⟨inj,LinearMap.surjective_of_injective inj⟩
  let F := fun v => v-A.symm (f v)
  have hlip (u v : E) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) : ‖F u-F v‖ ≤ ‖u-v‖/2 := by
    have he : L (F u-F v)= -(f u-f v-L (u-v)) := by
      change A ((u-A.symm (f u))-(v-A.symm (f v)))= -(f u-f v-A (u-v))
      simp only [map_sub,A.apply_symm_apply]; abel
    have h := hinv (F u-F v); rw [he,norm_neg] at h
    exact h.trans (hres u hu v hv)
  have hz : ‖F 0‖ ≤ r/2 := by
    have h := hinv (A.symm (f 0)); change ‖A.symm (f 0)‖ ≤ K*‖A (A.symm (f 0))‖ at h
    rw [A.apply_symm_apply] at h
    simpa [F] using h.trans hzero
  let S := Metric.closedBall (0:E) r
  have mem (v : E) : v ∈ S ↔ ‖v‖ ≤ r := by simp [S]
  have map : Set.MapsTo F S S := by
    intro v hv; apply (mem _).mpr
    have h := hlip v 0 ((mem _).mp hv) (by simpa using hr.le)
    rw [sub_zero] at h
    linarith only [h,hz,norm_sub_norm_le (F v) (F 0),(mem v).mp hv]
  let G : S → S := fun v => ⟨F v,map v.property⟩
  have : Nonempty S := ⟨⟨0,(mem _).mpr (by simpa using hr.le)⟩⟩
  have : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  have hG : ContractingWith (1/2:NNReal) G := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun v w => ?_)⟩
    change dist (F v.val) (F w.val) ≤ ((1/2:NNReal):ℝ)*dist v.val w.val
    rw [dist_eq_norm,dist_eq_norm]
    simpa using (show ‖F v.val-F w.val‖ ≤ (1/2:ℝ)*‖v.val-w.val‖ by
      linarith only [hlip v.val w.val ((mem _).mp v.property) ((mem _).mp w.property)])
  let v := hG.fixedPoint G
  have hv : F v.val=v.val := congrArg Subtype.val hG.fixedPoint_isFixedPt.eq
  have hfix : A.symm (f v.val)=0 := by dsimp only [F] at hv; exact sub_eq_self.mp hv
  refine ⟨v.val,(mem _).mp v.property,?_⟩
  rw [← A.apply_symm_apply (f v.val),hfix,map_zero]

end LongTails.Proofs.SeparableLogisticTrajectoryNewton

namespace LongTails.Proofs.SeparableLogisticTimerTrajectory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
variable {T : ℕ}

abbrev Path (E : Type*) (T : ℕ) := Fin (T+1) → E

noncomputable def pack (b : E) (v : Fin T → E) : Path E T := Fin.lastCases b v

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] in
@[simp] lemma pack_last (b : E) (v : Fin T → E) : pack b v (Fin.last T)=b := by simp [pack]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] in
@[simp] lemma pack_cast (b : E) (v : Fin T → E) (i : Fin T) : pack b v i.castSucc=v i := by simp [pack]

noncomputable def tangent (B : Path E T →ₗ[ℝ] E) (D : Fin T → E →ₗ[ℝ] E) : Path E T →ₗ[ℝ] Path E T where
  toFun u := pack (B u) (fun i => D i (u i.succ)-u i.castSucc)
  map_add' u v := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Pi.add_apply] ; abel
  map_smul' a u := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Pi.smul_apply,smul_sub]

lemma shoot (B : Path E T →ₗ[ℝ] E) (D : Fin T → E →ₗ[ℝ] E)
    (o : Path E T) (step : E → E → E) {K r δ J : ℝ} (hK : 0 < K) (hr : 0 < r) (hδ : 0 ≤ δ)
    (hKδ : K*δ ≤ r/2) (hKJ : K*J ≤ 1/2) (hJ : 0 ≤ J)
    (hlin : ∀ u : Path E T,‖u‖ ≤ K*‖tangent B D u‖)
    (hzero : ∀ i : Fin T,‖step (o (Fin.last T)) (o i.succ)-o i.castSucc‖ ≤ δ)
    (hlip : ∀ u : Path E T,‖u‖ ≤ r → ∀ v : Path E T,‖v‖ ≤ r → ∀ i : Fin T,
      ‖(step (o (Fin.last T)+u (Fin.last T)) (o i.succ+u i.succ)-
        step (o (Fin.last T)+v (Fin.last T)) (o i.succ+v i.succ))-D i (u i.succ-v i.succ)‖ ≤ J*‖u-v‖) :
    ∃ u : Path E T,‖u‖ ≤ r ∧ B u=0 ∧ ∀ i : Fin T,
      step (o (Fin.last T)+u (Fin.last T)) (o i.succ+u i.succ)=o i.castSucc+u i.castSucc := by
  let f := fun u : Path E T => pack (B u) (fun i => step (o (Fin.last T)+u (Fin.last T))
    (o i.succ+u i.succ)-(o i.castSucc+u i.castSucc))
  have fzero : ‖f 0‖ ≤ δ := by
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [f] using hδ
    · simpa [f] using hzero j
  have fsub (u v : Path E T) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
      ‖f u-f v-tangent B D (u-v)‖ ≤ J*‖u-v‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hJ (norm_nonneg _))).mpr
    intro i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [f,tangent,Pi.sub_apply]; positivity
    · simpa only [f,tangent,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,pack_cast,
        show ∀ a b c x y z : E,(a-(x+y))-(b-(x+z))-(c-(y-z))=a-b-c by intros; abel] using hlip u hu v hv j
  obtain ⟨u,hu,he⟩ := SeparableLogisticTrajectoryNewton.solve (tangent B D) f hK hr hlin
    ((mul_le_mul_of_nonneg_left fzero hK.le).trans hKδ) (fun u hu v hv => by
      have h := mul_le_mul_of_nonneg_left (fsub u v hu hv) hK.le
      nlinarith only [h,mul_le_mul_of_nonneg_right hKJ (norm_nonneg (u-v))])
  refine ⟨u,hu,by simpa [f] using congrFun he (Fin.last T),fun j => sub_eq_zero.mp ?_⟩
  simpa [f] using congrFun he j.castSucc

end LongTails.Proofs.SeparableLogisticTimerTrajectory

namespace LongTails.Proofs.SeparableLogisticTimerRow

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticSecants

lemma secant_error {x y o d r δ : ℝ} (hx : |x-o| ≤ r) (hy : |y-o| ≤ r)
    (hd : |SeparableLogisticSecants.slope o-d| ≤ δ) :
    |Real.sigmoid x-Real.sigmoid y-d*(x-y)| ≤ (r+δ)*|x-y| := by
  obtain ⟨z,hlo,hhi,he⟩ := secant x y
  have hz : |z-o| ≤ r := abs_le.mpr ⟨by
    have h := le_min (show o-r ≤ x by linarith only [(abs_le.mp hx).1]) (show o-r ≤ y by linarith only [(abs_le.mp hy).1])
    linarith only [h,hlo],by
    have h := max_le (show x ≤ o+r by linarith only [(abs_le.mp hx).2]) (show y ≤ o+r by linarith only [(abs_le.mp hy).2])
    linarith only [h,hhi]⟩
  have hs := (abs_sub_le (SeparableLogisticSecants.slope z) (SeparableLogisticSecants.slope o) d).trans
    (add_le_add ((SeparableLogisticReplicaResponse.slope_lip z o).trans hz) hd)
  rw [he,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def q (a w : E) := Real.sigmoid (-⟪w,a⟫)
noncomputable def kick (a w : E) := q a w • a

lemma fixed (a w u v : E) {r δ d : ℝ} (ha : ‖a‖ ≤ 1) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (hd : |SeparableLogisticSecants.slope (-⟪w,a⟫)-d| ≤ δ) :
    ‖(kick a (w+u)-kick a (w+v))+(d*⟪u-v,a⟫) • a‖ ≤ (r+δ)*‖u-v‖ := by
  have proj (t : E) := (abs_real_inner_le_norm t a).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
  have close (t : E) (ht : ‖t‖ ≤ r) : |(-⟪w+t,a⟫)-(-⟪w,a⟫)| ≤ r := by
    rw [inner_add_left,show ∀ x y : ℝ,-(x+y)-(-x)= -y by intros; ring,abs_neg]; exact (proj t).trans ht
  have h := secant_error (close u hu) (close v hv) hd
  have he : -⟪w+u,a⟫-(-⟪w+v,a⟫)= -⟪u-v,a⟫ := by rw [inner_add_left,inner_add_left,inner_sub_left]; ring
  rw [he,mul_neg,sub_neg_eq_add,abs_neg] at h
  rw [kick,kick,← sub_smul,← add_smul,norm_smul,Real.norm_eq_abs]
  apply (mul_le_of_le_one_right (abs_nonneg _) ha).trans
  exact h.trans (mul_le_mul_of_nonneg_left (proj (u-v)) (add_nonneg ((norm_nonneg _).trans hu) ((abs_nonneg _).trans hd)))

lemma quiet {x y A : ℝ} (hx : x ≤ -A) (hy : y ≤ -A) :
    |Real.sigmoid x-Real.sigmoid y| ≤ Real.exp (-A)*|x-y| := by
  obtain ⟨z,_,hz,he⟩ := secant x y
  have h := SeparableLogisticFiring.sigmoid_neg_le_exp (-z)
  rw [neg_neg] at h
  have hs : SeparableLogisticSecants.slope z ≤ Real.sigmoid z :=
    mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith only [Real.sigmoid_nonneg z])
  rw [he,abs_mul,abs_of_pos (positive _)]
  exact mul_le_mul_of_nonneg_right (hs.trans (h.trans (Real.exp_le_exp.mpr (hz.trans (max_le hx hy))))) (abs_nonneg _)

lemma moving (a b w v : E) {A N P S D : ℝ} (ha : ‖a‖ ≤ 1) (hw : ‖v‖ ≤ N)
    (hA : A ≤ ⟪w,a⟫) (hB : A ≤ ⟪v,b⟫) (hp : ‖a-b‖ ≤ P*D) (hd : ‖w-v‖ ≤ S*D) :
    ‖kick a w-kick b v‖ ≤ Real.exp (-A)*(S+(N+1)*P)*D := by
  have hn : 0 ≤ N := (norm_nonneg _).trans hw
  have h₁ : |⟪w-v,a⟫| ≤ S*D := (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) ha).trans hd)
  have h₂ : |⟪v,a-b⟫| ≤ N*(P*D) := (abs_real_inner_le_norm ..).trans (mul_le_mul hw hp (norm_nonneg _) hn)
  have h₃ := abs_add_le ⟪w-v,a⟫ ⟪v,a-b⟫
  have eq : -⟪w,a⟫-(-⟪v,b⟫)= -(⟪w-v,a⟫+⟪v,a-b⟫) := by rw [inner_sub_left,inner_sub_right]; ring
  have hs := quiet (neg_le_neg hA) (neg_le_neg hB)
  rw [eq,abs_neg] at hs
  have hq : q b v ≤ Real.exp (-A) := (SeparableLogisticFiring.sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg hB))
  have hkick : kick a w-kick b v=(q a w-q b v) • a+q b v • (a-b) := by unfold kick; rw [sub_smul,smul_sub]; abel
  rw [hkick]
  have ht := norm_add_le ((q a w-q b v) • a) (q b v • (a-b))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ q b v from Real.sigmoid_nonneg _)] at ht
  have h' : |q a w-q b v| ≤ Real.exp (-A)*(S*D+N*(P*D)) :=
    hs.trans (mul_le_mul_of_nonneg_left (h₃.trans (add_le_add h₁ h₂)) (Real.exp_pos _).le)
  nlinarith only [ht,(mul_le_of_le_one_right (abs_nonneg _) ha).trans h',mul_le_mul hq hp (norm_nonneg _) (Real.exp_pos _).le]

end LongTails.Proofs.SeparableLogisticTimerRow

namespace LongTails.Proofs.SeparableLogisticTimerStep

open LongTails.Proofs.SeparableLogisticTimerRow
open LongTails.Proofs.SeparableLogisticTimerTrajectory
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

noncomputable def forward (a : ι → E) (m : ι → ℝ) (β : ℝ) (p : E → E) (s v : E) :=
  v+(∑ i,m i • kick (a i) v)+β • kick (p s) v

noncomputable def differential (a : ι → E) (m d : ι → ℝ) : E →ₗ[ℝ] E where
  toFun v := v-∑ i,m i • ((d i*⟪v,a i⟫) • a i)
  map_add' v w := by simp only [inner_add_left,mul_add,add_smul,smul_add,Finset.sum_add_distrib]; abel
  map_smul' r v := by
    simp only [RingHom.id_apply,inner_smul_left,conj_trivial,smul_sub,Finset.smul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _
    rw [smul_smul,smul_smul,smul_smul]; congr 1; ring

lemma zero_error (a : ι → E) (m z : ι → ℝ) (β : ℝ) (p : E → E) (s w v : E) {h δ A : ℝ}
    (hm : ∀ i,0 ≤ m i) (hm' : (∑ i,m i) ≤ h) (hβ : 0 ≤ β) (hβ' : β ≤ h)
    (ha : ∀ i,‖a i‖ ≤ 1) (hp : ‖p s‖ ≤ 1) (hc : A ≤ ⟪w,p s⟫) (hd : Real.exp (-A) ≤ δ)
    (he : ∀ i,|q (a i) w-z i| ≤ δ) (hv : v=w+∑ i,m i • (z i • a i)) :
    ‖forward a m β p s w-v‖ ≤ 2*h*δ := by
  have hδ := (Real.exp_pos _).le.trans hd
  have hid : forward a m β p s w-v=(∑ i,m i • ((q (a i) w-z i) • a i))+β • kick (p s) w := by
    rw [hv,forward]; simp only [sub_smul,smul_sub,Finset.sum_sub_distrib,kick]; abel
  have hsum : ‖∑ i,m i • ((q (a i) w-z i) • a i)‖ ≤ h*δ := by
    apply (norm_sum_le ..).trans
    refine le_trans (Finset.sum_le_sum (g := fun i => m i*δ) (fun i _ => ?_)) ?_
    · rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hm i)]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (ha i)).trans (he i)) (hm i)
    · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hm' hδ
  have hhelper : q (p s) w ≤ δ := (SeparableLogisticFiring.sigmoid_neg_le_exp _).trans ((Real.exp_le_exp.mpr (neg_le_neg hc)).trans hd)
  have hlast : ‖β • kick (p s) w‖ ≤ h*δ := by
    rw [norm_smul,kick,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hβ,abs_of_nonneg (show 0 ≤ q (p s) w from Real.sigmoid_nonneg _)]
    exact mul_le_mul hβ' ((mul_le_of_le_one_right (Real.sigmoid_nonneg _) hp).trans hhelper)
      (mul_nonneg (Real.sigmoid_nonneg _) (norm_nonneg _)) (hβ.trans hβ')
  rw [hid]; exact (norm_add_le ..).trans (by linarith only [hsum,hlast])

lemma compare (a : ι → E) (m d : ι → ℝ) (β : ℝ) (p : E → E) (s t w u v : E)
    {h δ r P N A D : ℝ} (hm : ∀ i,0 ≤ m i) (hm' : (∑ i,m i) ≤ h) (hβ : 0 ≤ β) (hβ' : β ≤ h)
    (ha : ∀ i,‖a i‖ ≤ 1) (hp : ‖p s‖ ≤ 1) (hN : ‖w+v‖ ≤ N) (hP : ‖p s-p t‖ ≤ P*D)
    (hA : A ≤ ⟪w+u,p s⟫) (hB : A ≤ ⟪w+v,p t⟫) (hδ : Real.exp (-A) ≤ δ)
    (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (hD : ‖u-v‖ ≤ D) (hP' : 0 ≤ P)
    (hd : ∀ i,|SeparableLogisticSecants.slope (-⟪w,a i⟫)-d i| ≤ δ) :
    ‖(forward a m β p s (w+u)-forward a m β p t (w+v))-differential a m d (u-v)‖ ≤
      h*(r+δ+δ*(1+(N+1)*P))*D := by
  let e := fun i => (kick (a i) (w+u)-kick (a i) (w+v))+(d i*⟪u-v,a i⟫) • a i
  have hid : (forward a m β p s (w+u)-forward a m β p t (w+v))-differential a m d (u-v)=
      (∑ i,m i • e i)+β • (kick (p s) (w+u)-kick (p t) (w+v)) := by
    simp only [forward,differential,LinearMap.coe_mk,AddHom.coe_mk,e,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]; abel
  have hr := (norm_nonneg _).trans hu
  have hδ' := (Real.exp_pos _).le.trans hδ
  have hD' := (norm_nonneg _).trans hD
  have hsum : ‖∑ i,m i • e i‖ ≤ h*((r+δ)*D) := by
    apply (norm_sum_le ..).trans
    refine le_trans (Finset.sum_le_sum (g := fun i => m i*((r+δ)*D)) (fun i _ => ?_)) ?_
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hm i)]
      exact mul_le_mul_of_nonneg_left ((fixed _ _ _ _ (ha i) hu hv (hd i)).trans
        (mul_le_mul_of_nonneg_left hD (add_nonneg hr hδ'))) (hm i)
    · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hm' (mul_nonneg (add_nonneg hr hδ') hD')
  have hd' : ‖(w+u)-(w+v)‖ ≤ 1*D := by simpa using hD
  have hh := moving _ _ _ _ hp hN hA hB hP hd'
  have hN' := (norm_nonneg _).trans hN
  have h₁ : 0 ≤ 1+(N+1)*P := by positivity
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ h₁) hD'
  have hlast := mul_le_mul hβ' (hh.trans h₂) (norm_nonneg _) (hβ.trans hβ')
  rw [hid]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hβ]
  nlinarith only [hsum,hlast]

end LongTails.Proofs.SeparableLogisticTimerStep

namespace LongTails.Proofs.SeparableLogisticTimerShooting

open scoped RealInnerProductSpace

open LongTails.Proofs.SeparableLogisticTimerRow
open LongTails.Proofs.SeparableLogisticTimerStep
open LongTails.Proofs.SeparableLogisticTimerTrajectory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [Fintype ι] {T : ℕ}

lemma perturb (a : ι → E) (m : ι → ℝ) (β : ℝ) (p : E → E) (o : Path E T) (B : Path E T →ₗ[ℝ] E)
    (d z : Fin T → ι → ℝ) {h L A : ℝ} (hh : 0 ≤ h) (hL : 32 ≤ L) (hhL : h ≤ L)
    (hm : ∀ i,0 ≤ m i) (htot : (∑ i,m i) ≤ h) (hβ : β ∈ Set.Icc 0 h) (ha : ∀ i,‖a i‖ ≤ 1)
    (hp : ‖p (o (Fin.last T))‖ ≤ 3/4) (hp' : ∀ s t,‖p s-p t‖ ≤ 8*‖s-t‖)
    (ho : ∀ i,‖o i‖ ≤ L) (hmargin : ∀ i : Fin T,A+1 ≤ ⟪o i.succ,p (o (Fin.last T))⟫)
    (hsmall : Real.exp (-A) ≤ 1/(2^16*L^4))
    (hstep : ∀ i : Fin T,o i.castSucc=o i.succ+∑ j,m j • (z i j • a j))
    (hq : ∀ i j,|q (a j) (o i.succ)-z i j| ≤ 1/(2^16*L^4))
    (hd : ∀ i j,|SeparableLogisticSecants.slope (-⟪o i.succ,a j⟫)-d i j| ≤ 1/(2^16*L^4))
    (hlin : ∀ u : Path E T,‖u‖ ≤ L*‖tangent B (fun i => differential a m (d i)) u‖) :
    ∃ v : Path E T,‖v‖ ≤ 1/(64*L^2) ∧ B v=0 ∧ ∀ i : Fin T,
      forward a m β p (o (Fin.last T)+v (Fin.last T)) (o i.succ+v i.succ)=o i.castSucc+v i.castSucc := by
  let r := 1/(64*L^2)
  let δ := 1/(2^16*L^4)
  have lp : 0 < L := by linarith
  have rp : 0 < r := by dsimp [r]; positivity
  have dp : 0 < δ := by dsimp [δ]; positivity
  have l2 : 1 ≤ L^2 := one_le_pow₀ (by linarith)
  have rsmall : (8*L+1)*r ≤ 1/8 := by
    dsimp only [r]; rw [mul_one_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hL lp.le,hL]
  have tiny : 8*r ≤ 1/4 := by
    dsimp only [r]; rw [mul_one_div,div_le_iff₀ (by positivity)]; nlinarith only [l2]
  have evalbound (u : Path E T) (i : Fin (T+1)) := norm_le_pi_norm u i
  let last := Fin.last T
  have bound (u : Path E T) (hu : ‖u‖ ≤ r) : ‖p (o last+u last)‖ ≤ 1 ∧ ∀ i : Fin T,
      A ≤ ⟪o i.succ+u i.succ,p (o last+u last)⟫ := by
    have diff := hp' (o last+u last) (o last)
    rw [add_sub_cancel_left] at diff
    have du := (evalbound u last).trans hu
    have d' := diff.trans (mul_le_mul_of_nonneg_left du (by norm_num))
    have hb : ‖p (o last+u last)‖ ≤ 1 := by
      have ht := norm_sub_norm_le (p (o last+u last)) (p (o last))
      change ‖p (o last)‖ ≤ _ at hp
      linarith only [ht,hp,d',tiny]
    refine ⟨hb,fun i => ?_⟩
    have hv := (evalbound u i.succ).trans hu
    have h₁ := (abs_real_inner_le_norm (u i.succ) (p (o last+u last))).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans hv)
    have h₂ := (abs_real_inner_le_norm (o i.succ) (p (o last+u last)-p (o last))).trans (mul_le_mul (ho _) d' (norm_nonneg _) lp.le)
    rw [inner_sub_right] at h₂
    rw [inner_add_left]
    have hh := hmargin i; change A+1 ≤ ⟪o i.succ,p (o last)⟫ at hh
    nlinarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).1,rsmall,hh]
  have hbudget : L*(2*h*δ) ≤ r/2 := by
    have hh' := mul_le_mul_of_nonneg_left hhL lp.le
    dsimp only [δ,r]
    field_simp
    nlinarith only [hhL,hL]
  let J := h*(r+δ+δ*(1+(2*L+1)*8))
  have jpos : 0 ≤ J := by dsimp only [J]; positivity
  have jroom : L*J ≤ 1/2 := by
    have hab : 0 ≤ r+δ+δ*(1+(2*L+1)*8) := by positivity
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhL lp.le) hab
    have h₂ : L*L*(r+δ+δ*(1+(2*L+1)*8)) ≤ 1/2 := by
      dsimp only [r,δ]; field_simp
      nlinarith only [l2,hL,mul_le_mul_of_nonneg_right hL lp.le]
    dsimp only [J]; rw [← mul_assoc]; exact h₁.trans h₂
  apply shoot B (fun i => differential a m (d i)) o (forward a m β p) lp rp (by positivity : 0 ≤ 2*h*δ) hbudget jroom jpos hlin
  · intro i
    exact zero_error a m (z i) β p _ _ _ hm htot hβ.1 hβ.2 ha (hp.trans (by norm_num))
      (by linarith only [hmargin i]) hsmall (hq i) (hstep i)
  · intro u hu v hv i
    have hu' := bound u hu; have hv' := bound v hv
    have hdiff := hp' (o last+u last) (o last+v last)
    rw [add_sub_add_left_eq_sub] at hdiff
    apply compare a m (d i) β p _ _ _ _ _ hm htot hβ.1 hβ.2 ha hu'.1 _ (hdiff.trans
      (mul_le_mul_of_nonneg_left (evalbound (u-v) last) (by norm_num))) (hu'.2 i) (hv'.2 i) hsmall
      ((evalbound _ _).trans hu) ((evalbound _ _).trans hv) (evalbound (u-v) i.succ) (by norm_num) (hd i)
    exact (norm_add_le ..).trans (by linarith only [ho i.succ,(evalbound v i.succ).trans hv,tiny,hL])

end LongTails.Proofs.SeparableLogisticTimerShooting
