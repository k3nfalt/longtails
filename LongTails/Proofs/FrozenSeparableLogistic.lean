import LongTails.Proofs.FrozenReadoutExactFit

open scoped RealInnerProductSpace
open OracleTemplate

namespace LongTails.Proofs.FrozenSeparableLogistic

open LongTails.Setups
open TwoSampleQuadraticPerceptron (Features shift)
open ManySampleConvolutionalPerceptron (Space)
open BrightnessFrozenReadout (Cohort gain reverseShift vote)
open TwoSampleQuadraticPerceptronEmbedding (shift_add shift_smul norm_shift inner_shift_shift)
open BrightnessNativeInitialization (inner_reverse)
open BrightnessScaledTwoTap (amplify centered start Fitted)

variable {d : ℕ} {n : ℕ+}

noncomputable def grad (x : Fin n → Features d) (w : Features d) :=
  (n : ℝ)⁻¹ • ∑ j, vote ⟪x j,w⟫ • x j

lemma grad_bound (x : Fin n → Features d) (w : Features d) :
    ‖grad x w‖ ≤ (n : ℝ)⁻¹ * ∑ j, ‖x j‖ := by
  rw [grad,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hn,ho⟩ := BrightnessRotationRawDynamics.confidence ⟪x i,w⟫
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
  exact mul_le_of_le_one_left (norm_nonneg _) ho

lemma eventual_hit (x : Fin n → Features d) (w₀ u : Features d)
    (hu : ∀ i, 0 < ⟪x i,u⟫) :
    ∃ k iW, iW = (fun w => w + grad x w)^[k] w₀ ∧ ∀ i, 0 < ⟪x i,iW⟫ := by
  classical
  let γ := Finset.univ.inf' Finset.univ_nonempty (fun i => ⟪x i,u⟫)
  have hγ : 0 < γ := (Finset.lt_inf'_iff _).mpr fun j _ => hu j
  let H := (n : ℝ)⁻¹ * ∑ j, ‖x j‖
  let L := (n : ℝ)*(4+2*H^2)/γ
  have hN : 0 < (n : ℝ) := by positivity
  let w := fun k => (fun v => v + grad x v)^[k] w₀
  by_contra! hn
  have drop (k : ℕ) : ‖w (k+1)-L • u‖^2 ≤ ‖w k-L • u‖^2 - 1 := by
    obtain ⟨i,hi⟩ := hn k (w k) rfl
    let m := fun j => ⟪x j,w k⟫
    have hv : (1/2 : ℝ) ≤ vote (m i) := by
      unfold vote
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.exp_le_one_iff.mpr hi]
    have inner_g (z : Features d) : ⟪grad x (w k),z⟫ =
        (n : ℝ)⁻¹ * ∑ j, vote (m j) * ⟪x j,z⟫ := by
      simp only [grad,real_inner_smul_left,sum_inner,m]
    have hscore (j : Fin n) : vote (m j) * m j ≤ 1 := by
      unfold vote
      rw [div_mul_eq_mul_div,div_le_one (by positivity)]
      linarith [Real.add_one_le_exp (m j)]
    have h1 : ⟪grad x (w k),w k⟫ ≤ 1 := by
      rw [inner_g]
      have he := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hscore j)
      simpa [hN.ne',m] using mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hN.le)
    have h2 : γ/2 ≤ ∑ j, vote (m j) * ⟪x j,u⟫ := by
      have hl : γ ≤ ⟪x i,u⟫ := Finset.inf'_le _ (Finset.mem_univ _)
      have h := mul_le_mul hv hl hγ.le (BrightnessRotationRawDynamics.confidence _).1
      have hs := Finset.single_le_sum (f := fun j => vote (m j) * ⟪x j,u⟫)
        (fun j _ => mul_nonneg (BrightnessRotationRawDynamics.confidence _).1 (hu j).le)
        (Finset.mem_univ i)
      linarith
    have h3 : 2 + H^2 ≤ L * ⟪grad x (w k),u⟫ := by
      rw [inner_g]
      have hh := mul_le_mul_of_nonneg_left h2 (div_nonneg (show 0 ≤ 4+2*H^2 by positivity) hγ.le)
      dsimp only [L]
      field_simp [hN.ne',hγ.ne'] at hh ⊢
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2+H^2 by positivity)]
    have hnorm := sq_le_sq' (by linarith [norm_nonneg (grad x (w k)),grad_bound x (w k)] :
      -H ≤ ‖grad x (w k)‖) (grad_bound x (w k))
    have hnext : w (k+1)-L • u = (w k-L • u) + grad x (w k) := by
      dsimp only [w]; rw [Function.iterate_succ_apply']; abel
    rw [hnext,norm_add_sq_real,real_inner_comm (grad x (w k)),inner_sub_right,real_inner_smul_right]
    linarith only [h1,h3,hnorm,sq_nonneg H]
  have cap (k : ℕ) : ‖w k-L • u‖^2 ≤ ‖w 0-L • u‖^2 - k := by
    induction k with
    | zero => simp
    | succ k ih => push_cast; linarith [drop k]
  obtain ⟨k,hk⟩ := exists_nat_gt (‖w 0-L • u‖^2)
  linarith [cap k,sq_nonneg ‖w k-L • u‖]


noncomputable def adjFilter (a b : ℝ) : Features d →ₗ[ℝ] Features d where
  toFun w := a • w + b • reverseShift w
  map_add' x y := by
    have he : reverseShift (x+y) = reverseShift x + reverseShift y := by ext i; rfl
    rw [he,smul_add,smul_add]; abel
  map_smul' t w := by
    have he : reverseShift (t • w) = t • reverseShift w := by ext i; rfl
    simp only [he,smul_add,RingHom.id_apply,smul_smul]
    rw [mul_comm a t,mul_comm b t]

lemma adj_surjective {a b : ℝ} (hp : a+b ≠ 0) (hm : a-b ≠ 0) :
    Function.Surjective (adjFilter (d := d) a b) := by
  apply LinearMap.surjective_of_injective
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hn
  change a • x + b • reverseShift x = 0 at hx
  have he := congrArg norm (eq_neg_of_add_eq_zero_left hx)
  have hs : shift (reverseShift x) = x := by
    ext i
    change x ((finRotate d) ((finRotate d).symm i)) = x i
    rw [Equiv.apply_symm_apply]
  have hh := norm_shift (reverseShift x)
  rw [hs] at hh
  simp only [norm_smul,Real.norm_eq_abs,norm_neg,← hh] at he
  have ha := mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) he
  rcases abs_eq_abs.mp ha with h | h
  · exact hm (sub_eq_zero.mpr h)
  · exact hp (by linarith)

noncomputable def rows (X : Cohort) (s : Space X.d) (R : ℝ) (i : Fin X.n) : Features X.d :=
  let t := (start (X.joint s R)).1
  t.1 • amplify R (X.x i) + t.2 • shift (amplify R (X.x i))

lemma separator (X : Cohort) (hX : X.Regular) (s : Space X.d) {R : ℝ} (hR : 0 < R)
    (hp : gain s ≠ 0) (hm : s.1.1-s.1.2 ≠ 0) :
    ∃ v, ∀ i, 0 < ⟪rows X s R i,v⟫ := by
  obtain ⟨u,_,hu⟩ := hX.geometry.2.2.2
  obtain ⟨v,hv⟩ := adj_surjective hp hm (u-reverseShift u)
  refine ⟨v,fun i => ?_⟩
  let x := amplify R (X.x i)
  have he (y : Features X.d) : ⟪x,reverseShift y⟫ = ⟪shift x,y⟫ :=
    (real_inner_comm (reverseShift y) x).trans (inner_reverse x y)
  have hid : ⟪rows X s R i,v⟫ = Real.sqrt R * ⟪x,adjFilter s.1.1 s.1.2 v⟫ := by
    unfold rows
    rw [FrozenReadoutCoordinates.taps]
    simp only [adjFilter,LinearMap.coe_mk,AddHom.coe_mk,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,he,x]
    ring
  rw [hid,hv,inner_sub_right,he]
  apply mul_pos (Real.sqrt_pos.mpr hR)
  have hs := hX.margin.trans_le (hu i)
  rw [real_inner_comm (BrightnessScaledTwoTap.contrast (X.x i)) u] at hs
  change 0 < ⟪(Real.sqrt 2)⁻¹ • (X.z i-shift (X.z i)),u⟫ at hs
  rw [real_inner_smul_left,inner_sub_left] at hs
  dsimp only [x,amplify]
  rw [shift_add,shift_smul,ManySampleConvolutionalPerceptronGeometry.shift_axis]
  simp only [inner_add_left,add_sub_add_right_eq_sub]
  exact (mul_pos_iff_of_pos_left (by positivity)).mp hs


lemma finite (X : Cohort) (hX : X.Regular) (s : Space X.d) {R : ℝ} (hR : 0 < R)
    (hp : gain s ≠ 0) (hm : s.1.1-s.1.2 ≠ 0) :
    ∃ k, Fitted (X.joint s R) X.x (FrozenReadoutExactFit.frozenOutput X s R 1 k) := by
  classical
  let q := X.joint s R
  let t := (start q).1
  let w := fun k => (fun v => v + grad (rows X s R) v)^[k] (start q).2
  let θ := fun k => (t,w k)
  let A := LongTails.Algorithms.BrightnessFrozenReadout.algorithm q 1
  let O := BrightnessScaledTwoTap.answer q X.x
  let step := fun z : Space X.d => A.update z (O z)
  have score (v : Features X.d) (i : Fin X.n) :
      TwoSampleQuadraticPerceptron.margin .conv X.d (amplify R (X.x i)) (t,v) =
        ⟪rows X s R i,v⟫ := by
    simp only [rows,TwoSampleQuadraticPerceptron.margin,inner_add_left,real_inner_smul_left,t,q]
  have force (v : Features X.d) : (O (t,v)).descent.2 = grad (rows X s R) v := by
    dsimp only [O,BrightnessScaledTwoTap.answer,grad]
    simp only [Prod.smul_snd,Prod.snd_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change Real.sigmoid _ • rows X s R i = vote _ • rows X s R i
    erw [score v i]
    simp [Real.sigmoid_def,vote]
  let next := fun z : Space X.d => (z.1,z.2 + (O z).descent.2)
  have hnext (k : ℕ) : θ (k+1) = next (θ k) := by
    simp only [θ,next,force,w,Function.iterate_succ_apply']
  have upd (z : Space X.d) : id (step z) =
      if Fitted q X.x (id z) then id z else next (id z) := by
    simp only [step,A,LongTails.Algorithms.BrightnessFrozenReadout.algorithm,
      BrightnessFrozenReadout.update,O,BrightnessScaledTwoTap.answer,decide_eq_true_eq,one_smul,id_eq]
    rfl
  obtain ⟨u,hu⟩ := separator X hX s hR hp hm
  obtain ⟨k,v,rfl,hf⟩ := eventual_hit (rows X s R) (start q).2 u hu
  have hfit : Fitted q X.x (θ k) := fun i => (score (w k) i).symm ▸ hf i
  refine ⟨k,?_⟩
  have he := FrozenLogitExecution.execution_hits next (Fitted q X.x) id step (start q) θ rfl hnext upd k
  have hrun := execute_iterate O A k ()
  exact (congrArg (Fitted q X.x) hrun).mpr <| he.mpr ⟨k,le_rfl,hfit⟩

end LongTails.Proofs.FrozenSeparableLogistic
