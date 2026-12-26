import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import LongTails.Proofs.SeparableLogisticDormantCurvature
import LongTails.Proofs.SeparableLogisticLiftedInverse

namespace LongTails.Proofs.SeparableLogisticInverseForcing

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma single (u x z v : E) {a L q : ℝ} (hx : ‖x‖=1) (ha : 8 ≤ a) (hz : ‖z‖^2 ≤ L)
    (hinner : ⟪u,z⟫ ≤ L) (hq : q=a*⟪u,x⟫) (hv : v=u-(q • x+z)) :
    ‖u‖^2+(q^2+‖u-v‖^2)/8 ≤ ‖v‖^2+4*L := by
  let D := q • x+z
  have axis : q^2 ≤ 2*‖D‖^2+2*L := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le D z) 2
    rw [show D-z=q • x by unfold D; abel,norm_smul,hx,mul_one,Real.norm_eq_abs,sq_abs] at h
    linarith only [h,hz,sq_nonneg (‖D‖-‖z‖)]
  have cross : 8*q*⟪u,x⟫ ≤ q^2 := by
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (by linarith : 0 ≤ a) (sq_nonneg ⟪u,x⟫))]
  rw [hv,sub_sub_cancel,norm_sub_sq_real,inner_add_right,real_inner_smul_right]
  unfold D at axis
  linarith only [axis,cross,hinner,hz,sq_nonneg ‖z‖,sq_nonneg ‖q • x+z‖]

end LongTails.Proofs.SeparableLogisticInverseForcing

namespace LongTails.Proofs.SeparableLogisticSecantEnergy

open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticSecants
open LongTails.Proofs.SeparableLogisticInverseForcing
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype ι] [DecidableEq ι] in
lemma residual (x : ι → E) (hx : ∀ i,‖x i‖=1) (u : E) (a : ι → ℝ) (S : Finset ι)
    (ha : ∀ i,0 ≤ a i) (hh : ∑ i ∈ S,a i ≤ 1) :
    let z := ∑ i ∈ S,(a i*⟪u,x i⟫) • x i
    let L := ∑ i ∈ S,a i*⟪u,x i⟫^2
    ‖z‖^2 ≤ L ∧ ⟪u,z⟫=L := by
  let f := fun i => a i*⟪u,x i⟫^2
  have hf (i : ι) : 0 ≤ f i := mul_nonneg (ha i) (sq_nonneg _)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (f := a) (g := f)
    (r := fun i => ‖(a i*⟪u,x i⟫) • x i‖) (fun i _ => ha i) (fun i _ => hf i) (fun i _ => by
      rw [norm_smul,hx,mul_one,Real.norm_eq_abs,sq_abs]; dsimp only [f]; ring_nf; rfl)
  constructor
  · apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    apply h.trans; simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (Finset.sum_nonneg (fun i _ => hf i))
  · rw [inner_sum]; apply Finset.sum_congr rfl; intro i _; rw [real_inner_smul_right]; ring

omit [DecidableEq ι] in
lemma coefficients (x : ι → E) (m : ι → ℝ) (hm : ∀ i,0 < m i) (hx : ∀ i,‖x i‖=1)
    (o u v : E) (hu : ‖u-o‖ ≤ 1/8) (hv : ‖v-o‖ ≤ 1/8) :
    ∃ a : ι → ℝ,(∀ i,(7/8)*curvature x m o i ≤ a i ∧ a i ≤ (8/7)*curvature x m o i) ∧
      forward x m u-forward x m v=(u-v)-∑ i,(a i*⟪u-v,x i⟫) • x i := by
  obtain ⟨a,ha,he⟩ := friction x m hm hx o (u-o) (v-o) hu hv
  have h (i : ι) : grad x m u i-grad x m v i= -(a i*⟪u-v,x i⟫) := by
    simpa only [show o+(u-o)=u by abel,show o+(v-o)=v by abel,show u-o-(v-o)=u-v by abel] using he i
  refine ⟨a,ha,?_⟩
  have hsum : (∑ i,grad x m u i • x i)-(∑ i,grad x m v i • x i)= -∑ i,(a i*⟪u-v,x i⟫) • x i := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [← sub_smul,h,neg_smul]
  unfold forward
  rw [show u+(∑ i,grad x m u i • x i)-(v+∑ i,grad x m v i • x i)=
      (u-v)+((∑ i,grad x m u i • x i)-(∑ i,grad x m v i • x i)) by abel,hsum]; abel

lemma single (x : ι → E) (hx : ∀ i,‖x i‖=1) (a w : ι → ℝ) (j : ι) (u v : E)
    (ha : ∀ i,0 ≤ a i) (hd : 8 ≤ a j) (hw : ∀ i,0 ≤ w i) (hrest : ∀ i ≠ j,a i ≤ w i)
    (hc : ∑ i,w i ≤ 1) (he : v=u-∑ i,(a i*⟪u,x i⟫) • x i) :
    let q := a j*⟪u,x j⟫
    let C := ∑ i,w i*⟪u,x i⟫^2
    ‖u‖^2+(q^2+‖u-v‖^2)/8 ≤ ‖v‖^2+4*C := by
  let S := Finset.univ.erase j
  have hr : ∑ i ∈ S,a i ≤ 1 := (Finset.sum_le_sum (fun i hi => hrest i (Finset.mem_erase.mp hi).1)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hw i)).trans hc)
  have hR := residual x hx u a S ha hr
  have hL : (∑ i ∈ S,a i*⟪u,x i⟫^2) ≤ ∑ i,w i*⟪u,x i⟫^2 :=
    (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hrest i (Finset.mem_erase.mp hi).1) (sq_nonneg _))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _)))
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j),add_comm (∑ i ∈ Finset.univ.erase j,_)] at he
  exact SeparableLogisticInverseForcing.single u (x j) _ v (hx j) hd (hR.1.trans hL) (hR.2.le.trans hL) rfl he

end LongTails.Proofs.SeparableLogisticSecantEnergy

namespace LongTails.Proofs.SeparableLogisticColdEnergy

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticColdSchedule
open scoped RealInnerProductSpace

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma proj_bound (u v x : E) (hx : ‖x‖=1) : (⟪u,x⟫-⟪v,x⟫)^2 ≤ ‖u-v‖^2 := by
  have h := abs_real_inner_le_norm (u-v) x
  rw [hx,mul_one,inner_sub_left] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma scalar {w A B u v L : ℝ} (hw : 8 ≤ w) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (cap : A ≤ 1/w^4)
    (h : u^2 ≤ L ∨ (w+1)*A ≤ w*B ∧ (u-v)^2 ≤ L) :
    (8*w+4)*A*u^2 ≤ 8*w*B*v^2+32/w^2*L := by
  have wp : 0 < w := by linarith
  have hcap : 4*(2*w+2)*(2*w+1)*A ≤ 32/w^2 := by
    apply (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 4*(2*w+2)*(2*w+1))).trans
    field_simp
    nlinarith only [hw,sq_nonneg (w-8)]
  rcases h with h | ⟨h,d⟩
  · have a : (8*w+4)*A ≤ 32/w^2 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hA) hcap
      nlinarith only [hw,sq_nonneg w]
    exact le_add_of_nonneg_left (by positivity) |>.trans' (mul_le_mul a h (sq_nonneg _) (by positivity))
  · have sq := mul_nonneg hA (sq_nonneg ((2*w+2)*v-(2*w+1)*u))
    linarith only [sq,mul_le_mul_of_nonneg_right h (sq_nonneg v),
      mul_le_mul hcap d (sq_nonneg _) (by positivity)]

noncomputable def energy (F : Model k) (x : Node F) (row : Site k → E) (u : E) :=
  ‖u‖^2 + ∑ i,8*F.w i.1*envelope F x i*⟪u,row i⟫^2

lemma norm_sq_le (F : Model k) (x : Node F) (row : Site k → E) (u : E) :
    ‖u‖^2 ≤ energy F x row u :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (F.wp _).le) (envelope_pos F _ i)) (sq_nonneg _))

lemma shift (F : Model k) (x : Node F) (row : Site k → E) (hx : ∀ i,‖row i‖=1)
    (u f : E) {R : ℝ} (hr : 0 ≤ R) (hu : energy F x row u ≤ R^2) :
    energy F x row (u+f) ≤ (R+2*‖f‖)^2 := by
  have un := (sq_le_sq₀ (norm_nonneg _) hr).mp ((norm_sq_le F x row u).trans hu)
  let L := 2*R*‖f‖+‖f‖^2
  have lp : 0 ≤ L := by unfold L; positivity
  let w := fun i => 8*F.w i.1*envelope F x i
  have step (i : Site k) : w i*⟪u+f,row i⟫^2 ≤ w i*⟪u,row i⟫^2+delta F i*L := by
    have wp := F.wp i.1
    have wn : 0 ≤ w i := mul_nonneg (by positivity) (envelope_pos F x i)
    have wc : w i ≤ delta F i := by
      apply (mul_le_mul_of_nonneg_left (cap F x i) (by positivity : 0 ≤ 8*F.w i.1)).trans
      dsimp only [delta]
      field_simp
      have hw : 8 ≤ F.w i.1 := SeparableLogisticWarmState.weight F.env i.1
      linarith only [hw]
    have aux (v : E) : |⟪v,row i⟫| ≤ ‖v‖ := by simpa only [hx,mul_one] using abs_real_inner_le_norm v (row i)
    have d : ⟪u+f,row i⟫^2 ≤ ⟪u,row i⟫^2+L := by
      have h := (le_abs_self _).trans ((abs_mul ..).le.trans
        (mul_le_mul ((aux u).trans un) (aux f) (abs_nonneg _) hr))
      rw [inner_add_left]
      unfold L
      have hf : ⟪f,row i⟫^2 ≤ ‖f‖^2 := by simpa using proj_bound f 0 (row i) (hx i)
      nlinarith only [h,hf]
    exact (mul_le_mul_of_nonneg_left d wn).trans (by rw [mul_add]; gcongr)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => step i
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h
  have a := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u f) 2
  dsimp only [energy] at hu ⊢
  dsimp only [w,L] at h
  nlinarith only [h,hu,a,mul_le_mul_of_nonneg_right (total F) lp,
    mul_le_mul_of_nonneg_right un (norm_nonneg f),mul_nonneg hr (norm_nonneg f),sq_nonneg ‖f‖]

lemma nonexpanding (F : Model k) {x y : Node F} (hm : Move F x y)
    (row : Site k → E) (hx : ∀ i,‖row i‖=1) (u v : E) {a : Site k → ℝ}
    (ha : ∀ i,0 ≤ a i) (hj : 8 ≤ a y.p) (hw : ∀ i ≠ y.p,a i ≤ envelope F y i)
    (hs : ∑ i,envelope F y i ≤ 1) (he : v=u-∑ i,(a i*⟪u,row i⟫) • row i) :
    energy F y row u ≤ energy F x row v := by
  let q := a y.p*⟪u,row y.p⟫
  let L := q^2+‖u-v‖^2
  have lp : 0 ≤ L := by unfold L; positivity
  have hstep := SeparableLogisticSecantEnergy.single row hx a (envelope F y)
    y.p u v ha hj (envelope_pos F y) hw hs he
  have hi (i : Site k) : (8*F.w i.1+4)*envelope F y i*⟪u,row i⟫^2 ≤
      8*F.w i.1*envelope F x i*⟪v,row i⟫^2 + delta F i*L := by
    apply scalar (SeparableLogisticWarmState.weight F.env _) (envelope_pos F _ _) (envelope_pos F _ _) (cap F _ _)
    by_cases h : i = y.p
    · subst i
      left
      unfold L q
      nlinarith only [mul_le_mul_of_nonneg_right
        (show 1 ≤ a y.p^2 by nlinarith only [hj,sq_nonneg (a y.p-8)]) (sq_nonneg ⟪u,row y.p⟫),sq_nonneg ‖u-v‖]
    exact .inr ⟨decay F hm i h,(proj_bound u v (row i) (hx i)).trans
      (le_add_of_nonneg_left (sq_nonneg q))⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at h
  have d := (mul_le_mul_of_nonneg_right (total F) lp).trans
    (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ)/100 ≤ 1/8) lp)
  unfold energy
  simp only [mul_assoc,← Finset.mul_sum]
  dsimp only [L,q] at h d
  linarith only [h,hstep,d]

end LongTails.Proofs.SeparableLogisticColdEnergy

namespace LongTails.Proofs.SeparableLogisticPathError

open Filter Topology

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]

noncomputable def cost (u : ι → V) := ∑ i,‖u i‖

lemma cost_cont : Continuous (cost (ι:=ι) (V:=V)) := by unfold cost; fun_prop

lemma cost_add (u v : ι → V) : cost (u+v) ≤ cost u+cost v := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le (u i) (v i)

lemma cost_scale [NormedSpace ℝ V] {t : ℝ} (ht : 0 ≤ t) (u : ι → V) : cost (t • u)=t*cost u := by
  simp only [cost,Pi.smul_apply,norm_smul_of_nonneg ht,Finset.mul_sum]

lemma cost_dom (u : ι → V) : ‖u‖ ≤ cost u := by
  rw [← dist_zero_right]
  apply (dist_pi_le_iff (show 0 ≤ cost u from Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
  intro i
  rw [Pi.zero_apply,dist_zero_right]
  exact Finset.single_le_sum (fun j _ => norm_nonneg (u j)) (Finset.mem_univ i)

lemma cost_neg (u : ι → V) : cost (-u)=cost u := by simp [cost]

lemma minimize [NormedSpace ℝ V] [FiniteDimensional ℝ V] (A g : (ι → V) → ι → V) (o : ι → V)
    (diff : Differentiable ℝ A) (zero : A o=0)
    (stable : ∀ u ∈ Metric.closedBall o (1/8),∀ v ∈ Metric.closedBall o (1/8),
      ‖u-v‖ ≤ 2*cost (A u-A v))
    (small : ∀ u ∈ Metric.closedBall o (1/8),cost (g u) ≤ 1/128)
    (lip : ∀ u ∈ Metric.closedBall o (1/8),∀ v ∈ Metric.closedBall o (1/8),
      cost (g u-g v) ≤ ‖u-v‖/8) :
    ∃ y ∈ Metric.closedBall o (1/8),A y=g y := by
  let S := Metric.closedBall o (1/8)
  let R := fun u => A u-g u
  have gl : LipschitzOnWith 1 g S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    exact (cost_dom _).trans ((lip u hu v hv).trans (by linarith only [norm_nonneg (u-v)]))
  have ho : o ∈ S := Metric.mem_closedBall_self (by norm_num)
  have cont : ContinuousOn (fun u => cost (R u)) S :=
    cost_cont.comp_continuousOn (diff.continuous.continuousOn.sub gl.continuousOn)
  obtain ⟨y,hy,hmin⟩ := (isCompact_closedBall o (1/8)).exists_isMinOn ⟨o,ho⟩ cont
  have rsmall : cost (R y) ≤ 1/128 := by
    apply (hmin ho).trans
    dsimp only [R]
    rw [zero,zero_sub,cost_neg]
    exact small o ho
  have interior : S ∈ 𝓝 y := by
    have h := stable y hy o ho
    rw [zero,sub_zero,show A y=R y+g y by exact (sub_add_cancel _ _).symm] at h
    apply Metric.closedBall_mem_nhds_of_mem
    rw [Metric.mem_ball,dist_eq_norm]
    linarith only [h,rsmall,cost_add (R y) (g y),small y hy]
  let D := fderiv ℝ A y
  let q (v : ι → V) (t : ℝ) := t⁻¹ • (A (y+t • v)-A y)
  have slope (v : ι → V) : Tendsto (q v) (𝓝[>] 0) (𝓝 (D v)) :=
    (((diff y).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero).mono_left (nhdsGT_le_nhdsNE _)
  have near (v : ι → V) : ∀ᶠ t : ℝ in 𝓝[>] 0,0<t ∧ t<1 ∧ y+t • v ∈ S := by
    have h : Tendsto (fun t : ℝ => y+t • v) (𝓝[>] 0) (𝓝 y) := by
      simpa using (show Continuous (fun t : ℝ => y+t • v) by fun_prop).continuousWithinAt
        (x:=0) (s:=Set.Ioi 0) |>.tendsto
    exact (eventually_mem_nhdsWithin.and (((eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds).and (h.eventually interior)))
  have dq (t : ℝ) (ht : 0 < t) (v : ι → V) : A (y+t • v)-A y=t • q v t :=
    (smul_inv_smul₀ ht.ne' _).symm
  have bound (v : ι → V) : ‖v‖ ≤ 2*cost (D v) := by
    refine ge_of_tendsto ((cost_cont.tendsto _ |>.comp (slope v)).const_mul 2) ?_
    filter_upwards [near v] with t ht
    have h := stable _ ht.2.2 y hy
    rw [add_sub_cancel_left,norm_smul_of_nonneg ht.1.le,dq t ht.1,cost_scale ht.1.le,mul_left_comm] at h
    exact (mul_le_mul_iff_right₀ ht.1).mp h
  have onto : Function.Surjective D := by
    apply (LinearMap.injective_iff_surjective (f:=D.toLinearMap)).mp
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have h := bound v
    change D v=0 at hv
    simpa [hv,cost] using h
  obtain ⟨v,hv⟩ := onto (-R y)
  have descent : cost (R y) ≤ cost (D v+R y)+‖v‖/8 := by
    refine ge_of_tendsto ((cost_cont.tendsto _ |>.comp ((slope v).add_const (R y))).add_const (‖v‖/8)) ?_
    filter_upwards [near v] with t ht
    let u := y+t • v
    have eq : R u = (1-t) • R y+t • (q v t+R y)+ -(g u-g y) := by
      rw [smul_add,← dq t ht.1,sub_smul,one_smul]
      dsimp only [R,u]; abel
    have h : cost (R y) ≤ cost (R u) := hmin ht.2.2
    rw [eq] at h
    have h' := (h.trans (cost_add _ _)).trans (add_le_add (cost_add _ _) le_rfl)
    rw [cost_scale (sub_nonneg.mpr ht.2.1.le),cost_scale ht.1.le,cost_neg] at h'
    have e := lip _ ht.2.2 y hy
    rw [add_sub_cancel_left,norm_smul_of_nonneg ht.1.le] at e
    change cost (R y) ≤ cost (q v t+R y)+‖v‖/8
    apply (mul_le_mul_iff_right₀ ht.1).mp
    unfold u at h'
    linarith only [h',e]
  have h := bound v
  rw [hv,cost_neg] at h
  rw [hv,neg_add_cancel,show cost (0 : ι → V)=0 by simp [cost]] at descent
  refine ⟨y,hy,sub_eq_zero.mp ?_⟩
  exact norm_le_zero_iff.mp ((cost_dom (R y)).trans (by linarith only [h,descent]))

variable {T : ℕ}

def pack (a : V) (b : ℕ → V) (t : Fin (T+1)) : V :=
  Fin.cases (motive:=fun _ => V) a (fun i => b i) t

lemma cost_pack (a : V) (b : ℕ → V) :
    cost (pack (T:=T) a b)=‖a‖+∑ t ∈ Finset.range T,‖b t‖ := by
  rw [cost,Fin.sum_univ_succ]
  simp only [pack,Fin.cases_zero,Fin.cases_succ]
  rw [Fin.sum_univ_eq_sum_range (fun t => ‖b t‖)]

lemma pack_sub (a c : V) (b d : ℕ → V) :
    pack (T:=T) a b-pack c d=pack (a-c) (fun t => b t-d t) := by
  funext t
  cases t using Fin.cases <;> simp [pack]

omit [NormedAddCommGroup V] in
lemma pack_eq (a c : V) (b d : ℕ → V) :
    pack (T:=T) a b=pack c d ↔ a=c ∧ ∀ t < T,b t=d t := by
  constructor
  · intro h
    refine ⟨by simpa [pack] using congrFun h 0,fun t ht => ?_⟩
    simpa [pack] using congrFun h (Fin.succ ⟨t,ht⟩)
  · rintro ⟨h,H⟩
    funext i
    cases i using Fin.cases with
    | zero => exact h
    | succ t => exact H t t.isLt

end LongTails.Proofs.SeparableLogisticPathError

namespace LongTails.Proofs.SeparableLogisticShootingStability

open LongTails.Proofs.SeparableLogisticPathError

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticPhysicalCurvature
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticColdSchedule
open LongTails.Proofs.SeparableLogisticSecantEnergy
open LongTails.Proofs.SeparableLogisticColdEnergy
open scoped RealInnerProductSpace

variable {k : ℕ}

lemma stable (F : Model k) (x : ℕ → Node F) (T : ℕ) (o y z e : ℕ → Space (Site k))
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (ho : ∀ t ≤ T,∀ i,⟪o t,rowVec F i⟫=score F (x t) i)
    (hy : ∀ t ≤ T,‖y t-o t‖ ≤ 1/8) (hz : ∀ t ≤ T,‖z t-o t‖ ≤ 1/8)
    (he : ∀ t < T,y t-z t+e t=forward (rowVec F) F.m (y (t+1))-forward (rowVec F) F.m (z (t+1))) :
    ∀ t ≤ T,‖y t-z t‖ ≤ 2*(‖y 0-z 0‖+∑ t ∈ Finset.range T,‖e t‖) := by
  let u := fun t => y t-z t
  let row := rowVec F
  let S (t : ℕ) := ‖u 0‖+∑ i ∈ Finset.range t,‖e i‖
  have hS (t : ℕ) : 0 ≤ S t := by unfold S; positivity
  have bound (t : ℕ) (ht : t ≤ T) : energy F (x t) row (u t) ≤ (2*S t)^2 := by
    induction t with
    | zero =>
      have h := shift F (x 0) row (unit_length F) 0 (u 0) (R:=0) le_rfl (by simp [SeparableLogisticColdEnergy.energy])
      simpa only [S,Finset.range_zero,Finset.sum_empty,zero_add,add_zero] using h
    | succ t ih =>
      obtain ⟨a,ha,hf⟩ := coefficients row F.m F.positive (unit_length F) (o (t+1))
        (y (t+1)) (z (t+1)) (hy _ ht) (hz _ ht)
      obtain ⟨hlarge,hcold,hsum⟩ := guards F x t (hm t ht) (o (t+1)) (ho _ ht)
      have hpos (i : Site k) : 0 ≤ a i := (show 0 ≤ (7/8)*curvature row F.m (o (t+1)) i by
        exact mul_nonneg (by norm_num) (mul_nonneg (F.positive i).le (SeparableLogisticSecants.positive _).le)).trans (ha i).1
      have hj : 8 ≤ a (x (t+1)).p := by
        change 16 ≤ curvature row F.m (o (t+1)) (x (t+1)).p at hlarge
        linarith only [hlarge,(ha (x (t+1)).p).1]
      have dec := nonexpanding F (hm t ht) row (unit_length F) (u (t+1)) (u t+e t)
        hpos hj (fun i hi => (ha i).2.trans (hcold i hi)) (hsum.trans (by norm_num)) ((he t ht).trans hf)
      rw [show 2*S (t+1)=2*S t+2*‖e t‖ by unfold S; rw [Finset.sum_range_succ]; ring]
      exact dec.trans (shift F (x t) row (unit_length F) (u t) (e t)
        (mul_nonneg (by norm_num) (hS t)) (ih (Nat.le_of_succ_le ht)))
  intro t ht
  have h : ‖u t‖ ≤ 2*S t := (sq_le_sq₀ (norm_nonneg _) (by have := hS t; positivity)).mp
    ((norm_sq_le F (x t) row (u t)).trans (bound t ht))
  have le : S t ≤ S T := add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (fun i _ _ => norm_nonneg _))
  exact h.trans (mul_le_mul_of_nonneg_left le (by norm_num))

lemma feedback (F : Model k) (x : ℕ → Node F) (T : ℕ) (o : ℕ → Space (Site k))
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (ho : ∀ t ≤ T,∀ i,⟪o t,rowVec F i⟫=score F (x t) i)
    (hbase : ∀ t < T,forward (rowVec F) F.m (o (t+1))=o t)
    (g : (ℕ → Space (Site k)) → ℕ → Space (Site k))
    (small : ∀ y,(∀ t ≤ T,‖y t-o t‖ ≤ 1/8) → (∑ t ∈ Finset.range T,‖g y t‖) ≤ 1/128)
    (lip : ∀ y z,(∀ t ≤ T,‖y t-o t‖ ≤ 1/8) → (∀ t ≤ T,‖z t-o t‖ ≤ 1/8) →
      ∀ A : ℝ,0 ≤ A → (∀ t ≤ T,‖y t-z t‖ ≤ A) →
        (∑ t ∈ Finset.range T,‖g y t-g z t‖) ≤ A/8) :
    ∃ y : ℕ → Space (Site k),y 0=o 0 ∧ (∀ t ≤ T,‖y t-o t‖ ≤ 1/8) ∧
      (∀ t < T,forward (rowVec F) F.m (y (t+1))=y t+g y t) := by
  let V := Space (Site k)
  let P := Fin (T+1) → V
  let c : P := fun t => o t
  let S := Metric.closedBall c (1/8)
  let extend (u : P) (t : ℕ) := u ⟨min t T,by omega⟩
  let φ := forward (rowVec F) F.m
  let a (u : P) (t : ℕ) := φ (extend u (t+1))-extend u t
  let A : P → P := fun u => pack (extend u 0-o 0) (a u)
  let G : P → P := fun u => pack 0 (g (extend u))
  have center (t : ℕ) (ht : t ≤ T) : extend c t=o t := by simp only [extend,c,min_eq_left ht]
  have near (u : P) (hu : u ∈ S) (t : ℕ) (ht : t ≤ T) : ‖extend u t-o t‖ ≤ 1/8 := by
    rw [← center t ht,← dist_eq_norm]
    exact (dist_le_pi_dist u c ⟨min t T,by omega⟩).trans (Metric.mem_closedBall.mp hu)
  have eg : A c=0 := by
    have h : A c=pack 0 (fun _ => 0) := by
      apply (pack_eq _ _ _ _).mpr
      refine ⟨sub_eq_zero.mpr (center _ (Nat.zero_le _)),fun t ht => ?_⟩
      dsimp only [a,φ]; rw [center _ ht,center _ ht.le,hbase t ht,sub_self]
    rw [h]; funext i; cases i using Fin.cases <;> rfl
  have diff : Differentiable ℝ A := by
    have sig : Differentiable ℝ Real.sigmoid := fun x => (Real.hasDerivAt_sigmoid x).differentiableAt
    apply differentiable_pi.mpr
    intro t
    cases t using Fin.cases with
    | zero => change Differentiable ℝ (fun u : P => extend u 0-o 0); unfold extend; fun_prop
    | succ t =>
      change Differentiable ℝ (fun u => a u t)
      unfold a φ forward grad extend
      have inner_diff (j : Fin (T+1)) (i : Site k) : Differentiable ℝ (fun u : P => ⟪u j,rowVec F i⟫) :=
        Differentiable.inner ℝ (f:=fun u : P => u j) (g:=fun _ => rowVec F i) (by fun_prop) (by fun_prop)
      fun_prop
  have stab (u : P) (hu : u ∈ S) (v : P) (hv : v ∈ S) : ‖u-v‖ ≤ 2*cost (A u-A v) := by
    have h := stable F x T o (extend u) (extend v) (fun t => a u t-a v t) hm ho (near u hu) (near v hv)
      (by intro t ht; dsimp only [a,φ]; abel)
    unfold A
    rw [pack_sub,cost_pack,sub_sub_sub_cancel_right,← dist_eq_norm]
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have hi : i.val ≤ T := Nat.le_of_lt_succ i.isLt
    rw [dist_eq_norm]
    simpa only [extend,min_eq_left hi] using h i hi
  have sm (u : P) (hu : u ∈ S) : cost (G u) ≤ 1/128 := by
    dsimp only [G]; rw [cost_pack,norm_zero,zero_add]; exact small _ (near u hu)
  have gl (u : P) (hu : u ∈ S) (v : P) (hv : v ∈ S) : cost (G u-G v) ≤ ‖u-v‖/8 := by
    dsimp only [G]; rw [pack_sub,cost_pack,sub_zero,norm_zero,zero_add,← dist_eq_norm]
    apply lip _ _ (near u hu) (near v hv) _ dist_nonneg
    intro t _
    rw [← dist_eq_norm]; exact dist_le_pi_dist u v ⟨min t T,by omega⟩
  obtain ⟨u,hu,eq⟩ := minimize A G c diff eg stab sm gl
  obtain ⟨h0,h⟩ := (pack_eq _ _ _ _).mp eq
  refine ⟨extend u,sub_eq_zero.mp h0,near u hu,fun t ht => ?_⟩
  exact (sub_eq_iff_eq_add'.mp (h t ht))

end LongTails.Proofs.SeparableLogisticShootingStability
