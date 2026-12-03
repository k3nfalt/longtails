import LongTails.Proofs.SeparableLogisticTimerDataset
import LongTails.Proofs.SeparableLogisticTimerGeometry
import LongTails.Proofs.SeparableLogisticTrajectoryPerturbation
import LongTails.Proofs.SeparableLogisticForcedInverse
import LongTails.Proofs.SeparableLogisticClockConstruction

namespace LongTails.Proofs.SeparableLogisticTimerPhase

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticActiveLift

variable {k : ℕ}

noncomputable def main (q : Site k → ℝ) : Fixed k → ℝ := Sum.elim (fun i => q i.1) (fun _ => 0)
noncomputable def burn (j : Bool) (p n : ℝ) : Fixed k → ℝ :=
  Sum.elim (fun i => if i.2 then 0 else 1) (fun i => if i.1=j then (if i.2 then 0 else 1) else (if i.2 then p else n))
noncomputable def live (j : Bool) (p n : ℝ) : Fixed k → ℝ :=
  Sum.elim (fun _ => 0) (fun i => if i.1=j then 0 else if i.2 then p else n)
noncomputable def massD (G : Frame k) (f : Fixed k → ℝ) (v : E k) : E k :=
  v-charge G (fun i => f i*⟪v,row G i⟫)
noncomputable def meanAt (G : Frame k) (v : E k) := G.g*⟪core v,axis G.F⟫
noncomputable def centeredAt (G : Frame k) (v : E k) := core v-⟪core v,axis G.F⟫ • axis G.F

lemma derivative_eq (G : Frame k) (d : Fixed k → ℝ) (v : E k) :
    SeparableLogisticTimerStep.differential (row G) (fun i => G.clock.h*freq G i) d v=massD G d v := by
  change v-(∑ i,(G.clock.h*freq G i) • ((d i*⟪v,row G i⟫) • row G i))=_
  simp only [massD,charge,smul_smul]

lemma main_core (G : Frame k) (q : Site k → ℝ) :
    core (charge G (main q))=(∑ i : Site k,(G.F.m i*q i/G.ρ) • rowVec G.F i) := by
  rw [cores]
  simp only [movers,pos,neg,main,Sum.elim_inr,add_zero,mul_zero,zero_smul,replica,Sum.elim_inl]
  apply Finset.sum_congr rfl; intro i _
  rw [G.eff]
  congr 1; field_simp [show G.ρ ≠ 0 by linarith only [G.hρ.1]]; ring

lemma main_clock (G : Frame k) (q : Site k → ℝ) (j : Bool) : clockPos (charge G (main q)) j=0 := by
  rw [clocks]; simp [pos,neg,recoil,replica,main]

lemma scaled_mean (G : Frame k) (c : ℝ) :
    (∑ i : Site k,(c*G.F.π i.1) • rowVec G.F i)=(c*Real.sqrt G.F.s) • axis G.F := by
  simp only [← smul_smul,← Finset.smul_sum,mean G.F G.prob]

lemma burn_core (G : Frame k) (j : Bool) (p n : ℝ) :
    core (charge G (burn j p n))=(G.clock.h*G.g*(G.clock.J+4*G.clock.P*p+4*G.clock.N*n)) • axis G.F := by
  rw [cores]
  have hh : (∑ i : Site k,(G.clock.h*G.μ*G.F.π i.1*G.ρ*(replica (burn j p n) i true+replica (burn j p n) i false)/2) • rowVec G.F i)=
      ((G.clock.h*G.μ*G.ρ/2)*Real.sqrt G.F.s) • axis G.F := by
    rw [← scaled_mean]
    apply Finset.sum_congr rfl; intro i _
    simp only [replica,burn,Sum.elim_inl,ite_true,Bool.false_eq_true,ite_false,zero_add]
    congr 1; ring
  rw [hh,← add_smul,← G.drift,G.pitch,← G.axial]
  have hr : G.ratio ≠ 0 := by linarith only [G.hratio]
  congr 1; cases j <;> simp [movers,pos,neg,burn] <;> field_simp [hr] <;> ring

lemma burn_clock (G : Frame k) (j : Bool) (p n : ℝ) :
    clockPos (charge G (burn j p n)) j= -G.clock.h*(G.clock.N+G.clock.B) ∧
    clockPos (charge G (burn j p n)) (!j)=G.clock.h*(G.clock.P*p-G.clock.N*n-G.clock.B) := by
  have hr : recoil G (burn j p n)= -1 := by
    simp [recoil,replica,burn,G.prob]
  rw [clocks,clocks,hr]; cases j <;> constructor <;> norm_num [pos,neg,burn] <;> ring <;> simp

lemma all_core (G : Frame k) :
    core (charge G (fun _ => 1))=(G.clock.h*G.axialMass) • axis G.F := by
  rw [cores]
  have hh : (∑ i : Site k,(G.clock.h*G.μ*G.F.π i.1*G.ρ*(replica (fun _ => 1) i true+replica (fun _ => 1) i false)/2) • rowVec G.F i)=
      ((G.clock.h*G.μ*G.ρ)*Real.sqrt G.F.s) • axis G.F := by
    rw [← scaled_mean]; apply Finset.sum_congr rfl; intro i _; congr 1; dsimp only [replica]; ring
  rw [hh,← add_smul]; congr 1; dsimp only [movers,pos,neg,Frame.axialMass]
  rw [← G.axial]; ring

lemma all_clock (G : Frame k) (j : Bool) :
    clockPos (charge G (fun _ => 1)) j=G.clock.h*(G.clock.P-G.clock.N) := by
  rw [clocks]; simp [pos,neg,recoil,replica]

end LongTails.Proofs.SeparableLogisticTimerPhase

namespace LongTails.Proofs.SeparableLogisticCoreDifferential

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticPhysicalCurvature
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticColdSchedule
open LongTails.Proofs.SeparableLogisticSecantEnergy
open scoped RealInnerProductSpace

variable {k : ℕ}

lemma stable (F : Model k) (x : ℕ → Node F) (T : ℕ) (o u e : ℕ → Space (Site k))
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (ho : ∀ t ≤ T,∀ i,⟪o t,rowVec F i⟫=score F (x t) i)
    (he : ∀ t < T,u t+e t=u (t+1)-∑ i,(curvature (rowVec F) F.m (o (t+1)) i*
      ⟪u (t+1),rowVec F i⟫) • rowVec F i) :
    ∀ t ≤ T,‖u t‖ ≤ 4*(‖u 0‖+∑ t ∈ Finset.range T,‖e t‖) := by
  let row := rowVec F
  let j := fun t => (x (t+1)).p
  let d := fun t => curvature row F.m (o (t+1))
  let a := d
  have spec (t : ℕ) (ht : t < T) : (∀ i,(7/8)*d t i ≤ a t i ∧ a t i ≤ (8/7)*d t i) ∧
      u t+e t=u (t+1)-∑ i,(a t i*⟪u (t+1),row i⟫) • row i := by
    refine ⟨fun i => ?_,he t ht⟩
    have hd : 0 ≤ d t i := mul_nonneg (F.positive _).le (SeparableLogisticSecants.positive _).le
    dsimp only [a]; constructor <;> linarith only [hd]
  let A := fun t => (a t (j t)*⟪u (t+1),row (j t)⟫)^2
  let C := fun t => ∑ i,envelope F x i (t+1)*⟪u (t+1),row i⟫^2
  let V := fun t => ‖u (t+1)-u t‖^2
  have hguard (t : ℕ) (ht : t < T) := guards F x t (hm t ht) (o (t+1)) (ho (t+1) ht)
  have hp (t : ℕ) (ht : t < T) : 8 ≤ a t (j t) := by
    have hh : 16 ≤ d t (j t) := (hguard t ht).1
    linarith only [hh,((spec t ht).1 (j t)).1]
  have hstep (t : ℕ) (ht : t < T) :
      A t/4 ≤ ‖u t‖^2-‖u (t+1)‖^2+3*C t+2*‖u t‖*‖e t‖+‖e t‖^2 ∧
        V t ≤ 4*A t+4*C t+2*‖e t‖^2 := by
    have ha' (i : Site k) : 0 ≤ a t i := (show 0 ≤ (7/8)*d t i by
      apply mul_nonneg (by norm_num)
      exact mul_nonneg (F.positive i).le (SeparableLogisticSecants.positive _).le).trans ((spec t ht).1 i).1
    exact SeparableLogisticSecantEnergy.single row (unit_length F) (a t) (fun i => envelope F x i (t+1))
      (j t) (u (t+1)) (u t) (e t) ha' (hp t ht) (fun i => envelope_pos F x i (t+1)) (fun i hi =>
        ((spec t ht).1 i).2.trans ((hguard t ht).2.1 i hi)) ((hguard t ht).2.2.1.trans (by norm_num)) (spec t ht).2
  exact SeparableLogisticInverseForcing.forced (fun t => ‖u t‖) A C V (fun t => ‖e t‖) T
    (fun t => norm_nonneg _) (fun t => sq_nonneg _) (fun t => norm_nonneg _) (fun t ht => (hstep t ht).1)
    (fun t ht => (hstep t ht).2) (fun n hn => SeparableLogisticColdEnergy.charge F x row (unit_length F)
      u (fun t => a t (j t)) T n hn hm (fun t ht => hp t (ht.trans_le hn)))

end LongTails.Proofs.SeparableLogisticCoreDifferential

namespace LongTails.Proofs.SeparableLogisticTimerJacobian

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPriority

variable {k : ℕ}

noncomputable def axialCoeff (G : Frame k) (d : Site k → ℝ) :=
  G.clock.h*G.μ*G.a^2*(∑ i : Site k,G.F.π i.1*d i)

lemma main_blocks (G : Frame k) (d : Site k → ℝ) (v : E k) :
    core (massD G (main d) v)=core v-∑ i : Site k,(G.F.m i*d i*⟪core v,rowVec G.F i⟫) • rowVec G.F i ∧
    (∀ j,clockPos (massD G (main d) v) j=clockPos v j-axialCoeff G d*(clockPos v true+clockPos v false)) ∧
    coord (massD G (main d) v) 2=coord v 2 := by
  let f := fun i => main d i*⟪v,row G i⟫
  have hr (i : Site k) (b : Bool) : replica f i b=d i*(G.ρ*⟪core v,rowVec G.F i⟫+sign b*G.a*2*(clockPos v true+clockPos v false)) := by
    change d i*⟪v,row G (.inl (i,b))⟫=_; rw [read_rep]
  have hp (j : Bool) : pos f j=0 := by simp [f,pos,main]
  have hn (j : Bool) : neg f j=0 := by simp [f,neg,main]
  refine ⟨?_,fun j => ?_,?_⟩
  · change core (v-charge G f)=_
    rw [core_sub,cores,show movers G f=0 by simp [movers,hp,hn],mul_zero,zero_smul,add_zero]
    congr 1; apply Finset.sum_congr rfl; intro i _; rw [hr,hr,G.eff]; congr 1; simp [sign]; ring
  · change clockL j (v-charge G f)=_
    rw [map_sub,clock_apply,clock_apply,clocks,hp,hn]
    have he : recoil G f=(∑ i : Site k,G.F.π i.1*d i)*(4*G.a*(clockPos v true+clockPos v false)) := by
      rw [recoil,Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [hr,hr]; simp [sign]; ring
    rw [he,← G.recoil]; dsimp only [axialCoeff]; ring
  · change coord (v-charge G f) 2=_; rw [coord_sub,private_zero,sub_zero]

lemma burn_blocks (G : Frame k) (j : Bool) (p n : ℝ) (v : E k) :
    let X := G.clock.h*G.clock.P*p
    let Y := G.clock.h*G.clock.N*n
    let u := meanAt G v
    let l := clockPos v (!j)
    let v' := massD G (live j p n) v
    meanAt G v'=(1-4*G.clock.s*(X+Y))*u-4*G.clock.s*(X-Y)*l ∧
    clockPos v' (!j)=(Y-X)*u+(1-X-Y)*l ∧ clockPos v' j=clockPos v j ∧
    centeredAt G v'=centeredAt G v ∧ coord v' 2=coord v 2 := by
  let f := fun i => live j p n i*⟪v,row G i⟫
  let u := meanAt G v
  let l := clockPos v (!j)
  have hr (i : Site k) (b : Bool) : replica f i b=0 := by simp [replica,f,live]
  have hp₀ : pos f j=0 := by simp [pos,f,live]
  have hn₀ : neg f j=0 := by simp [neg,f,live]
  have hp : pos f (!j)=p*(u+l) := by
    cases j <;> simp [pos,f,live,read_move,u,l,meanAt,sign] <;> exact Or.inl rfl
  have hn : neg f (!j)=n*(u-l) := by
    cases j <;> simp [neg,f,live,read_move,u,l,meanAt,sign,sub_eq_add_neg] <;> exact Or.inl rfl
  let S := G.clock.h*G.g*(4*G.clock.P*(p*(u+l))+4*G.clock.N*(n*(u-l)))
  have hmc : movers G f=4*G.clock.P*(p*(u+l))+4*G.clock.N*(n*(u-l)) := by
    cases j <;> simp_all [movers]
  have corecharge : core (charge G f)=S • axis G.F := by rw [cores,hmc]; simp only [hr,add_zero,mul_zero,zero_div,zero_smul,Finset.sum_const_zero,zero_add]; rfl
  have cored : core (massD G (live j p n) v)=core v-S • axis G.F := by change core (v-charge G f)=_; rw [core_sub,corecharge]
  have haxis : ⟪core (massD G (live j p n) v),axis G.F⟫=⟪core v,axis G.F⟫-S := by
    rw [cored,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,(projected G.F G.prob).1]; ring
  have hrec : recoil G f=0 := by simp [recoil,hr]
  have hclk (b : Bool) : clockPos (massD G (live j p n) v) b=clockPos v b-G.clock.h*(G.clock.P*pos f b-G.clock.N*neg f b) := by
    change clockL b (v-charge G f)=_; rw [map_sub,clock_apply,clock_apply,clocks,hrec,mul_zero,zero_add]
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold meanAt; rw [haxis,G.s]; dsimp only [S,u,meanAt,l]; ring
  · rw [hclk,hp,hn]; dsimp only [u,l]; ring
  · rw [hclk,hp₀,hn₀]; ring
  · unfold centeredAt; rw [haxis,cored,sub_smul]; abel
  · change coord (v-charge G f) 2=_; rw [coord_sub,private_zero,sub_zero]

end LongTails.Proofs.SeparableLogisticTimerJacobian

namespace LongTails.Proofs.SeparableLogisticTimerHelper

open scoped RealInnerProductSpace

open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerGroups
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerRow

variable {k : ℕ}

noncomputable def privateAxis : E k := join 0 0 0 1
noncomputable def helper (G : Frame k) (s : E k) :=
  (1/(G.clock.h*G.ν)) • ((2:ℝ) • visible s-charge G (fun _ => 1))+(1/2:ℝ) • privateAxis

noncomputable def axial (G : Frame k) (s : E k) := ⟪core s,axis G.F⟫

lemma axis_unit (G : Frame k) : ⟪axis G.F,axis G.F⟫=1 := by
  rw [real_inner_self_eq_norm_sq,(projected G.F G.prob).1,one_pow]

lemma projection (G : Frame k) (s : E k) : ⟪centeredAt G s,axis G.F⟫=0 := by simp [centeredAt,inner_sub_left,real_inner_smul_left,(projected G.F G.prob).1]

lemma euclidean (G : Frame k) (v w : E k) :
    ⟪v,w⟫=axial G v*axial G w+⟪centeredAt G v,centeredAt G w⟫+
      4*clockPos v true*clockPos w true+4*clockPos v false*clockPos w false+coord v 2*coord w 2 := by
  have hc : ⟪centeredAt G v,centeredAt G w⟫=⟪core v,core w⟫-axial G v*axial G w := by
    simp only [centeredAt,axial,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,axis_unit]
    rw [real_inner_comm (axis G.F) (core w)]; ring
  rw [hc,dot]; change _=axial G v*axial G w+(⟪core v,core w⟫-axial G v*axial G w)+
    4*(coord v 0/2)*(coord w 0/2)+4*(coord v 1/2)*(coord w 1/2)+coord v 2*coord w 2
  ring

lemma chord (G : Frame k) (v : E k) : |axial G v| ≤ ‖v‖ ∧ ‖centeredAt G v‖ ≤ ‖v‖ := by
  have ha := abs_real_inner_le_norm (core v) (axis G.F)
  rw [(projected G.F G.prob).1,mul_one] at ha
  refine ⟨ha.trans (estimates v).1,?_⟩
  have h := euclidean G v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith only [h,sq_nonneg (axial G v),sq_nonneg (clockPos v true),sq_nonneg (clockPos v false),sq_nonneg (coord v 2)]

lemma coordinate (G : Frame k) (s : E k) :
    axial G (helper G s)=(2*axial G s/G.clock.h-G.axialMass)/G.ν ∧
    centeredAt G (helper G s)=(2/(G.clock.h*G.ν)) • centeredAt G s ∧
    (∀ j,clockPos (helper G s) j=(2*clockPos s j/G.clock.h-(G.clock.P-G.clock.N))/G.ν) ∧
    coord (helper G s) 2=1/2 := by
  have hp : G.clock.h ≠ 0 := by linarith only [G.clock.huge]
  have hn : G.ν ≠ 0 := by linarith only [G.hν.1]
  have hc : core (helper G s)=(1/(G.clock.h*G.ν)) • ((2:ℝ) • core s-(G.clock.h*G.axialMass) • axis G.F) := by
    simp [helper,visible,privateAxis,all_core]
  have hx : axial G (helper G s)=(2*axial G s/G.clock.h-G.axialMass)/G.ν := by
    unfold axial; rw [hc,real_inner_smul_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,axis_unit]; field_simp
  refine ⟨hx,?_,fun j => ?_,?_⟩
  · change core (helper G s)-axial G (helper G s) • axis G.F=_
    rw [hc,hx]; change _=(2/(G.clock.h*G.ν)) • (core s-axial G s • axis G.F)
    simp only [smul_sub,smul_smul]
    match_scalars <;> field_simp [hp,hn] ; ring
  · change clockL j (helper G s)=_
    rw [helper,map_add,map_smul,map_sub,map_smul,map_smul,clock_apply,clock_apply,clock_apply,all_clock]
    cases j <;> simp [privateAxis,visible,clockPos,key]; all_goals field_simp
  · simp [helper,privateAxis,visible,private_zero]

lemma lip (G : Frame k) (s t : E k) : ‖helper G s-helper G t‖ ≤ 8*‖s-t‖ := by
  have hp : 0 < G.clock.h := by linarith only [G.clock.huge]
  have hn : 0 < G.ν := by linarith only [G.hν.1]
  have eq : helper G s-helper G t=(2/(G.clock.h*G.ν)) • visible (s-t) := by
    rw [← visible_sub]; simp only [helper,smul_sub,smul_smul]
    rw [show (1/(G.clock.h*G.ν))*2=2/(G.clock.h*G.ν) by ring]; abel
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hsc : 2/(G.clock.h*G.ν) ≤ 8 := (div_le_iff₀ (mul_pos hp hn)).mpr (by
    nlinarith only [mul_le_mul G.clock.huge G.hν.1 (by norm_num) hp.le])
  exact mul_le_mul hsc (visible_norm _) (norm_nonneg _) (by norm_num)

lemma first (G : Frame k) (s : E k) (hs : coord s 2=G.clock.h*G.ν/4) :
    SeparableLogisticTimerStep.forward (row G) (fun i => G.clock.h*freq G i) (G.clock.h*G.ν) (helper G) s 0=s := by
  have hp : G.clock.h ≠ 0 := by linarith only [G.clock.huge]
  have hn : G.ν ≠ 0 := by linarith only [G.hν.1]
  have sum : (∑ i : Fixed k,(G.clock.h*freq G i) • kick (row G i) (0:E k))=(1/2:ℝ) • charge G (fun _ => 1) := by
    rw [charge,Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _
    simp [kick,SeparableLogisticTimerRow.q,Real.sigmoid_zero,smul_smul,mul_comm]
  rw [SeparableLogisticTimerStep.forward,sum,zero_add]
  simp only [kick,SeparableLogisticTimerRow.q,inner_zero_left,neg_zero,Real.sigmoid_zero]
  have cancel : G.clock.h*G.ν*((2:ℝ)⁻¹*(1/(G.clock.h*G.ν)))=1/2 := by field_simp
  have hv : (1/2:ℝ) • charge G (fun _ => 1)+
      (G.clock.h*G.ν) • ((2:ℝ)⁻¹ • helper G s)=visible s+(G.clock.h*G.ν/4) • privateAxis := by
    simp only [helper,smul_add,smul_sub,smul_smul]
    match_scalars <;> field_simp [hp,hn] <;> ring
  have he : visible s+(G.clock.h*G.ν/4) • privateAxis=s := by
    apply SeparableLogisticTimerSpace.eq <;> simp [visible,privateAxis,hs]
  exact hv.trans he

end LongTails.Proofs.SeparableLogisticTimerHelper

namespace LongTails.Proofs.SeparableLogisticTimerStates

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTimerFrame
open LongTails.Proofs.SeparableLogisticTimerCharges
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticTimerPhase
open LongTails.Proofs.SeparableLogisticTimerSpace
open LongTails.Proofs.SeparableLogisticTimerHelper
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticClockRun
open LongTails.Proofs.SeparableLogisticClockSlice

variable {k : ℕ}

lemma ext_pos {v w : E k} (h : core v=core w) (hc : ∀ j,clockPos v j=clockPos w j)
    (hp : coord v 2=coord w 2) : v=w := by
  apply SeparableLogisticTimerSpace.eq h _ _ hp
  · have hh := hc true; change coord v 0/2=coord w 0/2 at hh; linarith only [hh]
  · have hh := hc false; change coord v 1/2=coord w 1/2 at hh; linarith only [hh]

noncomputable def corePt (G : Frame k) (x : Node G.F) (z : ℝ) := put ((1/G.ρ) • SeparableLogisticTimerLift.w G.F x) (fun _ => 0) z
noncomputable def primary (G : Frame k) (x : Node G.F) (i : Site k) := Real.sigmoid (-score G.F x i)

lemma core_read (G : Frame k) (x : Node G.F) (z : ℝ) (i : Site k) (b : Bool) :
    ⟪corePt G x z,row G (.inl (i,b))⟫=score G.F x i := by
  rw [read_rep]; simp only [corePt,put_read,add_zero,mul_zero]; simp only [put,core_join,real_inner_smul_left,SeparableLogisticTimerLift.scores]
  field_simp [show G.ρ ≠ 0 by linarith only [G.hρ.1]]

lemma core_mean (G : Frame k) (x : Node G.F) (z : ℝ) :
    meanAt G (corePt G x z)=G.ratio*massMean G.F (score G.F x) := by
  have he := inner_axis G.F G.prob (SeparableLogisticTimerLift.w G.F x)
  rw [SeparableLogisticTimerLift.w,SeparableLogisticTimerRealise.prescribed] at he
  rw [← he,meanAt,G.pitch,← G.axial]; dsimp only [meanAt,corePt,put,core_join,SeparableLogisticTimerLift.w]
  rw [real_inner_smul_left]; field_simp [show G.ρ ≠ 0 by linarith only [G.hρ.1]]

lemma core_step (G : Frame k) (x : ℕ → Node G.F) (T : ℕ) (hm : ∀ t < T,SeparableLogisticControlledTrace.Move G.F (x t) (x (t+1)))
    (t : ℕ) (ht : t<T) (z : ℝ) :
    corePt G (x t) z=corePt G (x (t+1)) z+charge G (main (primary G (x (t+1)))) := by
  apply ext_pos
  · rw [core_add,main_core]
    dsimp only [corePt,put,core_join]
    rw [← SeparableLogisticTimerLift.dynamic G.F x T hm t ht,SeparableLogisticPhysicalInverse.forward,smul_add,Finset.smul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; rw [smul_smul]; congr 1
    simp only [SeparableLogisticPhysicalInverse.grad,SeparableLogisticTimerLift.scores,primary]; ring
  · intro j; change clockL j _=clockL j (_+_); rw [map_add,clock_apply,clock_apply,clock_apply,main_clock]; simp [corePt,put_read]
  · simp [corePt,put,private_zero]

noncomputable def spin (j : Bool) (hi lo : ℝ) (b : Bool) := if b=j then hi else lo
noncomputable def clockPt (G : Frame k) (W : Base k) (v : State G.clock) (j : Bool) (z : ℝ) :=
  put (W+(v.A/G.g) • axis G.F) (spin j v.high v.low) z

lemma clock_mean (G : Frame k) (W : Base k) (hW : ⟪W,axis G.F⟫=0)
    (v : State G.clock) (j : Bool) (z : ℝ) : meanAt G (clockPt G W v j z)=v.A := by
  simp only [meanAt,clockPt,put,core_join,inner_add_left,hW,real_inner_smul_left,axis_unit,zero_add,mul_one]
  field_simp [G.hg.ne']

lemma clock_top (G : Frame k) (W : Base k) (hW : ⟪W,axis G.F⟫=0)
    (v : State G.clock) (j : Bool) (z : ℝ) : centeredAt G (clockPt G W v j z)=W := by
  simp only [centeredAt,clockPt,put,core_join,inner_add_left,hW,real_inner_smul_left,axis_unit,zero_add,mul_one,add_sub_cancel_right]

lemma splice (G : Frame k) (x : Node G.F) (v : State G.clock) (j : Bool) (z : ℝ)
    (hA : v.A=meanAt G (corePt G x z)) (hhi : v.high=0) (hlo : v.low=0) :
    clockPt G (centeredAt G (corePt G x z)) v j z=corePt G x z := by
  apply ext_pos
  · change centeredAt G (corePt G x z)+(v.A/G.g) • axis G.F=core (corePt G x z)
    rw [hA,meanAt,mul_div_cancel_left₀ _ G.hg.ne',centeredAt,sub_add_cancel]
  · intro b; simp [clockPt,corePt,put_read,spin,hhi,hlo]
  · rfl

lemma clock_step (G : Frame k) (W : Base k) (v u : State G.clock) (m : SeparableLogisticClockRun.Move G.clock v u)
    (j : Bool) (z : ℝ) :
    let r := response G.clock u.A v.high
    clockPt G W v j z=clockPt G W u (!j) z+charge G (burn (!j) (Real.sigmoid r) (Real.sigmoid (-2*u.A-r))) := by
  dsimp only
  let r := response G.clock u.A v.high
  let p := Real.sigmoid r
  let n := Real.sigmoid (-2*u.A-r)
  have hm := m.mean
  change u.A+G.clock.h*G.clock.s*(G.clock.J+4*G.clock.P*p+4*G.clock.N*n)=v.A at hm
  have hl := (response_spec G.clock u.axial v.highRange).2
  change -u.A-r+G.clock.h*(G.clock.P*p-G.clock.N*n-G.clock.B)=v.high at hl
  apply ext_pos
  · rw [core_add,burn_core]
    change W+(v.A/G.g) • axis G.F=W+(u.A/G.g) • axis G.F+(G.clock.h*G.g*(G.clock.J+4*G.clock.P*p+4*G.clock.N*n)) • axis G.F
    rw [add_assoc,← add_smul]; congr 2; rw [← hm,G.s]; field_simp [G.hg.ne']
  · intro b; change clockL b _=clockL b (_+_); rw [map_add,clock_apply,clock_apply,clock_apply]
    simp only [clockPt,put_read]; change spin j v.high v.low b=spin (!j) u.high u.low b+clockPos (charge G (burn (!j) p n)) b
    by_cases hb : b= !j
    · subst b; rw [(burn_clock G (!j) p n).1,m.high]; cases j <;> simp [spin]
    · have hb' : b= !(!j) := by cases j <;> cases b <;> simp_all
      subst b; rw [(burn_clock G (!j) p n).2,m.low]
      change spin j v.high v.low (!(!j))=spin (!j) u.high (-u.A-r) (!(!j))+G.clock.h*(G.clock.P*p-G.clock.N*n-G.clock.B)
      cases j <;> simpa [spin] using hl.symm
  · simp [clockPt,put,private_zero]

end LongTails.Proofs.SeparableLogisticTimerStates
