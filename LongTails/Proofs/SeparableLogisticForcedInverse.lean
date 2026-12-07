import LongTails.Proofs.SeparableLogisticDormantCurvature
import LongTails.Proofs.SeparableLogisticLiftedInverse

namespace LongTails.Proofs.SeparableLogisticInverseForcing

open LongTails.Proofs.SeparableLogisticInverseEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma single (u x z f v : E) {a L q : ℝ} (hx : ‖x‖=1) (ha : 8 ≤ a) (hz : ‖z‖^2 ≤ L)
    (hinner : ⟪u,z⟫ ≤ L) (hq : q=a*⟪u,x⟫) (hv : v+f=u-(q • x+z)) :
    q^2/4 ≤ ‖v‖^2-‖u‖^2+3*L+2*‖v‖*‖f‖+‖f‖^2 ∧
      ‖u-v‖^2 ≤ 4*q^2+4*L+2*‖f‖^2 := by
  obtain ⟨h₁,h₂⟩ := step u x z hx ha hz hinner hq
  rw [← hv] at h₁
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v f) 2
  have heq : u-v=q • x+z+f := by rw [eq_sub_iff_add_eq] at hv; rw [← hv]; abel
  have hm := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (q • x+z) f) 2
  rw [heq]
  constructor <;> nlinarith only [hh,h₁,hm,h₂,sq_nonneg (‖q • x+z‖-‖f‖)]

lemma forced (size active cold travel e : ℕ → ℝ) (T : ℕ) (hs : ∀ j,0 ≤ size j)
    (ha : ∀ j,0 ≤ active j) (he : ∀ j,0 ≤ e j)
    (hg : ∀ t < T,active t/4 ≤ (size t)^2-(size (t+1))^2+3*cold t+2*size t*e t+(e t)^2)
    (hm : ∀ t < T,travel t ≤ 4*active t+4*cold t+2*(e t)^2)
    (hc : ∀ t ≤ T,(∑ j ∈ Finset.range t,cold j) ≤ ((size 0)^2+
        (∑ j ∈ Finset.range t,active j)+∑ j ∈ Finset.range t,travel j)/100) :
    ∀ t ≤ T,size t ≤ 4*(size 0+∑ j ∈ Finset.range T,e j) := by
  let D := ∑ j ∈ Finset.range T,e j
  have hD : 0 ≤ D := Finset.sum_nonneg (fun j _ => he j)
  have hn : (Finset.range (T+1)).Nonempty := ⟨0,by simp⟩
  obtain ⟨t,ht,hmx⟩ := Finset.exists_max_image _ size hn
  have hT := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have htD : (∑ j ∈ Finset.range t,e j) ≤ D :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) (fun j _ _ => he j)
  have heD (j : ℕ) (hj : j ∈ Finset.range t) : e j ≤ D :=
    (Finset.single_le_sum (fun j _ => he j) hj).trans htD
  have hbound (j : ℕ) (hj : j ∈ Finset.range t) : size j ≤ size t :=
    hmx j (Finset.range_mono (by omega : t ≤ T+1) hj)
  have hsq : (∑ j ∈ Finset.range t,(e j)^2) ≤ D^2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range t,D*e j := Finset.sum_le_sum fun j hj => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (heD j hj) (he j)
      _ ≤ _ := by rw [← Finset.mul_sum,sq]; exact mul_le_mul_of_nonneg_left htD hD
  have hse : (∑ j ∈ Finset.range t,2*size j*e j) ≤ 2*size t*D := by
    apply le_trans (Finset.sum_le_sum (s := Finset.range t) (fun j hj =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound j hj) (by norm_num : (0:ℝ) ≤ 2)) (he j)))
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left htD (mul_nonneg (by norm_num) (hs t))
  have h₁ := Finset.sum_le_sum (s := Finset.range t) (fun j hj => hg j ((Finset.mem_range.mp hj).trans_le hT))
  have h₂ := Finset.sum_le_sum (s := Finset.range t) (fun j hj => hm j ((Finset.mem_range.mp hj).trans_le hT))
  simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_range_sub',← Finset.mul_sum] at h₁ h₂
  have hst : size t ≤ 4*(size 0+D) := by
    by_contra! hh
    have hpos : 0 < size t := by linarith [hs 0]
    have hec := mul_le_mul_of_nonneg_right (show 4*D ≤ size t by linarith [hs 0]) hD
    have hex := mul_le_mul_of_nonneg_right (show 4*size 0 ≤ size t by linarith) (hs 0)
    nlinarith only [h₁,h₂,hse,hsq,hc t hT,Finset.sum_nonneg (s := Finset.range t) (fun j _ => ha j),
      mul_lt_mul_of_pos_right hh hpos,hec,hex]
  intro j hj
  exact (hmx j (Finset.mem_range.mpr (by omega))).trans hst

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

lemma single (x : ι → E) (hx : ∀ i,‖x i‖=1) (a w : ι → ℝ) (j : ι) (u v f : E)
    (ha : ∀ i,0 ≤ a i) (hd : 8 ≤ a j) (hw : ∀ i,0 ≤ w i) (hrest : ∀ i ≠ j,a i ≤ w i)
    (hc : ∑ i,w i ≤ 1) (he : v+f=u-∑ i,(a i*⟪u,x i⟫) • x i) :
    let q := a j*⟪u,x j⟫
    let C := ∑ i,w i*⟪u,x i⟫^2
    q^2/4 ≤ ‖v‖^2-‖u‖^2+3*C+2*‖v‖*‖f‖+‖f‖^2 ∧
      ‖u-v‖^2 ≤ 4*q^2+4*C+2*‖f‖^2 := by
  let S := Finset.univ.erase j
  have hr : ∑ i ∈ S,a i ≤ 1 := (Finset.sum_le_sum (fun i hi => hrest i (Finset.mem_erase.mp hi).1)).trans
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => hw i)).trans hc)
  have hR := residual x hx u a S ha hr
  have hL : (∑ i ∈ S,a i*⟪u,x i⟫^2) ≤ ∑ i,w i*⟪u,x i⟫^2 :=
    (Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hrest i (Finset.mem_erase.mp hi).1) (sq_nonneg _))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _)))
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j),add_comm (∑ i ∈ Finset.univ.erase j,_)] at he
  exact SeparableLogisticInverseForcing.single u (x j) _ f v (hx j) hd (hR.1.trans hL) (hR.2.le.trans hL) rfl he

end LongTails.Proofs.SeparableLogisticSecantEnergy

namespace LongTails.Proofs.SeparableLogisticColdEnergy

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticColdSchedule
open LongTails.Proofs.SeparableLogisticAgeCharge
open scoped RealInnerProductSpace

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma proj_bound (u v x : E) (hx : ‖x‖=1) : (⟪u,x⟫-⟪v,x⟫)^2 ≤ ‖u-v‖^2 := by
  have h := abs_real_inner_le_norm (u-v) x
  rw [hx,mul_one,inner_sub_left] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma primary (u : ℝ) {a : ℝ} (ha : 8 ≤ a) : u^2 ≤ (a*u)^2 := by
  have hh := mul_le_mul_of_nonneg_right (show 1 ≤ a^2 by nlinarith [sq_nonneg (a-1)]) (sq_nonneg u)
  nlinarith only [hh]

lemma charge (F : Model k) (x : ℕ → Node F) (row : Site k → E) (hx : ∀ i,‖row i‖=1)
    (u : ℕ → E) (a : ℕ → ℝ) (T n : ℕ) (hn : n ≤ T) (hm : ∀ t < T,Move F (x t) (x (t+1)))
    (ha : ∀ t < n,8 ≤ a t) :
    let A := fun t => (a t*⟪u (t+1),row (x (t+1)).p⟫)^2
    let C := fun t => ∑ i,envelope F x i (t+1)*⟪u (t+1),row i⟫^2
    let V := fun t => ‖u (t+1)-u t‖^2
    (∑ t ∈ Finset.range n,C t) ≤ ((‖u 0‖)^2+(∑ t ∈ Finset.range n,A t)+∑ t ∈ Finset.range n,V t)/100 := by
  classical
  let A := fun t => (a t*⟪u (t+1),row (x (t+1)).p⟫)^2
  let V := fun t => ‖u (t+1)-u t‖^2
  let B := ‖u 0‖^2+(∑ t ∈ Finset.range n,A t)+∑ t ∈ Finset.range n,V t
  have hB : 0 ≤ B := by dsimp only [B,A,V]; positivity
  have hrow (i : Site k) : (∑ t ∈ Finset.range n,envelope F x i (t+1)*⟪u (t+1),row i⟫^2) ≤ delta F i*B := by
    let v := fun t => ⟪u (min t n),row i⟫
    let w := envelope F x i
    have hδ : 0 ≤ delta F i := div_nonneg (by norm_num) (sq_nonneg _)
    have h := partition v w (fired x i) (n+1) (delta F i) hδ (envelope_pos F x i)
      (fun s m hs hm' hstart hno => block F x hm i s m hs (by omega) hstart hno)
    have hz : (v 0)^2 ≤ ‖u 0‖^2 := by
      have hh := abs_real_inner_le_norm (u 0) (row i)
      rw [hx,mul_one] at hh
      simpa only [v,Nat.zero_min,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    have hsel : (∑ t ∈ Finset.range (n+1),if fired x i t then (v t)^2 else 0) ≤
        ∑ t ∈ Finset.range n,A t := by
      rw [Finset.sum_range_succ',ite_eq_right (show ¬fired x i 0 from fun h => Nat.lt_irrefl 0 h.1),add_zero]
      apply Finset.sum_le_sum
      intro t ht; have htn := Finset.mem_range.mp ht
      dsimp only [v]; rw [Nat.min_eq_left htn]
      split
      next h =>
        rw [h.2]; exact primary _ (ha t htn)
      next => exact sq_nonneg _
    have htravel : (∑ t ∈ Finset.range (n+1),(v (t+1)-v t)^2) ≤ ∑ t ∈ Finset.range n,V t := by
      rw [Finset.sum_range_succ]
      have hend : v (n+1)=v n := by dsimp only [v]; rw [Nat.min_eq_right (by omega),Nat.min_self]
      rw [hend,sub_self,zero_pow (by decide),add_zero]
      apply Finset.sum_le_sum; intro t ht
      have htn := Finset.mem_range.mp ht
      dsimp only [v,V]; rw [Nat.min_eq_left htn,Nat.min_eq_left htn.le]
      exact proj_bound _ _ _ (hx i)
    have heq : (∑ j ∈ Finset.range (n+1),w j*(v j)^2)=(∑ t ∈ Finset.range n,envelope F x i (t+1)*⟪u (t+1),row i⟫^2) := by
      have hw : w 0=0 := by dsimp only [w,envelope]; simp
      rw [Finset.sum_range_succ',hw,zero_mul,add_zero]; apply Finset.sum_congr rfl
      intro j hj; simp only [w,v,Nat.min_eq_left (Finset.mem_range.mp hj)]
    rw [← heq]
    apply h.trans; exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hz hsel) htravel) hδ
  dsimp only; rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)).trans
  rw [← Finset.sum_mul]
  have h := mul_le_mul_of_nonneg_right (SeparableLogisticColdSchedule.total F) hB
  change _ ≤ B/100
  linarith only [h]

end LongTails.Proofs.SeparableLogisticColdEnergy

namespace LongTails.Proofs.SeparableLogisticShootingStability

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

lemma stable (F : Model k) (x : ℕ → Node F) (T : ℕ) (o y z e : ℕ → Space (Site k))
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (ho : ∀ t ≤ T,∀ i,⟪o t,rowVec F i⟫=score F (x t) i)
    (hy : ∀ t ≤ T,‖y t-o t‖ ≤ 1/8) (hz : ∀ t ≤ T,‖z t-o t‖ ≤ 1/8)
    (he : ∀ t < T,y t-z t+e t=forward (rowVec F) F.m (y (t+1))-forward (rowVec F) F.m (z (t+1))) :
    ∀ t ≤ T,‖y t-z t‖ ≤ 4*(‖y 0-z 0‖+∑ t ∈ Finset.range T,‖e t‖) := by
  let u := fun t => y t-z t
  let row := rowVec F
  let j := fun t => (x (t+1)).p
  let d := fun t => curvature row F.m (o (t+1))
  have exists_a (t : ℕ) (ht : t < T) := coefficients row F.m F.positive (unit_length F) (o (t+1))
    (y (t+1)) (z (t+1)) (hy (t+1) ht) (hz (t+1) ht)
  let a (t : ℕ) := if ht : t < T then (exists_a t ht).choose else (fun _ : Site k => 0)
  have spec (t : ℕ) (ht : t < T) : (∀ i,(7/8)*d t i ≤ a t i ∧ a t i ≤ (8/7)*d t i) ∧
      u t+e t=u (t+1)-∑ i,(a t i*⟪u (t+1),row i⟫) • row i := by
    dsimp only [a]; rw [dite_eq_left ht]
    exact ⟨(exists_a t ht).choose_spec.1,(he t ht).trans (exists_a t ht).choose_spec.2⟩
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

lemma forced (F : Model k) (x : ℕ → Node F) (T : ℕ) (o e : ℕ → Space (Site k))
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (ho : ∀ t ≤ T,∀ i,⟪o t,rowVec F i⟫=score F (x t) i)
    (hbase : ∀ t < T,forward (rowVec F) F.m (o (t+1))=o t)
    (hsmall : (∑ t ∈ Finset.range T,‖e t‖) ≤ 1/128) :
    ∃ y : ℕ → Space (Site k),y 0=o 0 ∧ (∀ t ≤ T,‖y t-o t‖ ≤ 1/8) ∧
      (∀ t < T,forward (rowVec F) F.m (y (t+1))=y t+e t) := by
  let D := ∑ t ∈ Finset.range T,‖e t‖
  have h (n : ℕ) (hn : n ≤ T) : ∃ y : ℕ → Space (Site k),y 0=o 0 ∧
      (∀ t ≤ n,‖y t-o t‖ ≤ 1/8) ∧ ∀ t < n,forward (rowVec F) F.m (y (t+1))=y t+e t := by
    induction n with
    | zero => exact ⟨o,rfl,by simp,by simp⟩
    | succ n ih =>
      have hnt : n < T := hn
      obtain ⟨y,hy0,hy,he⟩ := ih hnt.le
      have hdiff := stable F x n o y o e (fun t ht => hm t (ht.trans_le hnt.le)) (fun t ht => ho t (ht.trans hnt.le))
        hy (fun t _ => by simp) (by intro t ht; rw [he t ht,hbase t (ht.trans_le hnt.le)]; abel) n le_rfl
      rw [hy0,sub_self,norm_zero,zero_add] at hdiff
      have hsum : (∑ t ∈ Finset.range n,‖e t‖) ≤ D :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnt.le) (fun t _ _ => norm_nonneg _)
      have hen : ‖e n‖ ≤ D := Finset.single_le_sum (fun t _ => norm_nonneg (e t)) (Finset.mem_range.mpr hnt)
      let z := y n+e n-o n
      have hz : ‖z‖ ≤ 1/16 := by
        have heq : z=(y n-o n)+e n := by dsimp only [z]; abel
        rw [heq]; apply (norm_add_le ..).trans
        change D ≤ 1/128 at hsmall
        linarith only [hsum,hdiff,hen,hsmall]
      have hg := guards F x n (hm n hnt) (o (n+1)) (ho (n+1) hn)
      obtain ⟨u,hu,heq⟩ := solve (rowVec F) F.m F.positive (unit_length F) (o (n+1)) z
        (x (n+1)).p hz hg.1 hg.2.2.2
      rw [hbase n hnt] at heq
      let y' := Function.update y (n+1) (o (n+1)+u)
      have hearly (t : ℕ) (ht : t ≤ n) : y' t=y t := Function.update_of_ne (by omega) ..
      have hlast : y' (n+1)=o (n+1)+u := Function.update_self ..
      refine ⟨y',(hearly 0 (Nat.zero_le _)).trans hy0,?_,?_⟩
      · intro t ht
        by_cases hh : t=n+1
        · subst t; rw [hlast,show o (n+1)+u-o (n+1)=u by abel]; exact hu
        · rw [hearly t (by omega)]; exact hy t (by omega)
      · intro t ht
        rw [hearly t (by omega)]
        by_cases hh : t=n
        · subst t; rw [hlast,heq]; dsimp only [z]; abel
        · rw [hearly (t+1) (by omega)]; exact he t (by omega)
  exact h T le_rfl

end LongTails.Proofs.SeparableLogisticShootingStability
