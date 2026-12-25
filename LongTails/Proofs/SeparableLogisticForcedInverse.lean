import LongTails.Proofs.SeparableLogisticDormantCurvature
import LongTails.Proofs.SeparableLogisticLiftedInverse

namespace LongTails.Proofs.SeparableLogisticInverseForcing

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma single (u x z f v : E) {a L q : ℝ} (hx : ‖x‖=1) (ha : 8 ≤ a) (hz : ‖z‖^2 ≤ L)
    (hinner : ⟪u,z⟫ ≤ L) (hq : q=a*⟪u,x⟫) (hv : v+f=u-(q • x+z)) :
    ‖u‖^2+(q^2+‖u-v‖^2)/8 ≤ (‖v‖+‖f‖)^2+3*L+‖f‖^2 := by
  let D := q • x+z
  have sq (u v : E) : ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2,sq_nonneg (‖u‖-‖v‖)]
  have axis : q^2 ≤ 2*‖D‖^2+2*L := by
    have h := sq D (-z)
    rw [show D+ -z=q • x by unfold D; abel,norm_smul,hx,mul_one,Real.norm_eq_abs,sq_abs,norm_neg] at h
    linarith only [h,hz]
  have shift : ‖u-v‖^2 ≤ 2*‖D‖^2+2*‖f‖^2 := by
    rw [show u-v=D+f by unfold D; rw [eq_sub_iff_add_eq] at hv; rw [← hv]; abel]
    exact sq D f
  have cross : 8*q*⟪u,x⟫ ≤ q^2 := by
    rw [hq]
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (by linarith : 0 ≤ a) (sq_nonneg ⟪u,x⟫))]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v f) 2
  rw [hv,norm_sub_sq_real,inner_add_right,real_inner_smul_right] at h
  unfold D at axis shift
  linarith only [axis,shift,cross,h,hinner,hz,sq_nonneg ‖z‖,sq_nonneg ‖f‖]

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
    ‖u‖^2+(q^2+‖u-v‖^2)/8 ≤ (‖v‖+‖f‖)^2+3*C+‖f‖^2 := by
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
open scoped RealInnerProductSpace

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma proj_bound (u v x : E) (hx : ‖x‖=1) : (⟪u,x⟫-⟪v,x⟫)^2 ≤ ‖u-v‖^2 := by
  have h := abs_real_inner_le_norm (u-v) x
  rw [hx,mul_one,inner_sub_left] at h
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

lemma primary (u : ℝ) {a : ℝ} (ha : 8 ≤ a) : u^2 ≤ (a*u)^2 := by
  have hh := mul_le_mul_of_nonneg_right (show 1 ≤ a^2 by nlinarith [sq_nonneg (a-1)]) (sq_nonneg u)
  nlinarith only [hh]

lemma young {p r a b w : ℝ} (hw : 0 < w) (hr : 0 ≤ r)
    (h : (4*w+1)*p ≤ 4*w*r) :
    p*a^2 ≤ r*b^2+4*w*r*(a-b)^2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*w+1)
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg a),
    mul_nonneg hr (sq_nonneg (b-4*w*(a-b)))]

noncomputable def extra (F : Model k) (x : Node F) (row : Site k → E) (u : E) :=
  ∑ i,penalty F x i*⟪u,row i⟫^2

lemma extra_nonneg (F : Model k) (x : Node F) (row : Site k → E) (u : E) :
    0 ≤ extra F x row u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (penalty_pos F x i) (sq_nonneg _)

lemma extra_le (F : Model k) (x : Node F) (row : Site k → E) (hx : ∀ i,‖row i‖=1) (u : E) :
    extra F x row u ≤ ‖u‖^2 := by
  calc
    _ ≤ ∑ i,delta F i*‖u‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      have h : ⟪u,row i⟫^2 ≤ ‖u‖^2 := by simpa using proj_bound u 0 (row i) (hx i)
      exact mul_le_mul (penalty_cap F x i).2 h (sq_nonneg _) ((penalty_pos F x i).trans (penalty_cap F x i).2)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) ((total F).trans (by norm_num))

lemma charge (F : Model k) (x : ℕ → Node F) (t : ℕ) (hm : Move F (x t) (x (t+1)))
    (row : Site k → E) (hx : ∀ i,‖row i‖=1) (u v : E) {a : ℝ} (ha : 8 ≤ a) :
    let q := a*⟪u,row (x (t+1)).p⟫
    let C := ∑ i,envelope F x i (t+1)*⟪u,row i⟫^2
    extra F (x (t+1)) row u+4*C ≤ extra F (x t) row v+(q^2+‖u-v‖^2)/100 := by
  intro q C
  let L := q^2+‖u-v‖^2
  have hL : 0 ≤ L := by unfold L; positivity
  have hd (i : Site k) : 0 ≤ delta F i := div_nonneg (by norm_num) (sq_nonneg _)
  have hi (i : Site k) :
      (penalty F (x (t+1)) i+4*envelope F x i (t+1))*⟪u,row i⟫^2 ≤
        penalty F (x t) i*⟪v,row i⟫^2+delta F i*L := by
    by_cases hj : i = (x (t+1)).p
    · rw [envelope,ite_eq_left (Or.inr hj),mul_zero,add_zero]
      have hs : ⟪u,row i⟫^2 ≤ L := by
        rw [hj]
        exact (primary _ ha).trans (le_add_of_nonneg_right (sq_nonneg _))
      exact (mul_le_mul (penalty_cap F _ _).2 hs (sq_nonneg _) (hd i)).trans
        (le_add_of_nonneg_left (mul_nonneg (penalty_pos F _ _) (sq_nonneg _)))
    · apply (young (F.wp _) (penalty_pos F _ _) (decay F x t hm i hj)).trans
      exact add_le_add le_rfl (mul_le_mul (penalty_cap F _ _).1
        ((proj_bound u v (row i) (hx i)).trans (le_add_of_nonneg_left (sq_nonneg q))) (sq_nonneg _) (hd i))
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at h
  have hs : (∑ i,delta F i)*L ≤ L/100 := by linarith only [mul_le_mul_of_nonneg_right (total F) hL]
  exact h.trans (add_le_add le_rfl hs)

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
open LongTails.Proofs.SeparableLogisticColdEnergy
open scoped RealInnerProductSpace

variable {k : ℕ}

lemma stable (F : Model k) (x : ℕ → Node F) (T : ℕ) (o y z e : ℕ → Space (Site k))
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (ho : ∀ t ≤ T,∀ i,⟪o t,rowVec F i⟫=score F (x t) i)
    (hy : ∀ t ≤ T,‖y t-o t‖ ≤ 1/8) (hz : ∀ t ≤ T,‖z t-o t‖ ≤ 1/8)
    (he : ∀ t < T,y t-z t+e t=forward (rowVec F) F.m (y (t+1))-forward (rowVec F) F.m (z (t+1))) :
    ∀ t ≤ T,‖y t-z t‖ ≤ 4*(‖y 0-z 0‖+∑ t ∈ Finset.range T,‖e t‖) := by
  let u := fun t => y t-z t
  let row := rowVec F
  let S (t : ℕ) := ‖u 0‖+∑ i ∈ Finset.range t,‖e i‖
  let P (t : ℕ) := extra F (x t) row (u t)
  have hS (t : ℕ) : 0 ≤ S t := by unfold S; positivity
  have bound (t : ℕ) (ht : t ≤ T) : ‖u t‖^2+P t ≤ (2*S t)^2 := by
    induction t with
    | zero =>
      simp only [S,P,Finset.range_zero,Finset.sum_empty,add_zero]
      nlinarith only [extra_le F (x 0) row (unit_length F) (u 0),sq_nonneg ‖u 0‖]
    | succ t ih =>
      have prev := ih (Nat.le_of_succ_le ht)
      have hv : ‖u t‖ ≤ 2*S t := (sq_le_sq₀ (norm_nonneg _) (by have := hS t; positivity)).mp
        ((le_add_of_nonneg_right (extra_nonneg F (x t) row (u t))).trans prev)
      let j := (x (t+1)).p
      obtain ⟨a,ha,hf⟩ := coefficients row F.m F.positive (unit_length F) (o (t+1))
        (y (t+1)) (z (t+1)) (hy _ ht) (hz _ ht)
      obtain ⟨hlarge,hcold,hsum,_⟩ := guards F x t (hm t ht) (o (t+1)) (ho _ ht)
      have hpos (i : Site k) : 0 ≤ a i := (show 0 ≤ (7/8)*curvature row F.m (o (t+1)) i by
        exact mul_nonneg (by norm_num) (mul_nonneg (F.positive i).le (SeparableLogisticSecants.positive _).le)).trans (ha i).1
      have hj : 8 ≤ a j := by
        change 16 ≤ curvature row F.m (o (t+1)) j at hlarge
        linarith only [hlarge,(ha j).1]
      have hstep := SeparableLogisticSecantEnergy.single row (unit_length F) a (fun i => envelope F x i (t+1))
        j (u (t+1)) (u t) (e t) hpos hj (fun i => envelope_pos F x i (t+1)) (fun i hi =>
          (ha i).2.trans (hcold i hi)) (hsum.trans (by norm_num)) ((he t ht).trans hf)
      have hcharge := charge F x t (hm t ht) row (unit_length F) (u (t+1)) (u t) hj
      have hc : 0 ≤ ∑ i,envelope F x i (t+1)*⟪u (t+1),row i⟫^2 :=
        Finset.sum_nonneg fun i _ => mul_nonneg (envelope_pos F x i _) (sq_nonneg _)
      rw [show S (t+1)=S t+‖e t‖ by unfold S; rw [Finset.sum_range_succ,add_assoc]]
      dsimp only [P,j] at prev hstep hcharge ⊢
      nlinarith only [prev,hstep,hcharge,hc,sq_nonneg ‖u (t+1)-u t‖,sq_nonneg (a (x (t+1)).p*⟪u (t+1),row (x (t+1)).p⟫),
        mul_le_mul_of_nonneg_right hv (norm_nonneg (e t)),sq_nonneg ‖e t‖,mul_nonneg (hS t) (norm_nonneg (e t))]
  intro t ht
  have h : ‖u t‖ ≤ 2*S t := (sq_le_sq₀ (norm_nonneg _) (by have := hS t; positivity)).mp
    ((le_add_of_nonneg_right (extra_nonneg F (x t) row (u t))).trans (bound t ht))
  have le : S t ≤ S T := add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (fun i _ _ => norm_nonneg _))
  change ‖u t‖ ≤ 4*S T
  linarith only [le,h,hS T]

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
  let c := fun t : Fin (T+1) => o t
  let S := Metric.closedBall c (1/8)
  let extend (u : S) (t : ℕ) := u.val ⟨min t T,by omega⟩
  have near (u : S) (t : ℕ) (ht : t ≤ T) : ‖extend u t-o t‖ ≤ 1/8 := by
    have h := (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/8)).mp
      (Metric.mem_closedBall.mp u.property) ⟨t,Nat.lt_succ_of_le ht⟩
    simpa only [extend,min_eq_left ht,dist_eq_norm,c] using h
  choose y first close step using fun u : S => forced F x T o (g (extend u)) hm ho hbase
    (small _ (near u))
  let f : S → S := fun u => ⟨fun t => y u t,Metric.mem_closedBall.mpr
    ((dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1/8)).mpr fun t => by
      rw [dist_eq_norm]; exact close u t (Nat.le_of_lt_succ t.isLt))⟩
  have contract : ContractingWith (1/2) f := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    have h := lip _ _ (near u) (near v) (dist u v) dist_nonneg fun t _ => by
      rw [← dist_eq_norm]; exact dist_le_pi_dist u.val v.val _
    have b := stable F x T o (y u) (y v) (fun t => g (extend u) t-g (extend v) t)
      hm ho (close u) (close v) (by intro t ht; rw [step u t ht,step v t ht]; abel)
    change dist (f u).val (f v).val ≤ ((1/2:NNReal):ℝ)*dist u v
    norm_num
    apply (dist_pi_le_iff (by positivity)).mpr
    intro t
    have r := b t (Nat.le_of_lt_succ t.isLt)
    rw [first,first,sub_self,norm_zero,zero_add] at r
    change dist (y u t) (y v t) ≤ _
    rw [dist_eq_norm]; linarith only [r,h]
  let _ : Nonempty S := ⟨⟨c,Metric.mem_closedBall_self (by norm_num)⟩⟩
  let u := ContractingWith.fixedPoint f contract
  have fixed : f u = u := contract.fixedPoint_isFixedPt
  have eq (t : ℕ) (ht : t ≤ T) : extend u t = y u t := by
    have h := congrFun (congrArg Subtype.val fixed) (⟨t,Nat.lt_succ_of_le ht⟩ : Fin (T+1))
    simp only [extend,min_eq_left ht]; exact h.symm
  refine ⟨extend u,(eq 0 (Nat.zero_le _)).trans (first u),near u,fun t ht => ?_⟩
  rw [eq (t+1) ht,eq t ht.le,step u t ht]

end LongTails.Proofs.SeparableLogisticShootingStability
