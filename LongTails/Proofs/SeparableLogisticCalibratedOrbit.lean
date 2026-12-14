import LongTails.Proofs.SeparableLogisticAuxiliaryGeometry
import LongTails.Proofs.SeparableLogisticForcedInverse
import LongTails.Proofs.SeparableLogisticGramInverse
import LongTails.Proofs.SeparableLogisticStable
import LongTails.Proofs.SeparableLogisticFiringDistribution

namespace LongTails.Proofs.SeparableLogisticReplayRange

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticAuxStart
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open scoped RealInnerProductSpace

variable {k T : ℕ} {F : Model k}

structure Nominal (B : Batch F) (T : ℕ) where
  x : ℕ → Node F
  o : ℕ → Space (Site k)
  move : ∀ t < T,Move F (x t) (x (t+1))
  score : ∀ t ≤ T,∀ i,⟪o t,rowVec F i⟫=SeparableLogisticActiveLift.score F (x t) i
  target : ∀ i,B.target i=⟪o T,rowVec F i⟫
  step : ∀ t < T,forward (rowVec F) F.m (o (t+1))=o t
  M : ℝ
  mass : (∑ t ∈ Finset.range T,∑ i,mass F (x (t+1)) i) ≤ M
  scale : 8*F.s*M ≤ B.h/256
  initial : 128 ≤ B.h*B.g

noncomputable def replay (B : Batch F) (p : Site k → ℝ) (y : ℕ → Space (Site k)) (T t : ℕ) :=
  first B p+(y t-y T)

lemma nominal_bounds {B : Batch F} (N : Nominal B T) (p : Site k → ℝ) (hp : ∀ i,|p i| ≤ 1/8)
    (t : ℕ) (ht : t ≤ T) : ‖N.o t-N.o T‖ ≤ N.M ∧ -(8*F.s*N.M) ≤ ⟪N.o t-N.o T,helper B p⟫ ∧
      0 ≤ ⟪N.o t-N.o T,anchor B⟫ := by
  let q := fun t => mass F (N.x (t+1))
  let S := fun t => ∑ i,q t i
  let d := fun t => ∑ i,q t i • rowVec F i
  have hq (t : ℕ) (i : Site k) : 0 ≤ q t i := mul_nonneg (F.positive i).le (Real.sigmoid_nonneg _)
  have hs (t : ℕ) : 0 ≤ S t := Finset.sum_nonneg fun i _ => hq t i
  have hd (u : ℕ) (hu : u < T) : N.o u-N.o (u+1)=d u := by
    rw [← N.step u hu]; dsimp only [forward]
    have hh : grad (rowVec F) F.m (N.o (u+1))=q u := by funext i; rw [grad,N.score _ hu i]; rfl
    rw [hh]; dsimp only [d]; abel
  have H : (∑ j ∈ Finset.range (T-t),d (t+j))=N.o t-N.o T := by
    rw [Finset.sum_congr rfl (fun j hj => (hd (t+j) (by have := Finset.mem_range.mp hj; omega)).symm)]
    simp only [Nat.add_assoc,Finset.sum_range_sub',Nat.add_zero,Nat.add_sub_of_le ht]
  have hsum : (∑ j ∈ Finset.range (T-t),S (t+j)) ≤ N.M := by
    have hh := N.mass
    change (∑ j ∈ Finset.range T,S j) ≤ N.M at hh
    have eqr : Finset.range T=Finset.range (t+(T-t)) := congrArg Finset.range (Nat.add_sub_of_le ht).symm
    rw [eqr,Finset.sum_range_add] at hh
    linarith only [hh,Finset.sum_nonneg (s := Finset.range t) (fun j _ => hs j)]
  have hdn (u : ℕ) : ‖d u‖ ≤ S u := by
    apply (norm_sum_le ..).trans; apply Finset.sum_le_sum; intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hq _ _),unit_length,mul_one]
  have hh (u : ℕ) : -(8*F.s)*S u ≤ ⟪d u,helper B p⟫ := by
    dsimp only [d,S]; rw [sum_inner,Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
    rw [real_inner_smul_left,inner_helper,mul_comm (-(8*F.s))]
    exact mul_le_mul_of_nonneg_left (ranges B p hp i).1 (hq u i)
  have ha (u : ℕ) : 0 ≤ ⟪d u,anchor B⟫ := by
    dsimp only [d]; rw [sum_inner]; apply Finset.sum_nonneg; intro i _; rw [real_inner_smul_left,inner_anchor]
    exact mul_nonneg (hq _ _) (sq_nonneg _)
  rw [← H]
  refine ⟨(norm_sum_le ..).trans ((Finset.sum_le_sum fun j _ => hdn (t+j)).trans hsum),?_,?_⟩
  · rw [sum_inner]
    have J := Finset.sum_le_sum (s := Finset.range (T-t)) fun j _ => hh (t+j)
    rw [← Finset.mul_sum] at J
    nlinarith only [J,mul_le_mul_of_nonneg_left hsum F.hs.le]
  · rw [sum_inner]; apply Finset.sum_nonneg; intro j _; exact ha _

lemma lower {B : Batch F} (N : Nominal B T) (p : Site k → ℝ) (hp : ∀ i,|p i| ≤ 1/8)
    (y : ℕ → Space (Site k)) (hy : ∀ t ≤ T,‖y t-N.o t‖ ≤ 1/8) (t : ℕ) (ht : t ≤ T) (j : Bool) :
    B.h*B.g/128 ≤ ⟪replay B p y T t,aux B p j⟫ := by
  have hnom := nominal_bounds N p hp t ht
  have hg := geometry B p hp
  have hin := initial_scores B p hp
  have hn : ‖(y t-y T)-(N.o t-N.o T)‖ ≤ 1/4 := by
    rw [show (y t-y T)-(N.o t-N.o T)=(y t-N.o t)-(y T-N.o T) by abel]
    linarith only [norm_sub_le (y t-N.o t) (y T-N.o T),hy t ht,hy T le_rfl]
  have hh := (abs_le.mp (abs_real_inner_le_norm ((y t-y T)-(N.o t-N.o T)) (aux B p j))).1
  rw [inner_sub_left] at hh
  have hprod := mul_le_mul hn (hg.1 j) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
  rw [replay,inner_add_left]
  cases j
  · change B.h*B.g/128 ≤ ⟪first B p,anchor B⟫+⟪y t-y T,anchor B⟫
    change -(_*_) ≤ ⟪y t-y T,anchor B⟫-⟪N.o t-N.o T,anchor B⟫ at hh
    linarith only [hh,hprod,N.initial,hin.2,hnom.2.2]
  · change B.h*B.g/128 ≤ ⟪first B p,helper B p⟫+⟪y t-y T,helper B p⟫
    change -(_*_) ≤ ⟪y t-y T,helper B p⟫-⟪N.o t-N.o T,helper B p⟫ at hh
    have hsmall := mul_le_mul_of_nonneg_left B.small B.hh.le
    linarith only [hh,hprod,N.initial,hin.1,hnom.2.1,N.scale,hsmall]

end LongTails.Proofs.SeparableLogisticReplayRange

namespace LongTails.Proofs.SeparableLogisticForcingWeights

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticShootingStability
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticAuxStart
open LongTails.Proofs.SeparableLogisticReplayRange
open scoped RealInnerProductSpace

variable {k T : ℕ} {F : Model k} {B : Batch F}

noncomputable def E (B : Batch F) := B.h*Real.exp (-(B.h*B.g/128))
noncomputable def K (T : ℕ) : ℝ := 1024*((T:ℝ)+1)
noncomputable def L (N : Nominal B T) := B.h+N.M+2+2/B.g

def Cube (B : Batch F) (T : ℕ) (p : Site k → ℝ) (e : ℕ → Bool → ℝ) :=
  (∀ i,|p i| ≤ 1/8) ∧ ∀ t < T,∀ j,0 ≤ e t j ∧ e t j ≤ E B

noncomputable def force (B : Batch F) (p : Site k → ℝ) (e : ℕ → Bool → ℝ) (t : ℕ) :=
  -(∑ j : Bool,e t j • aux B p j)

lemma Epos (B : Batch F) : 0 < E B := mul_pos B.hh (Real.exp_pos _)
lemma Kpos (T : ℕ) : 0 < K T := by dsimp only [K]; positivity
lemma Mpos (N : Nominal B T) : 0 ≤ N.M := (Finset.sum_nonneg (fun _t _ => Finset.sum_nonneg
  (fun i _ => mul_nonneg (F.positive i).le (Real.sigmoid_nonneg _)))).trans N.mass

lemma room (N : Nominal B T) (hsmall : E B*K T*L N ≤ 1/2) :
    E B ≤ 1/K T ∧ (2*T)*E B ≤ 1/128 ∧ (T:ℝ)*(4/K T) ≤ 1/32 := by
  have hL : 1 ≤ L N := by dsimp only [L]; linarith [B.hh,Mpos N,div_nonneg (by norm_num : (0:ℝ)≤2) B.hg.le]
  have h := mul_le_mul_of_nonneg_left hL (mul_nonneg (Epos B).le (Kpos T).le)
  have he : E B*K T ≤ 1 := by linarith only [h,hsmall]
  have hK : (256:ℝ)*T ≤ K T := by dsimp only [K]; linarith [Nat.cast_nonneg T (α := ℝ)]
  refine ⟨(le_div_iff₀ (Kpos T)).mpr he,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hK (Epos B).le,he]
  · rw [mul_div_assoc',div_le_iff₀ (Kpos T)]
    linarith only [hK,Nat.cast_nonneg T (α := ℝ)]

lemma force_norm {p : Site k → ℝ} {e : ℕ → Bool → ℝ} (cube : Cube B T p e) (t : ℕ) (ht : t < T) :
    ‖force B p e t‖ ≤ 2*E B := by
  have h (j : Bool) : ‖e t j • aux B p j‖ ≤ E B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cube.2 t ht j).1]
    have hh := mul_le_mul (cube.2 t ht j).2 ((geometry B p cube.1).1 j) (norm_nonneg _) (Epos B).le
    simpa using hh
  rw [force,norm_neg]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : Bool,E B := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp

lemma sum_norm {p : Site k → ℝ} {e : ℕ → Bool → ℝ} (cube : Cube B T p e) :
    (∑ t ∈ Finset.range T,‖force B p e t‖) ≤ (2*T)*E B := by
  have h := Finset.sum_le_sum (s := Finset.range T) (fun t ht => force_norm cube t (Finset.mem_range.mp ht))
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_left_comm (T:ℝ),mul_assoc] using h

end LongTails.Proofs.SeparableLogisticForcingWeights

namespace LongTails.Proofs.SeparableLogisticWeakReply

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticAuxStart
open LongTails.Proofs.SeparableLogisticReplayRange
open LongTails.Proofs.SeparableLogisticForcingWeights
open scoped RealInnerProductSpace

variable {k T : ℕ} {F : Model k} {B : Batch F}

noncomputable def reply (B : Batch F) (p : Site k → ℝ) (y : ℕ → Space (Site k)) (T t : ℕ) (j : Bool) :=
  B.h*fraction B j*Real.sigmoid (-⟪replay B p y T (t+1),aux B p j⟫)

lemma map (N : Nominal B T) (p : Site k → ℝ) (hp : ∀ i,|p i| ≤ 1/8)
    (y : ℕ → Space (Site k)) (hy : ∀ t ≤ T,‖y t-N.o t‖ ≤ 1/8) (t : ℕ) (ht : t < T) (j : Bool) :
    0 ≤ reply B p y T t j ∧ reply B p y T t j ≤ E B := by
  have hs := lower N p hp y hy (t+1) ht j
  let v := ⟪replay B p y T (t+1),aux B p j⟫
  have h := (SeparableLogisticFiring.sigmoid_neg_le_exp v).trans (Real.exp_le_exp.mpr (neg_le_neg hs))
  have hf := mass_bounds B j
  have hh : B.h*fraction B j ≤ B.h := by simpa using mul_le_mul_of_nonneg_left hf.2 B.hh.le
  exact ⟨mul_nonneg (mul_nonneg B.hh.le hf.1) (Real.sigmoid_nonneg _),
    mul_le_mul hh h (Real.sigmoid_nonneg _) B.hh.le⟩

end LongTails.Proofs.SeparableLogisticWeakReply

namespace LongTails.Proofs.SeparableLogisticExactShooting

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticShootingStability
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticAuxStart
open LongTails.Proofs.SeparableLogisticReplayRange
open LongTails.Proofs.SeparableLogisticForcingWeights
open LongTails.Proofs.SeparableLogisticWeakReply
open scoped RealInnerProductSpace

variable {k T : ℕ} {F : Model k} {B : Batch F}

abbrev Key (k T : ℕ) := Site k ⊕ (Fin T × Bool)

structure Path (N : Nominal B T) (p : Site k → ℝ) (e : ℕ → Bool → ℝ) (y : ℕ → Space (Site k)) :
    Prop where
  cube : Cube B T p e
  start : y 0=N.o 0
  near : ∀ t ≤ T,‖y t-N.o t‖ ≤ 1/8
  step : ∀ t < T,forward (rowVec F) F.m (y (t+1))=y t+force B p e t

lemma helper_close (p p' : Site k → ℝ) {A : ℝ} (A0 : 0 ≤ A) (h : ∀ i,|p i-p' i| ≤ A) :
    ‖helper B p-helper B p'‖ ≤ 4*A/(B.h*B.g) := by
  have hn : 0 < B.ν := by linarith [B.hν]
  have hh := B.hh
  have hg := B.hg
  have e : helper B p-helper B p'=
      SeparableLogisticAuxSpace.cal F (fun i => coord B p i-coord B p' i) 0 := by
    ext j
    rcases j with i|j|z <;>
      simp [helper,SeparableLogisticAuxSpace.cal,SeparableLogisticIncidence.calibrator,mul_sub]
  have c (i : Site k) : |coord B p i-coord B p' i| ≤ 8*A/B.h := by
    rw [show coord B p i-coord B p' i=2*(p i-p' i)/B.h/B.ν by unfold coord; ring,abs_div,abs_div,
      abs_mul,abs_of_pos hn,abs_of_pos hh,abs_of_pos (by norm_num : (0:ℝ)<2),
      div_le_iff₀ hn]
    have : 2*|p i-p' i|/B.h ≤ 2*A/B.h := div_le_div_of_nonneg_right (by linarith [h i]) hh.le
    refine this.trans ?_
    rw [show 2*A/B.h=8*A/B.h*(1/4) by ring]
    exact mul_le_mul_of_nonneg_left B.hν (by positivity)
  rw [e]
  refine (SeparableLogisticAuxSpace.diameter F B.norm (by positivity) _ c).trans_eq ?_
  rw [root B]; field_simp; ring

lemma aux_close (p p' : Site k → ℝ) {A : ℝ} (A0 : 0 ≤ A) (h : ∀ i,|p i-p' i| ≤ A) (j : Bool) :
    ‖aux B p j-aux B p' j‖ ≤ 4*A/(B.h*B.g) := by
  cases j
  · change ‖anchor B-anchor B‖ ≤ _
    have := B.hh; have := B.hg
    rw [sub_self,norm_zero]; positivity
  · exact helper_close p p' A0 h

lemma force_close {p p' : Site k → ℝ} {e e' : ℕ → Bool → ℝ} (C : Cube B T p e) (C' : Cube B T p' e')
    {A d : ℝ} (A0 : 0 ≤ A) (h : ∀ i,|p i-p' i| ≤ A) {t : ℕ} (ht : t < T)
    (he : ∀ j,|e t j-e' t j| ≤ d) :
    ‖force B p e t-force B p' e' t‖ ≤ 2*(d+E B*(4*A/(B.h*B.g))) := by
  have one (j : Bool) : ‖e t j • aux B p j-e' t j • aux B p' j‖ ≤ d+E B*(4*A/(B.h*B.g)) := by
    rw [show e t j • aux B p j-e' t j • aux B p' j=
      (e t j-e' t j) • aux B p j+e' t j • (aux B p j-aux B p' j) by rw [sub_smul,smul_sub]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs]
      calc
        _ ≤ d*1 := mul_le_mul (he j) ((geometry B p C.1).1 j) (norm_nonneg _)
          ((abs_nonneg _).trans (he j))
        _ = d := mul_one d
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (C'.2 t ht j).1]
      exact mul_le_mul (C'.2 t ht j).2 (aux_close p p' A0 h j) (norm_nonneg _) (Epos B).le
  rw [force,force,show -(∑ j : Bool,e t j • aux B p j)-(-(∑ j : Bool,e' t j • aux B p' j))=
    -(∑ j : Bool,(e t j • aux B p j-e' t j • aux B p' j)) by rw [Finset.sum_sub_distrib]; abel,norm_neg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => one j).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]

lemma path_close (N : Nominal B T) (hsmall : E B*K T*L N ≤ 1/2) {p p' : Site k → ℝ}
    {e e' : ℕ → Bool → ℝ} {y y' : ℕ → Space (Site k)} (S : Path N p e y) (S' : Path N p' e' y')
    {A : ℝ} (h : ∀ i,|p i-p' i| ≤ A) (A0 : 0 ≤ A) (he : ∀ t < T,∀ j,K T*|e t j-e' t j| ≤ A)
    (t : ℕ) (ht : t ≤ T) : ‖y t-y' t‖ ≤ A/50 := by
  have R := room N hsmall
  have T0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  have f (t : ℕ) (ht : t < T) : ‖force B p e t-force B p' e' t‖ ≤ 2*(A/K T+E B*(A/32)) := by
    refine (force_close S.cube S'.cube A0 h ht (d := A/K T) fun j => ?_).trans ?_
    · rw [le_div_iff₀ (Kpos T)]; linarith [he t ht j]
    · have : 4*A/(B.h*B.g) ≤ A/32 := by
        rw [div_le_div_iff₀ (mul_pos B.hh B.hg) (by norm_num)]
        nlinarith only [mul_le_mul_of_nonneg_left N.initial A0]
      linarith [mul_le_mul_of_nonneg_left this (Epos B).le]
  have s : ‖y t-y' t‖ ≤ 4*(‖y 0-y' 0‖+
      ∑ t ∈ Finset.range T,‖force B p e t-force B p' e' t‖) :=
    LongTails.Proofs.SeparableLogisticShootingStability.stable F N.x T N.o y y'
    (fun t => force B p e t-force B p' e' t) N.move N.score S.near S'.near
    (fun t ht => by rw [S.step t ht,S'.step t ht]; abel) t ht
  have sum := Finset.sum_le_sum fun t ht => f t (Finset.mem_range.mp ht)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
  rw [S.start,S'.start,sub_self,norm_zero,zero_add] at s
  have b := mul_le_mul_of_nonneg_left R.2.1 A0
  have c : (T:ℝ)/K T ≤ 1/1024 := by
    rw [div_le_iff₀ (Kpos T)]; dsimp only [K]; linarith
  have c' := mul_le_mul_of_nonneg_left c A0
  have a : (T:ℝ)*(2*(A/K T+E B*(A/32)))=2*(A*((T:ℝ)/K T))+A*((2*T)*E B)/32 := by ring
  linarith

lemma first_norm (p : Site k → ℝ) (hp : ∀ i,|p i| ≤ 1/8) : ‖first B p‖ ≤ B.h := by
  have g := (geometry B p hp).1
  have b := bounds B
  have hm : ‖SeparableLogisticAuxSpace.mean F‖ ≤ 1 := by
    nlinarith [(SeparableLogisticAuxSpace.geom F B.norm).1,b.2.2.2.2,
      norm_nonneg (SeparableLogisticAuxSpace.mean F)]
  have one {a : ℝ} (a0 : 0 ≤ a) {v : Space (Site k)} (hv : ‖v‖ ≤ 1) : ‖a • v‖ ≤ a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg a0]; exact mul_le_of_le_one_right a0 hv
  rw [first,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [B.hh])]
  have s : ‖B.μ • SeparableLogisticAuxSpace.mean F+B.ν • helper B p+B.α • anchor B‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have x : ‖B.ν • helper B p‖ ≤ B.ν := one b.2.2.2.1 (g true)
    have y : ‖B.α • anchor B‖ ≤ B.α := one B.hα (g false)
    linarith [one B.hμ hm,B.sum]
  nlinarith [B.hh]

lemma replay_close (N : Nominal B T) {p p' : Site k → ℝ} {y y' : ℕ → Space (Site k)} {A : ℝ}
    (hp : ∀ i,|p' i| ≤ 1/8) (near : ∀ t ≤ T,‖y' t-N.o t‖ ≤ 1/8) (A0 : 0 ≤ A)
    (h : ∀ i,|p i-p' i| ≤ A) (hy : ∀ t ≤ T,‖y t-y' t‖ ≤ A/50) (t : ℕ) (ht : t ≤ T) :
    ‖replay B p y T t-replay B p' y' T t‖ ≤ A*(2/B.g)+A/25 ∧
      ‖replay B p' y' T t‖ ≤ B.h+N.M+1 := by
  have hh := B.hh
  have hg := B.hg
  constructor
  · have e : replay B p y T t-replay B p' y' T t=(B.h/2*B.ν) • (helper B p-helper B p')+
        ((y t-y' t)-(y T-y' T)) := by
      unfold replay first; simp only [smul_add,smul_sub,mul_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by nlinarith [(bounds B).2.2.2.1])]
      calc
        _ ≤ (B.h/2*1)*(4*A/(B.h*B.g)) := mul_le_mul
          (mul_le_mul_of_nonneg_left (bounds B).2.1 (by linarith)) (helper_close p p' A0 h)
          (norm_nonneg _) (by linarith)
        _ = _ := by field_simp; ring
    · linarith [norm_sub_le (y t-y' t) (y T-y' T),hy t ht,hy T le_rfl]
  · have nom := (nominal_bounds N p' hp t ht).1
    have e : replay B p' y' T t=first B p'+(N.o t-N.o T)+((y' t-N.o t)-(y' T-N.o T)) := by
      unfold replay; abel
    rw [e]
    have a := norm_add_le (first B p'+(N.o t-N.o T)) ((y' t-N.o t)-(y' T-N.o T))
    have b := norm_add_le (first B p') (N.o t-N.o T)
    have c := norm_sub_le (y' t-N.o t) (y' T-N.o T)
    linarith [first_norm (B := B) p' hp,near t ht,near T le_rfl]

lemma reply_close (N : Nominal B T) (hsmall : E B*K T*L N ≤ 1/2) {p p' : Site k → ℝ}
    {e e' : ℕ → Bool → ℝ} {y y' : ℕ → Space (Site k)} (S : Path N p e y) (S' : Path N p' e' y')
    {A : ℝ} (h : ∀ i,|p i-p' i| ≤ A) (A0 : 0 ≤ A) (he : ∀ t < T,∀ j,K T*|e t j-e' t j| ≤ A)
    (t : ℕ) (ht : t < T) (j : Bool) :
    K T*|reply B p y T t j-reply B p' y' T t j| ≤ A/2 := by
  have hh := B.hh
  have hg := B.hg
  obtain ⟨r,r'⟩ := replay_close N S'.cube.1 S'.near A0 h
    (path_close N hsmall S S' h A0 he) (t+1) ht
  have a := aux_close (B := B) p p' A0 h j
  have a1 := (geometry B p S.cube.1).1 j
  have small : 4*A/(B.h*B.g) ≤ A/32 := by
    rw [div_le_div_iff₀ (mul_pos hh hg) (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left N.initial A0]
  have M0 := Mpos N
  have diff : |⟪replay B p y T (t+1),aux B p j⟫-⟪replay B p' y' T (t+1),aux B p' j⟫| ≤ A*L N := by
    rw [show ⟪replay B p y T (t+1),aux B p j⟫-⟪replay B p' y' T (t+1),aux B p' j⟫=
      ⟪replay B p y T (t+1)-replay B p' y' T (t+1),aux B p j⟫+
        ⟪replay B p' y' T (t+1),aux B p j-aux B p' j⟫ by rw [inner_sub_left,inner_sub_right]; ring]
    have u := (abs_real_inner_le_norm (replay B p y T (t+1)-replay B p' y' T (t+1)) (aux B p j)).trans
      (mul_le_mul r a1 (norm_nonneg _) ((norm_nonneg _).trans r))
    have v := (abs_real_inner_le_norm (replay B p' y' T (t+1)) (aux B p j-aux B p' j)).trans
      (mul_le_mul r' (a.trans small) (norm_nonneg _) ((norm_nonneg _).trans r'))
    have w := mul_nonneg A0 (show 0 ≤ B.h+N.M by linarith)
    refine (abs_add_le _ _).trans ?_
    dsimp only [L]
    linarith
  have c := SeparableLogisticGramInverse.sigmoid_close (lower N p S.cube.1 y S.near (t+1) ht j)
    (lower N p' S'.cube.1 y' S'.near (t+1) ht j)
  have f := mass_bounds B j
  have hf : B.h*fraction B j ≤ B.h := by simpa using mul_le_mul_of_nonneg_left f.2 hh.le
  have hf0 : 0 ≤ B.h*fraction B j := mul_nonneg hh.le f.1
  unfold reply
  rw [← mul_sub,abs_mul,abs_of_nonneg hf0]
  calc
    _ ≤ K T*(B.h*(Real.exp (-(B.h*B.g/128))*(A*L N))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul hf (c.trans ?_) (abs_nonneg _) hh.le) (Kpos T).le
      exact mul_le_mul_of_nonneg_left diff (Real.exp_pos _).le
    _ = E B*K T*L N*A := by unfold E; ring
    _ ≤ 1/2*A := mul_le_mul_of_nonneg_right hsmall A0
    _ = _ := by ring

lemma solve (N : Nominal B T) (hsmall : E B*K T*L N ≤ 1/2) :
    ∃ (p : Site k → ℝ) (e : ℕ → Bool → ℝ) (y : ℕ → Space (Site k)),Cube B T p e ∧
      y 0=N.o 0 ∧ (∀ t ≤ T,‖y t-N.o t‖ ≤ 1/8) ∧
      (∀ t < T,forward (rowVec F) F.m (y (t+1))=y t+force B p e t) ∧
      (∀ i,p i=⟪y T-N.o T,rowVec F i⟫) ∧ ∀ t < T,∀ j,e t j=reply B p y T t j := by
  classical
  let lo : Key k T → ℝ := Sum.elim (fun _ => -(1/8)) (fun _ => 0)
  let hi : Key k T → ℝ := Sum.elim (fun _ => 1/8) (fun _ => E B)
  let S := Set.Icc lo hi
  let P (u : S) (i : Site k) := u.val (.inl i)
  let Q (u : S) (t : ℕ) (j : Bool) := if ht : t < T then u.val (.inr (⟨t,ht⟩,j)) else 0
  have hc (u : S) : Cube B T (P u) (Q u) := by
    refine ⟨fun i => abs_le.mpr ⟨u.property.1 (.inl i),u.property.2 (.inl i)⟩,?_⟩
    intro t ht j; dsimp only [Q]; rw [dite_eq_left ht]
    exact ⟨u.property.1 (.inr (⟨t,ht⟩,j)),u.property.2 (.inr (⟨t,ht⟩,j))⟩
  let g (u : S) := force B (P u) (Q u)
  have small_total := (room N hsmall).2.1
  have admissible (u : S) := forced F N.x T N.o (g u) N.move N.score N.step
    ((sum_norm (hc u)).trans small_total)
  choose y yzero yclose ystep using admissible
  have helpers : Continuous (fun u : S => helper B (P u)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi; intro j
    rcases j with i|j
    · change Continuous (fun u : S => Real.sqrt (F.π i.1/F.s)*coord B (P u) i)
      have pc : Continuous (fun u : S => P u i) := (continuous_apply (Sum.inl i : Key k T)).comp continuous_subtype_val
      dsimp only [coord]; fun_prop
    · rcases j with j|z <;> exact continuous_const
  have ac (j : Bool) : Continuous (fun u : S => aux B (P u) j) := by
    cases j
    · exact continuous_const
    · exact helpers
  have gc (t : ℕ) (ht : t < T) : Continuous (fun u : S => g u t) := by
    apply Continuous.neg
    apply continuous_finsetSum; intro j _
    have qt : Continuous (fun u : S => Q u t j) := by
      simp only [Q,dite_eq_left ht]
      exact (continuous_apply (Sum.inr ((⟨t,ht⟩ : Fin T),j) : Key k T)).comp continuous_subtype_val
    exact qt.smul (ac j)
  have yc (t : ℕ) (ht : t ≤ T) : Continuous (fun u : S => y u t) := by
    rw [continuous_iff_continuousAt]; intro u
    rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
    let bound (v : S) := 4*∑ j ∈ Finset.range T,‖g v j-g u j‖
    have cont : Continuous bound := continuous_const.mul (continuous_finsetSum _ fun j hj =>
      ((gc j (Finset.mem_range.mp hj)).sub continuous_const).norm)
    apply squeeze_zero (fun _ => norm_nonneg _) _ (show Filter.Tendsto bound (nhds u) (nhds 0) by
      simpa only [bound,sub_self,norm_zero,Finset.sum_const_zero,mul_zero] using cont.tendsto u)
    intro v
    have h := stable F N.x T N.o (y v) (y u) (fun j => g v j-g u j) N.move N.score (yclose v) (yclose u) (by
      intro j hj; rw [ystep v j hj,ystep u j hj]; abel)
    simpa only [yzero,sub_self,norm_zero,zero_add,bound] using h t ht
  have rc (t : ℕ) (ht : t ≤ T) : Continuous (fun u : S => replay B (P u) (y u) T t) := by
    have first_c : Continuous (fun u : S => first B (P u)) := by
      have mass : Continuous (fun _u : S => B.ν) := continuous_const
      have step : Continuous (fun _u : S => B.h/2) := continuous_const
      have active : Continuous (fun _u : S => B.μ • SeparableLogisticAuxSpace.mean F) := continuous_const
      have anchor_c : Continuous (fun _u : S => B.α • anchor B) := continuous_const
      exact step.smul ((active.add (mass.smul helpers)).add anchor_c)
    exact first_c.add ((yc t ht).sub (yc T le_rfl))
  let f (u : S) : Key k T → ℝ := Sum.elim (fun i => ⟪y u T-N.o T,rowVec F i⟫)
    (fun tj => reply B (P u) (y u) T tj.1.val tj.2)
  have fc : Continuous f := by
    apply continuous_pi
    rintro (i|⟨t,j⟩)
    · exact ((yc T le_rfl).sub continuous_const).inner continuous_const
    · exact continuous_const.mul (continuous_sigmoid.comp
        (((rc (t.val+1) t.isLt).inner (ac j)).neg))
  have keeps (u : S) : f u ∈ S := by
    have hh (i : Site k) : |⟪y u T-N.o T,rowVec F i⟫| ≤ 1/8 := by
      apply (abs_real_inner_le_norm ..).trans; rw [unit_length,mul_one]; exact yclose u T le_rfl
    have he (tj : Fin T × Bool) := map N (P u) (hc u).1 (y u) (yclose u) tj.1.val tj.1.isLt tj.2
    exact ⟨fun z => match z with | .inl i => (abs_le.mp (hh i)).1 | .inr tj => (he tj).1,
      fun z => match z with | .inl i => (abs_le.mp (hh i)).2 | .inr tj => (he tj).2⟩
  have hbox : lo ≤ hi := fun z => match z with
    | .inl _ => by change -(1/8:ℝ) ≤ 1/8; norm_num
    | .inr _ => (Epos B).le
  let reply_map : C(S,S) := ⟨fun u => ⟨f u,keeps u⟩,fc.subtype_mk _⟩
  let c : Key k T → ℝ := Sum.elim (fun _ => 1) (fun _ => K T)
  have path (u : S) : Path N (P u) (Q u) (y u) := ⟨hc u,yzero u,yclose u,ystep u⟩
  have contract (u v : S) (A : ℝ) (h : ∀ z,c z*|u.val z-v.val z| ≤ A) (z : Key k T) :
      c z*|f u z-f v z| ≤ 3/4*A := by
    have hp (i : Site k) : |P u i-P v i| ≤ A := by have := h (.inl i); rwa [show c (.inl i)=1 from rfl,one_mul] at this
    have A0 : 0 ≤ A := (mul_nonneg (by rcases z with i|z; exacts [zero_le_one,(Kpos T).le]) (abs_nonneg _)).trans (h z)
    have he (t : ℕ) (ht : t < T) (j : Bool) : K T*|Q u t j-Q v t j| ≤ A := by
      dsimp only [Q]; rw [dite_eq_left ht,dite_eq_left ht]; exact h (.inr (⟨t,ht⟩,j))
    rcases z with i|⟨t,j⟩
    · change 1*|⟪y u T-N.o T,rowVec F i⟫-⟪y v T-N.o T,rowVec F i⟫| ≤ _
      rw [one_mul,← inner_sub_left,show y u T-N.o T-(y v T-N.o T)=y u T-y v T by abel]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [unit_length,mul_one]
      linarith [path_close N hsmall (path u) (path v) hp A0 he T le_rfl]
    · exact (reply_close N hsmall (path u) (path v) hp A0 he t.val t.isLt j).trans (by linarith)
  obtain ⟨u,hfix⟩ := SeparableLogisticGramInverse.contraction_fixed (S := S) isCompact_Icc
    (Set.nonempty_Icc.mpr hbox) reply_map reply_map.continuous c
    (fun z => by rcases z with i|z; exacts [zero_lt_one,Kpos T]) contract
  have fixed : f u=u.val := congrArg Subtype.val hfix
  refine ⟨P u,Q u,y u,hc u,yzero u,yclose u,ystep u,fun i => (congrFun fixed (.inl i)).symm,?_⟩
  intro t ht j; dsimp only [Q]; rw [dite_eq_left ht]; exact (congrFun fixed (.inr (⟨t,ht⟩,j))).symm

end LongTails.Proofs.SeparableLogisticExactShooting

namespace LongTails.Proofs.SeparableLogisticFullOrbit

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticAuxSpace
open LongTails.Proofs.SeparableLogisticReplayRange
open LongTails.Proofs.SeparableLogisticForcingWeights
open LongTails.Proofs.SeparableLogisticWeakReply
open LongTails.Proofs.SeparableLogisticStable
open scoped RealInnerProductSpace

variable {k T : ℕ} {F : Model k} {B : Batch F}

abbrev Group (k : ℕ) := Site k ⊕ Bool

noncomputable def rows (B : Batch F) (p : Site k → ℝ) : Group k → Space (Site k) := Sum.elim (rowVec F) (aux B p)
noncomputable def weight (B : Batch F) : Group k → ℝ := Sum.elim (fun i => B.μ*F.π i.1) (fraction B)

noncomputable def gdStep (B : Batch F) (p : Site k → ℝ) (w : Space (Site k)) :=
  w+∑ i : Group k,(B.h*weight B i*Real.sigmoid (-⟪w,rows B p i⟫)) • rows B p i

noncomputable def empirical (B : Batch F) (p : Site k → ℝ) (w : Space (Site k)) :=
  ∑ i : Group k,weight B i*term ⟪w,rows B p i⟫

lemma nonneg (B : Batch F) (i : Group k) : 0 ≤ weight B i := by
  cases i with
  | inl i => exact mul_nonneg B.hμ (F.hp _).le
  | inr j => exact (SeparableLogisticAuxStart.mass_bounds B j).1

lemma zero (B : Batch F) (p : Site k → ℝ) : gdStep B p 0=first B p ∧ empirical B p 0=Real.log 2 := by
  constructor
  · rw [gdStep,zero_add,Fintype.sum_sum_type,Fintype.sum_bool,first,smul_add,smul_add,mean,Finset.smul_sum,Finset.smul_sum]
    simp only [inner_zero_left,neg_zero,Real.sigmoid_zero,rows,weight,Sum.elim_inl,Sum.elim_inr,aux,fraction,ite_true,ite_false,
      Bool.false_eq_true,smul_smul]
    have hh : (∑ i : Site k,(B.h*(B.μ*F.π i.1)*2⁻¹) • rowVec F i)=
        ∑ i : Site k,(B.h/2*(B.μ*F.π i.1)) • rowVec F i := by
      apply Finset.sum_congr rfl; intro i _; congr 1; ring
    rw [hh]; module
  · rw [empirical,Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [term,inner_zero_left,neg_zero,Real.exp_zero,weight,Sum.elim_inl,Sum.elim_inr,
      fraction,ite_true,ite_false,Bool.false_eq_true,← Finset.sum_mul,← Finset.mul_sum,B.norm,mul_one]
    norm_num; nlinarith only [congrArg (fun a : ℝ => a*Real.log 2) B.sum]

lemma replay_active (N : Nominal B T) (p : Site k → ℝ) (y : ℕ → Space (Site k))
    (hcal : ∀ i,p i=⟪y T-N.o T,rowVec F i⟫) (hp : ∀ i,|p i| ≤ 1/8) (t : ℕ) (i : Site k) :
    ⟪replay B p y T t,rowVec F i⟫=⟪y t,rowVec F i⟫ := by
  rw [replay,inner_add_left,inner_sub_left,(geometry B p hp).2.2.2,N.target,hcal,inner_sub_left]; ring

lemma update (N : Nominal B T) (p : Site k → ℝ) (e : ℕ → Bool → ℝ) (y : ℕ → Space (Site k))
    (hp : ∀ i,|p i| ≤ 1/8) (hcal : ∀ i,p i=⟪y T-N.o T,rowVec F i⟫)
    (hforce : ∀ t < T,forward (rowVec F) F.m (y (t+1))=y t+force B p e t)
    (he : ∀ t < T,∀ j,e t j=reply B p y T t j) (t : ℕ) (ht : t < T) :
    gdStep B p (replay B p y T (t+1))=replay B p y T t := by
  rw [gdStep,Fintype.sum_sum_type]
  simp only [rows,weight,Sum.elim_inl,Sum.elim_inr]
  have hh (i : Site k) : B.h*(B.μ*F.π i.1)*Real.sigmoid (-⟪replay B p y T (t+1),rowVec F i⟫)=
      grad (rowVec F) F.m (y (t+1)) i := by rw [replay_active N p y hcal hp,grad,B.mass]; ring
  simp_rw [hh]
  have hr (j : Bool) : B.h*fraction B j*Real.sigmoid (-⟪replay B p y T (t+1),aux B p j⟫)=e t j := (he t ht j).symm
  simp_rw [hr]
  have hf := hforce t ht
  dsimp only [forward,force] at hf
  dsimp only [replay]
  abel_nf at hf ⊢
  linear_combination (norm := abel_nf) hf

lemma at_time {p : Site k → ℝ} {y : ℕ → Space (Site k)}
    (hstep : ∀ t < T,gdStep B p (replay B p y T (t+1))=replay B p y T t) (j : ℕ) (hj : j ≤ T) :
    (gdStep B p)^[j+1] 0=replay B p y T (T-j) := by
  induction j with
  | zero => simpa [replay] using (zero B p).1
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega),show T-j=T-(j+1)+1 by omega,hstep _ (by omega)]

lemma loss_lower (N : Nominal B T) (p : Site k → ℝ) (y : ℕ → Space (Site k)) (hp : ∀ i,|p i| ≤ 1/8)
    (hy : ∀ t ≤ T,‖y t-N.o t‖ ≤ 1/8) (hcal : ∀ i,p i=⟪y T-N.o T,rowVec F i⟫)
    (t : ℕ) (ht : t < T) : F.b*F.M/(16*B.h) ≤ empirical B p (replay B p y T (t+1)) := by
  let i := (N.x (t+1)).p
  let w := replay B p y T (t+1)
  let v := -⟪w,rowVec F i⟫
  let v₀ := -⟪N.o (t+1),rowVec F i⟫
  have hz : |v-v₀| ≤ 1/8 := by
    dsimp only [v,v₀,w]; rw [replay_active N p y hcal hp,neg_sub_neg,abs_sub_comm,← inner_sub_left]
    exact (abs_real_inner_le_norm ..).trans (by rw [unit_length,mul_one]; exact hy _ ht)
  have hratio := (SeparableLogisticSecants.relative (Real.sigmoid_pos v) (Real.sigmoid_pos v₀)
    ((SeparableLogisticSecants.log_change v v₀).2.trans hz)).1
  have hm : F.m i*Real.sigmoid v₀=mass F (N.x (t+1)) i := by dsimp only [v₀]; rw [N.score _ ht i]; rfl
  have hlow := SeparableLogisticLevelOccupancy.raw_pos F N.x t (N.move t ht)
  change F.b*F.w i.1/8 ≤ mass F (N.x (t+1)) i at hlow
  have hM : F.M ≤ F.w i.1 := F.env.base _
  have hsig : F.b*F.M/16 ≤ F.m i*Real.sigmoid v := by
    have h := (mul_le_mul_of_nonneg_right (show 1/2 ≤ Real.exp (-(1/8:ℝ)) by linarith [Real.add_one_le_exp (-(1/8:ℝ))])
      (Real.sigmoid_nonneg v₀)).trans hratio
    nlinarith only [hlow,hm,mul_le_mul_of_nonneg_left h (F.positive i).le,mul_le_mul_of_nonneg_left hM F.hb.le]
  have hrow := Finset.single_le_sum (s := Finset.univ) (f := fun j : Group k => weight B j*term ⟪w,rows B p j⟫)
    (fun j _ => mul_nonneg (nonneg B j) (term_pos _).le) (Finset.mem_univ (.inl i))
  have hscore := mul_le_mul_of_nonneg_left (weight_le_term ⟪w,rowVec F i⟫) (nonneg B (.inl i))
  change B.μ*F.π i.1*Real.sigmoid v ≤ _ at hscore
  have hg := hscore.trans hrow
  change _ ≤ empirical B p w at hg
  rw [div_le_iff₀ (by linarith [B.hh] : 0 < 16*B.h)]
  rw [B.mass] at hsig
  nlinarith only [hsig,mul_le_mul_of_nonneg_left hg B.hh.le]

end LongTails.Proofs.SeparableLogisticFullOrbit
