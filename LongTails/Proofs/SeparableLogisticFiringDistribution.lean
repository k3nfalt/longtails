import LongTails.Proofs.SeparableLogisticRelayGeometry
import LongTails.Proofs.SeparableLogisticChainDistribution
import Mathlib.Algebra.Order.Chebyshev

namespace LongTails.Proofs.SeparableLogisticNormalizedCharge

def group (L : ℕ → ℕ) (T j : ℕ) := (Finset.range T).filter (fun t => L t=j)

lemma sum_group (L : ℕ → ℕ) (T i : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ t ∈ Finset.range T,if L t < i then f (L t) t else 0)=
      ∑ j ∈ Finset.range i,∑ t ∈ group L T j,f j t := by
  simp only [group,Finset.sum_filter]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
  simp [Finset.mem_range]

lemma charge {b r : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hr : 1/2 ≤ r) :
    (96+96*b*(1+r))^2 ≤ 192^2*(4*r+2*b^2*r^2) := by
  have hh : 96+96*b*(1+r) ≤ 192*(1+b*r) := by nlinarith only [hb',mul_nonneg hb.le (by linarith : 0 ≤ r)]
  have hp : 0 ≤ 96+96*b*(1+r) := by positivity [hb,hr]
  have h := pow_le_pow_left₀ hp hh 2
  nlinarith only [h,sq_nonneg (1-b*r),hr]

lemma aggregate (L : ℕ → ℕ) (r : ℕ → ℝ) (root : ℕ → Prop) [DecidablePred root] (T i : ℕ)
    (b A : ℝ) (hb : 0 < b) (hb' : b ≤ 1) (hr : ∀ t,0 ≤ r t)
    (hroot : ∀ t < T,root t → 1/2 ≤ r t) :
    (∑ t ∈ Finset.range T,if root t ∧ L t < i then ((96+96*b*(1+r t))*A^(i-L t))^2 else 0) ≤
      ∑ j ∈ Finset.range i,192^2*(A^2)^(i-j)*
        (4*(∑ t ∈ group L T j,r t)+2*b^2*∑ t ∈ group L T j,(r t)^2) := by
  let f (j t : ℕ) := 192^2*(A^2)^(i-j)*(4*r t+2*b^2*(r t)^2)
  have h (t : ℕ) (ht : t ∈ Finset.range T) : (if root t ∧ L t < i then ((96+96*b*(1+r t))*A^(i-L t))^2 else 0) ≤
      if L t < i then f (L t) t else 0 := by
    by_cases hlt : L t < i
    · rw [ite_eq_left hlt]; by_cases hrt : root t
      · rw [ite_eq_left ⟨hrt,hlt⟩,mul_pow,pow_right_comm]
        have hh := mul_le_mul_of_nonneg_right (charge hb hb' (hroot t (Finset.mem_range.mp ht) hrt))
          (pow_nonneg (sq_nonneg A) (i-L t))
        dsimp only [f]; linarith only [hh]
      · rw [ite_eq_right (by simp [hrt])]; dsimp only [f]; positivity [hr t]
    · simp [hlt]
  apply (Finset.sum_le_sum h).trans_eq
  rw [sum_group]; apply Finset.sum_congr rfl; intro j _
  dsimp only [f]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]

lemma normalize_moment (E U : ℕ → ℝ) (b A D q v : ℝ) (N : ℕ) (hb : 0 < b) (hE : ∀ j,0 ≤ E j)
    (hU : ∀ i ≤ N,1 ≤ U i) (hA : A^2 ≤ D) (scaled : D*(1/8)=q)
    (hq : 1/8 ≤ q) (hv : 0 ≤ v)
    (hr : ∀ j i,j < i → i ≤ N → U j ≤ U i*(2*((i-j:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i-j)))
    (hcost : ∀ i,0 < i → i ≤ N →
      b/512*(E i*U i) ≤ 96^2+∑ j ∈ Finset.range i,
        192^2*(A^2)^(i-j)*(16*U j+2*v*(E j*U j))) :
    ∀ t,t < N → E (t+1) ≤ (2^31/b)*∑ j ∈ Finset.range (t+1),
        (((j+1:ℕ):ℝ)+1)^2*q^(j+1)*(1+v*E (t-j)) := by
  have hD : 0 ≤ D := (sq_nonneg _).trans hA
  have hq₀ : 0 ≤ q := le_trans (by norm_num : (0:ℝ) ≤ 1/8) hq
  intro t ht
  let i := t+1
  let W (j : ℕ) := (((i-j:ℕ):ℝ)+1)^2*q^(i-j)*(1+v*E j)
  have hle (j : ℕ) (hj : j ∈ Finset.range i) :
      192^2*(A^2)^(i-j)*(16*U j+2*v*(E j*U j)) ≤ (2^21*U i)*W j := by
    let d := i-j
    have h₁ : (A^2)^d ≤ D^d := pow_le_pow_left₀ (sq_nonneg _) hA d
    have h₂ := hr j i (Finset.mem_range.mp hj) ht
    have heq : D^d*(1/8:ℝ)^d=q^d := by rw [← mul_pow, scaled]
    have hj' : 0 ≤ U j := by linarith [hU j (by dsimp only [i] at hj; simp only [Finset.mem_range] at hj; omega)]
    have hm := mul_le_mul h₁ h₂ hj' (by positivity)
    have h₃ : 0 ≤ v*E j := mul_nonneg (hv) (hE j)
    have hx : (A^2)^d*U j ≤ (U i*2*(((d:ℝ)+1)^2))*q^d := by
      rw [← heq]; dsimp only [d] at *; nlinarith only [hm]
    have hpos : 0 ≤ (A^2)^d*U j := mul_nonneg (pow_nonneg (sq_nonneg _) _) hj'
    dsimp only [W]; change 192^2*(A^2)^d*_ ≤ 2^21*U i*((((d:ℝ)+1)^2*q^d)*(1+v*E j))
    nlinarith only [hx,mul_le_mul_of_nonneg_right hx h₃,hpos,mul_nonneg hpos h₃]
  have hs := Finset.sum_le_sum hle
  rw [← Finset.mul_sum] at hs
  have hw (j : ℕ) : 0 ≤ W j := by dsimp only [W]; positivity [hE j,hv]
  have hone : 1/2 ≤ ∑ j ∈ Finset.range i,W j := by
    have hm := Finset.single_le_sum (s := Finset.range i) (fun j _ => hw j)
      (Finset.mem_range.mpr (show t < i from Nat.lt_succ_self _))
    have h : i-t=1 := by dsimp only [i]; omega
    have hh : 1/2 ≤ W t := by dsimp only [W]; rw [h]; norm_num; nlinarith only [hq,mul_nonneg hq₀ (mul_nonneg hv (hE t))]
    exact hh.trans hm
  have hcost' := hcost i (Nat.zero_lt_succ _) ht
  have hui := hU i ht
  have hx : b/512*E i ≤ 2^22*∑ j ∈ Finset.range i,W j := by
    apply le_of_mul_le_mul_right (a := U i) _ (by linarith)
    have hcombine := hcost'.trans (add_le_add (le_refl (96^2:ℝ)) hs)
    linarith only [hcombine,mul_le_mul hui hone (by norm_num) (by linarith only [hui])]
  have heq : (∑ j ∈ Finset.range i,W j)=∑ j ∈ Finset.range (t+1),
      (((j+1:ℕ):ℝ)+1)^2*q^(j+1)*(1+v*E (t-j)) := by
    rw [← Finset.sum_range_reflect W i]; apply Finset.sum_congr rfl
    intro j hj; dsimp only [W,i] at *; simp only [Finset.mem_range] at hj
    rw [show t+1-1-j=t-j by omega,show t+1-(t-j)=j+1 by omega]
  rw [← heq,div_mul_eq_mul_div,le_div_iff₀ hb]; linarith only [hx]

lemma normalize (E U : ℕ → ℝ) (b A : ℝ) (N : ℕ) (hb : 0 < b) (hE : ∀ j,0 ≤ E j)
    (hU : ∀ i ≤ N,1 ≤ U i) (hA : A^2 ≤ 2)
    (hr : ∀ j i,j < i → i ≤ N → U j ≤ U i*(2*((i-j:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i-j)))
    (hcost : ∀ i,0 < i → i ≤ N →
      b/512*(E i*U i) ≤ 96^2+∑ j ∈ Finset.range i,
        192^2*(A^2)^(i-j)*(16*U j+2*b^2*(E j*U j))) :
    ∀ t,t < N → E (t+1) ≤ (2^31/b)*∑ j ∈ Finset.range (t+1),
        (((j+1:ℕ):ℝ)+1)^2*(1/4:ℝ)^(j+1)*(1+b^2*E (t-j)) := by
  exact normalize_moment E U b A 2 (1/4) (b^2) N hb hE hU hA
    (by norm_num) (by norm_num) (sq_nonneg b) hr hcost

end LongTails.Proofs.SeparableLogisticNormalizedCharge

namespace LongTails.Proofs.SeparableLogisticLevelOccupancy

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticTraceMoments
open LongTails.Proofs.SeparableLogisticChainMass

variable {k : ℕ}

def hits {F : Model k} (x : ℕ → Node F) (T : ℕ) (j : Fin (k+1)) :=
  SeparableLogisticNormalizedCharge.group (fun t => (active x t).1.val) T j.val

lemma raw_pos (F : Model k) (x : ℕ → Node F) (t : ℕ) (hm : Move F (x t) (x (t+1))) :
    F.b*F.w (active x t).1/8 ≤ mass F (x (t+1)) (active x t) := by
  have h : F.b*F.w (active x t).1/4 ≤ (x t).Y (active x t) := amplitude F.env (x t).state hm.chosen
  linarith only [h,hm.lower]

lemma root_load (F : Model k) (x : ℕ → Node F) (t : ℕ) (hm : Move F (x t) (x (t+1)))
    (hr : root F x t) : 1/2 ≤ load F x t := by
  have h : F.w (active x t).1 ≤ (x t).Y (active x t) := hr.1
  rw [load,le_div_iff₀ (F.wp _)]
  linarith only [h,hm.lower]

lemma active_load (F : Model k) (x : ℕ → Node F) (T : ℕ) (j : Fin (k+1)) :
    (∑ t ∈ hits x T j,load F x t) ≤ (total F x T (j,true)+total F x T (j,false))/F.w j := by
  let q := fun t => mass F (x (t+1))
  have h (t : ℕ) (ht : t ∈ hits x T j) : load F x t ≤ (q t (j,true)+q t (j,false))/F.w j := by
    have hd : (active x t).1=j := Fin.ext (Finset.mem_filter.mp ht).2
    have hpos (z : Bool) := (mass_pos F (x (t+1)) (j,z)).le
    rw [load,hd,div_le_div_iff_of_pos_right (F.wp j)]
    rcases hA : active x t with ⟨l,z⟩
    have he : l=j := by simpa only [hA] using hd
    subst l
    dsimp only [q]; cases z <;> linarith only [hpos true,hpos false]
  have hh := Finset.sum_le_sum h
  rw [← Finset.sum_div] at hh
  apply hh.trans
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => q t (j,true)+q t (j,false))
    (show hits x T j ⊆ Finset.range T from Finset.filter_subset _ _) (fun t _ _ => add_nonneg (mass_pos F _ _).le (mass_pos F _ _).le)
  rw [div_le_div_iff_of_pos_right (F.wp _)]
  exact hs.trans_eq (by rw [Finset.sum_add_distrib]; rfl)

lemma upper (F : Model k) (x : ℕ → Node F) (T : ℕ) (j : Fin (k+1)) (N : ℝ)
    (hu : ∀ i : Site k,total F x T i ≤ 2*F.π i.1*N) :
    (∑ t ∈ hits x T j,load F x t) ≤ 4*(F.π j*N/F.w j) := by
  apply (active_load F x T j).trans
  rw [mul_div_assoc',div_le_div_iff_of_pos_right (F.wp _)]
  linarith only [hu (j,true),hu (j,false)]

lemma gross (F : Model k) (x : ℕ → Node F) (T : ℕ) (j : Fin (k+1))
    (hm : ∀ t < T,Move F (x t) (x (t+1))) :
    total F x T (j,true) ≤ (∑ t ∈ hits x T j,load F x t)*F.w j+T := by
  let q := fun t => mass F (x (t+1))
  have hmin (i : Site k) : F.M ≤ F.w i.1 := F.env.base _
  have hsub (t : ℕ) (ht : t < T) : q t (j,true) ≤ (if (active x t).1.val=j.val then load F x t*F.w j else 0)+1 := by
    have hcold (hi : (j,true) ≠ active x t) : q t (j,true) ≤ 1 := by
      apply ((hm t ht).cold (j,true) hi).trans
      apply (div_le_one (pow_pos (F.wp j) 8)).mpr
      exact one_le_pow₀ (by linarith [F.hM,hmin (j,true)])
    by_cases hi : (j,true)=active x t
    · have hlev : (active x t).1=j := hi ▸ rfl
      rw [ite_eq_left (congrArg Fin.val hlev),load,hlev,div_mul_cancel₀ _ (F.wp j).ne',← hi]
      dsimp only [q]; linarith
    · split
      · exact (hcold hi).trans (le_add_of_nonneg_left (mul_nonneg (div_nonneg (mass_pos F _ _).le (F.wp _).le : 0 ≤ load F x t) (F.wp j).le))
      · linarith only [hcold hi]
  have hsum := Finset.sum_le_sum (s := Finset.range T) fun t ht => hsub t (Finset.mem_range.mp ht)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_mul] at hsum
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hsum
  exact hsum

lemma clearing (F : Model k) (x : ℕ → Node F) (T : ℕ) (j : Fin (k+1)) (N : ℝ)
    (hN : (∑ i,total F x T i)=N) (hm : ∀ t < T,Move F (x t) (x (t+1)))
    (hπ : 1/20 ≤ F.π j) (hlo : F.π j*N/2 ≤ total F x T (j,true)) :
    N/80 ≤ (∑ t ∈ hits x T j,load F x t)*F.w j := by
  have hN' : 0 ≤ N := hN ▸ Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun t _ => (mass_pos F _ i).le))
  have hf := F.floor
  have hr := mul_le_mul_of_nonneg_right (show F.b ≤ 1 by linarith [F.small])
    (mul_nonneg F.hb.le (by linarith [F.hM] : 0 ≤ F.M))
  have hmin (i : Site k) : F.M ≤ F.w i.1 := F.env.base _
  have htime : (T:ℝ)*(F.b*F.M/8) ≤ N := by
    rw [← hN]; dsimp only [total]; rw [Finset.sum_comm,show (T:ℝ)*(F.b*F.M/8)=∑ _ ∈ Finset.range T,F.b*F.M/8 by simp]
    apply Finset.sum_le_sum; intro t ht
    have ha := raw_pos F x t (hm t (Finset.mem_range.mp ht))
    have hh := Finset.single_le_sum (s := Finset.univ) (fun i _ => (mass_pos F (x (t+1)) i).le) (Finset.mem_univ (active x t))
    nlinarith only [ha,hh,mul_le_mul_of_nonneg_left (hmin (active x t)) F.hb.le]
  have hsum := gross F x T j hm
  have hT : (T:ℝ)*80 ≤ N := by
    have h : (80:ℝ) ≤ F.b*F.M/8 := by nlinarith only [hf,hr]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg T)).trans htime
  nlinarith only [hsum,hT,hlo,mul_le_mul_of_nonneg_right hπ hN']

end LongTails.Proofs.SeparableLogisticLevelOccupancy

namespace LongTails.Proofs.SeparableLogisticFiniteMoments

lemma bound (E U : ℕ → ℝ) (b A z : ℝ) (N : ℕ) (hb : 0 < b) (hsmall : b ≤ 1/2^40)
    (hz : 0 ≤ z) (hinit : E 0 ≤ z) (hE : ∀ j,0 ≤ E j)
    (hU : ∀ i ≤ N,1 ≤ U i) (hA : A^2 ≤ 2)
    (hr : ∀ j i,j < i → i ≤ N → U j ≤ U i*(2*((i-j:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i-j)))
    (hcost : ∀ i,0 < i → i ≤ N →
      b/512*(E i*U i) ≤ 96^2+∑ j ∈ Finset.range i,
        192^2*(A^2)^(i-j)*(16*U j+2*b^2*(E j*U j))) :
    E N ≤ 24*(2^31/b)+z*(1/2:ℝ)^N := by
  have hrec := SeparableLogisticNormalizedCharge.normalize E U b A N hb hE hU hA hr hcost
  have hs : 12*(2^31/b)*b^2 ≤ 1/2 := by
    have he : 12*(2^31/b)*b^2=12*2^31*b := by field_simp [hb.ne']
    rw [he]; norm_num at hsmall ⊢; linarith
  simpa only [show (2:ℝ)*12=24 by norm_num] using
    SeparableLogisticLevelMoments.discounted E N (q := 1/2) (d := 1/2)
      (by norm_num) (by constructor <;> norm_num) (by norm_num : (1/2:ℝ)*(1/2)=1/4)
      (by norm_num) (by positivity) (sq_nonneg b) hz SeparableLogisticLevelMoments.kernel hs hinit hrec

end LongTails.Proofs.SeparableLogisticFiniteMoments

namespace LongTails.Proofs.SeparableLogisticLeafMoment

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticCutEnvelope
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticTraceMoments
open LongTails.Proofs.SeparableLogisticLevelOccupancy
open LongTails.Proofs.SeparableLogisticChainMass
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticDistanceKernel

variable {k : ℕ}

def clip (k j : ℕ) : Fin (k+1) := ⟨min j k,by omega⟩

lemma ratio (F : Model k) {N : ℝ} (hN : 0 ≤ N) (i j : Fin (k+1)) (hj : j < i) :
    F.π j*N/F.w j ≤ (F.π i*N/F.w i)*(2*((i.val-j.val:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i.val-j.val)) := by
  let d := i.val-j.val
  have hd : sep i j=d := by dsimp only [sep,d]; change j.val < i.val at hj; omega
  have hh := F.ratio i j
  rw [hd] at hh
  have hdec : (1/8:ℝ)^d=F.w i/F.w j := by
    have he : sep j i=d := by dsimp only [sep,d]; change j.val < i.val at hj; omega
    simpa only [decay,he] using weight_ratio (by linarith [F.hM] : 0 < F.M) j i hj.le
  change F.π j*N/F.w j ≤ F.π i*N/F.w i*(2*((d:ℝ)+1)^2*(1/8:ℝ)^d)
  rw [hdec]; field_simp [(F.wp j).ne',(F.wp i).ne',(F.wp j),(F.wp i)]
  nlinarith only [mul_le_mul_of_nonneg_right hh hN,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh hN) (F.wp i).le]

structure Capacity (F : Model k) (x : ℕ → Node F) (T : ℕ) where
  scale : Fin (k+1) → ℝ
  unit : ∀ i, 1 ≤ scale i
  transfer : ∀ i j : Fin (k+1), j < i →
    scale j ≤ scale i*(2*((i.val-j.val:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i.val-j.val))
  load_bound : ∀ j, (∑ t ∈ hits x T j,load F x t) ≤ 4*scale j

noncomputable def weighted_capacity (F : Model k) (x : ℕ → Node F) (T : ℕ) (N : ℝ)
    (hN : 0 ≤ N) (hu : ∀ j : Fin (k+1),1 ≤ F.π j*N/F.w j)
    (hmass : ∀ i : Site k,total F x T i ≤ 2*F.π i.1*N) : Capacity F x T :=
  ⟨fun j => F.π j*N/F.w j, hu, ratio F hN, fun j => upper F x T j N hmass⟩

noncomputable def total_capacity (F : Model k) (x : ℕ → Node F) (T : ℕ) (N P : ℝ)
    (total_eq : (∑ i,total F x T i)=N) (hP : 0 ≤ P) (hlo : P/2 ≤ F.s*N)
    (hnorm : (∑ i : Site k,F.π i.1)=1) (hunits : ∀ j : Fin (k+1),2*F.s*F.w j ≤ F.π j*P) :
    Capacity F x T := by
  have hn (i : Site k) : 0 ≤ total F x T i := Finset.sum_nonneg fun t _ => (mass_pos F _ i).le
  have hN : 0 ≤ N := total_eq ▸ Finset.sum_nonneg (fun i _ => hn i)
  refine ⟨fun j => N/F.w j, ?_, ?_, ?_⟩
  · intro j
    have hπ : F.π j ≤ 1 := hnorm ▸ Finset.single_le_sum (f := fun i : Site k => F.π i.1)
      (fun i _ => (F.hp i.1).le) (Finset.mem_univ (j,true))
    rw [le_div_iff₀ (F.wp j),one_mul]
    apply le_of_mul_le_mul_left (a := F.s) _ F.hs
    linarith only [hlo,(hunits j).trans (mul_le_of_le_one_left hP hπ)]
  · intro i j hj
    let d := i.val-j.val
    have hd : sep j i=d := by dsimp only [sep,d]; change j.val < i.val at hj; omega
    have decay_eq : (1/8:ℝ)^d=F.w i/F.w j := by
      simpa only [decay,hd] using weight_ratio (by linarith [F.hM] : 0 < F.M) j i hj.le
    have exact_ratio : N/F.w j=(N/F.w i)*(1/8:ℝ)^d := by rw [decay_eq]; field_simp [(F.wp i).ne']
    change N/F.w j ≤ (N/F.w i)*(2*((d:ℝ)+1)^2*(1/8:ℝ)^d)
    rw [exact_ratio]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hN (F.wp _).le)
    apply le_mul_of_one_le_left (by positivity)
    nlinarith only [Nat.cast_nonneg (α := ℝ) d,sq_nonneg (d:ℝ)]
  · intro j
    have pair : total F x T (j,true)+total F x T (j,false) ≤ N := by
      rw [← total_eq,Fintype.sum_prod_type]
      have h := Finset.single_le_sum (s := Finset.univ) (f := fun i : Fin (k+1) => ∑ b : Bool,total F x T (i,b))
        (fun i _ => Finset.sum_nonneg fun b _ => hn (i,b)) (Finset.mem_univ j)
      simpa only [Fintype.sum_bool,add_comm] using h
    apply (active_load F x T j).trans
    rw [mul_div_assoc',div_le_div_iff_of_pos_right (F.wp _)]
    linarith only [pair,hN]

lemma Capacity.transfer_nat {F : Model k} {x : ℕ → Node F} {T : ℕ} (C : Capacity F x T)
    (j i : ℕ) (hj : j < i) (hi : i ≤ k) :
    C.scale (clip k j) ≤ C.scale (clip k i)*(2*((i-j:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i-j)) := by
  have hc (n : ℕ) (h : n ≤ k) : (clip k n).val=n := Nat.min_eq_left h
  have hj' : j ≤ k := by omega
  have hlt : clip k j < clip k i := by
    change (clip k j).val < (clip k i).val; rwa [hc j hj',hc i hi]
  simpa only [hc j hj',hc i hi] using C.transfer _ _ hlt

lemma root_score (F : Model k) (x : ℕ → Node F) (t : ℕ) (j : Fin (k+1)) (hj : (active x t).1=j)
    (hm : Move F (x t) (x (t+1))) :
    load F x t ≤ 4*potential F.π F.w (x t).Y j := by
  let a := active x t
  have h := (terminal_cap F.env (x t).state F.π (fun i => (F.hp i).le) a).1
  rw [← hj,load,potential,mul_div_assoc',div_le_div_iff₀ (F.wp _) (mul_pos (F.hp _) (F.wp _))]
  have hu := mul_le_mul_of_nonneg_right hm.upper (F.hp a.1).le
  nlinarith only [mul_le_mul_of_nonneg_right h (F.wp a.1).le,mul_le_mul_of_nonneg_right hu (F.wp a.1).le]

lemma Capacity.initial_moment {F : Model k} {x : ℕ → Node F} {T : ℕ} (C : Capacity F x T)
    (φ : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) (hφ : ∀ a,0 ≤ a → a ≤ 4*F.B → φ a ≤ M*a)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) :
    (∑ t ∈ hits x T 0,φ (load F x t))/C.scale 0 ≤ 4*M := by
  have point (t : ℕ) (ht : t ∈ hits x T 0) : φ (load F x t) ≤ M*load F x t := by
    have mem := Finset.mem_filter.mp ht
    have active_zero : (active x t).1=0 := Fin.ext mem.2
    have cap := (x t).control 0
    change potential F.π F.w (x t).Y 0 ≤ F.B*(1+5*(96*F.b))^min 0 ((x t).p.1.val+1) at cap
    simp only [Nat.zero_min,pow_zero,mul_one] at cap
    apply hφ _ (div_nonneg (mass_pos F _ _).le (F.wp _).le)
    exact (root_score F x t 0 active_zero (hm t (Finset.mem_range.mp mem.1))).trans
      (mul_le_mul_of_nonneg_left cap (by norm_num))
  rw [div_le_iff₀ (zero_lt_one.trans_le (C.unit 0))]
  have h := Finset.sum_le_sum point
  rw [← Finset.mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left (C.load_bound 0) hM]

lemma amplification_sq (F : Model k) (hb : F.b ≤ 1/2^40) :
    (1+5*(96*F.b))^2 ≤ 36/35 := by
  have h : 1+5*(96*F.b) ≤ 101/100 := by norm_num at hb ⊢; linarith
  exact (pow_le_pow_left₀ (by linarith [F.hb]) h 2).trans (by norm_num)

lemma bound_with_capacity (F : Model k) (x : ℕ → Node F) (T : ℕ) (C : Capacity F x T)
    (hb : F.b ≤ 1/2^40)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (hstart : 0 < T → root F x 0)
    (hinit : ∀ j : Fin (k+1),0 < j.val → potential F.π F.w (x 0).Y j ≤ 96) :
    (∑ t ∈ hits x T (Fin.last k),(load F x t)^2) ≤
      (24*(2^31/F.b)+16*F.B*(1/2:ℝ)^k)*C.scale (Fin.last k) := by
  classical
  let L := fun t => (active x t).1.val
  let r := load F x
  let A := 1+5*(96*F.b)
  let S := fun j : ℕ => SeparableLogisticNormalizedCharge.group L T j
  let U := fun j : ℕ => C.scale (clip k j)
  let E := fun j : ℕ => (∑ t ∈ S j,(r t)^2)/U j
  have hr (t : ℕ) : 0 ≤ r t := div_nonneg (mass_pos F _ _).le (F.wp _).le
  have hp (j : ℕ) : 0 < U j := zero_lt_one.trans_le (C.unit _)
  have hE (j : ℕ) : 0 ≤ E j := div_nonneg (Finset.sum_nonneg fun t _ => sq_nonneg _) (hp j).le
  have hsq (j : ℕ) : E j*U j=∑ t ∈ S j,(r t)^2 := div_mul_cancel₀ _ (hp j).ne'
  have hc (j : ℕ) (hj : j ≤ k) : (clip k j).val=j := Nat.min_eq_left hj
  have hs (j : ℕ) (hj : j ≤ k) : S j=hits x T (clip k j) := by
    dsimp only [S,hits,L]; rw [hc j hj]
  have hsum (j : ℕ) (hj : j ≤ k) : (∑ t ∈ S j,r t) ≤ 4*U j := by
    rw [hs j hj]; exact C.load_bound _
  have h₀ : E 0 ≤ 16*F.B := by
    have h := C.initial_moment (fun a => a^2) (M := 4*F.B)
      (by linarith [F.sizeBound]) (fun a ha hcap => by rw [sq]; exact mul_le_mul_of_nonneg_right hcap ha) hm
    change E 0 ≤ 4*(4*F.B) at h
    linarith only [h]
  have hA : A^2 ≤ 2 := (amplification_sq F hb).trans (by norm_num)
  have hcost (i : ℕ) (hi : 0 < i) (hk : i ≤ k) : F.b/512*(E i*U i) ≤ 96^2+∑ j ∈ Finset.range i,
      192^2*(A^2)^(i-j)*(16*U j+2*F.b^2*(E j*U j)) := by
    let l := clip k i
    have hl : l.val=i := hc i hk
    have h := charge F x T l (hl ▸ hi) hstart hm
    have hpot : 0 ≤ potential F.π F.w (x 0).Y l := div_nonneg
      (terminal_cap F.env (x 0).state F.π (fun j => (F.hp j).le) (l,false)).2 (mul_nonneg (F.hp _).le (F.wp _).le)
    have hfee := SeparableLogisticNormalizedCharge.aggregate L r (root F x) T i F.b A F.hb
      (by linarith [F.small]) hr (fun t ht hh => root_load F x t (hm t ht) hh)
    have heq (t : ℕ) : (l=(active x t).1) ↔ L t=i := ⟨fun he => (congrArg Fin.val he).symm.trans hl,
      fun he => Fin.ext (hl.trans he.symm)⟩
    have heq' (t : ℕ) : ((active x t).1 < l) ↔ L t < i := by dsimp only [L]; rw [Fin.lt_def,hl]
    have hh : (∑ t ∈ Finset.range T,if l=(active x t).1 then F.b/128*(load F x t)^2/4 else 0)=F.b/512*(E i*U i) := by
      rw [hsq,Finset.mul_sum]; dsimp only [S,SeparableLogisticNormalizedCharge.group]; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro t _; by_cases hti : L t=i <;> simp [heq,hti,r]; ring
    rw [hh] at h
    simp only [heq',hl] at h
    apply h.trans
    apply add_le_add (pow_le_pow_left₀ hpot (hinit l (hl ▸ hi)) 2)
    apply hfee.trans
    apply Finset.sum_le_sum; intro j hj
    rw [hsq]
    have hj' : j ≤ k := (Finset.mem_range.mp hj).le.trans hk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hsum j hj']
  have h := SeparableLogisticFiniteMoments.bound E U F.b A (16*F.B) k F.hb hb
    (by linarith [F.sizeBound]) h₀ hE (fun j _ => C.unit _) hA C.transfer_nat hcost
  have he : clip k k=Fin.last k := Fin.ext (hc k le_rfl)
  have hf := mul_le_mul_of_nonneg_right h (hp k).le
  rw [hsq,hs k le_rfl,he] at hf
  simpa only [U,he,r] using hf

lemma bound (F : Model k) (x : ℕ → Node F) (T : ℕ) (N : ℝ) (hN : 0 < N)
    (hu : ∀ j : Fin (k+1),1 ≤ F.π j*N/F.w j) (hb : F.b ≤ 1/2^40)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (hstart : 0 < T → root F x 0)
    (hinit : ∀ j : Fin (k+1),0 < j.val → potential F.π F.w (x 0).Y j ≤ 96)
    (hmass : ∀ i : Site k,total F x T i ≤ 2*F.π i.1*N) :
    (∑ t ∈ hits x T (Fin.last k),(load F x t)^2) ≤
      (24*(2^31/F.b)+16*F.B*(1/2:ℝ)^k)*(F.π (Fin.last k)*N/F.w (Fin.last k)) :=
  bound_with_capacity F x T (weighted_capacity F x T N hN.le hu hmass) hb hm hstart hinit

end LongTails.Proofs.SeparableLogisticLeafMoment

namespace LongTails.Proofs.SeparableLogisticFiringMoments

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
lemma busy (steps : Finset ι) (roots : Finset κ) (owner : ι → κ) (q : ι → ℝ) (V W : κ → ℝ)
    (hroot : ∀ t ∈ steps,owner t ∈ roots) (hq : ∀ t ∈ steps,0 ≤ q t)
    (hV : ∀ r ∈ roots,0 ≤ V r) (hmax : ∀ t ∈ steps,q t ≤ V (owner t))
    (hload : ∀ r ∈ roots,(∑ t ∈ steps.filter (fun t => owner t=r),q t) ≤ W r) :
    (∑ t ∈ steps,(q t)^2) ≤ ∑ r ∈ roots,V r*W r := by
  classical
  have eq (r : κ) : (∑ t ∈ steps.filter (fun t => owner t=r),q t)=
        ∑ t ∈ steps,if owner t=r then q t else 0 := Finset.sum_filter ..
  calc
    _ ≤ ∑ t ∈ steps,V (owner t)*q t := Finset.sum_le_sum fun t ht => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hmax t ht) (hq t ht)
    _ = ∑ t ∈ steps,∑ r ∈ roots,if owner t=r then V r*q t else 0 := by
      apply Finset.sum_congr rfl; intro t ht; simp [hroot t ht]
    _ = ∑ r ∈ roots,V r*(∑ t ∈ steps.filter (fun t => owner t=r),q t) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
      rw [eq,Finset.mul_sum]; simp only [mul_ite,mul_zero]
    _ ≤ _ := Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hload r hr) (hV r hr)

omit [DecidableEq ι] in
lemma roots (S : Finset ι) (q : ι → ℝ) (b : ℝ) {w : ℝ} (hw : 0 < w)
    (hreg : ∀ i ∈ S,w/2 ≤ q i) :
    (∑ i ∈ S,(1+b*q i/w)^2) ≤ 4*(∑ i ∈ S,q i)/w+2*b^2*(∑ i ∈ S,(q i)^2)/w^2 := by
  have h (i : ι) (hi : i ∈ S) : (1+b*q i/w)^2 ≤ 4*q i/w+2*b^2*(q i)^2/w^2 := by
    have hr := hreg i hi
    have h₀ : 1 ≤ 2*q i/w := (le_div_iff₀ hw).mpr (by linarith)
    have hsq := sq_nonneg (1-b*q i/w)
    have heq : (b*q i/w)^2=b^2*(q i)^2/w^2 := by ring
    linarith only [hsq,heq,h₀,show 4*q i/w=2*(2*q i/w) by ring,show 2*b^2*(q i)^2/w^2=2*(b^2*(q i)^2/w^2) by ring,
      show (1+b*q i/w)^2+(1-b*q i/w)^2=2+2*(b*q i/w)^2 by ring]
  have hh := Finset.sum_le_sum h
  simpa only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum] using hh

omit [DecidableEq ι] in
lemma count (S : Finset ι) (q : ι → ℝ) {N a V w : ℝ} (hN : 0 < N) (ha : 0 ≤ a)
    (hV : 0 < V) (hw : 0 < w) (hload : a*N ≤ ∑ i ∈ S,q i)
    (hsq : (∑ i ∈ S,(q i)^2) ≤ V*w*N) :
    a^2*N/(V*w) ≤ S.card := by
  have h := (pow_le_pow_left₀ (mul_nonneg ha hN.le) hload 2).trans (sq_sum_le_card_mul_sum_sq (s := S) (f := q))
  have hh := h.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg S.card))
  rw [div_le_iff₀ (mul_pos hV hw)]
  apply le_of_mul_le_mul_right (a := N) _ hN
  nlinarith only [hh]

end LongTails.Proofs.SeparableLogisticFiringMoments

namespace LongTails.Proofs.SeparableLogisticNominalHorizon

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticTraceMoments
open LongTails.Proofs.SeparableLogisticLevelOccupancy
open LongTails.Proofs.SeparableLogisticChainMass
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticLevelCut

variable {k : ℕ}

lemma initial_tail (F : Model k) (D : ℝ) (j : Fin (k+1)) (hj : 0 < j.val) :
    potential F.π F.w (SeparableLogisticInitialCharge.start F D) j ≤ 96 := by
  have hne : j ≠ 0 := fun h => by rw [h] at hj; exact (Nat.lt_irrefl 0 hj)
  rw [potential,SeparableLogisticInitialCharge.tail_value,ite_eq_right hne,add_zero,div_le_iff₀ (mul_pos (F.hp j) (F.wp j))]
  have h := weight_total (M := F.M) j (by linarith [F.hM]) F.π (fun i => (F.hp i).le) F.ratio
  change (∑ i ∈ tail j,F.π i.1*F.w i.1) ≤ 96*F.π j*F.w j at h
  have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ F.b/2 by linarith [F.hb])
  nlinarith only [h₁,mul_le_mul_of_nonneg_right (show F.b/2 ≤ 1 by linarith [F.small]) (mul_nonneg (F.hp j).le (F.wp j).le)]

lemma duration (F : Model k) (D z : ℝ) (hD : 0 ≤ D) (hB : 96+D/F.w 0 ≤ F.B)
    (wh : 384*F.w 0 ≤ D) (hz : 0 < z) (hπ : ∀ l,z ≤ F.π l) (hnorm : (∑ i : Site k,F.π i.1)=1)
    (hroom : 40*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8))*F.s ≤ 1)
    (hb : F.b ≤ 1/2^40) (hdecay : F.B*(1/2:ℝ)^k ≤ 2^31/F.b)
    (hunits : ∀ l : Fin (k+1),2*F.s*F.w l ≤ F.π l*(F.π 0*D))
    (hleaf : 1/20 ≤ F.π (Fin.last k)) :
    ∃ T : ℕ,∃ x : ℕ → Node F,
      x 0=SeparableLogisticInitialCharge.initial F D hD hB ∧
      (¬∃ i,eligible F.w (x T).Y i) ∧ (∀ t < T,Move F (x t) (x (t+1))) ∧
      (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ energy F (x 0) ∧
      (F.b*(F.π 0*D))/(2^51*F.s*F.w (Fin.last k)) ≤ T := by
  let v := SeparableLogisticInitialCharge.initial F D hD hB
  obtain ⟨T,x,hx,halt,ht,hup⟩ := run F v
  have hm (t : ℕ) (h : t < T) := (ht t h).2
  have hY : (x 0).Y=SeparableLogisticInitialCharge.start F D := by rw [hx]; rfl
  let N := ∑ i,total F x T i
  have hstart (hh : 0 < T) : root F x 0 := by
    have h := (hm 0 hh).chosen
    rw [hx] at h
    change regular F.w (x 0).Y (active x 0); rw [hY]
    exact SeparableLogisticInitialCharge.first_regular F D _ h
  obtain ⟨hlo,_,hocc⟩ := distribution F x T D z hD hY wh hm halt hz hπ hnorm hroom
  change F.π 0*D/2 ≤ F.s*N at hlo
  let C := SeparableLogisticLeafMoment.total_capacity F x T N (F.π 0*D) rfl
    (mul_nonneg (F.hp 0).le hD) hlo hnorm hunits
  let leaf : Fin (k+1) := Fin.last k
  have hmoment := SeparableLogisticLeafMoment.bound_with_capacity F x T C hb hm hstart
    (fun j hj => hY ▸ initial_tail F D j hj)
  have hload := clearing F x T leaf N rfl hm hleaf (hocc (leaf,true)).1
  let W := F.w leaf
  have hscale : 0 < N/W := zero_lt_one.trans_le (C.unit leaf)
  have hW : 0 < W := F.wp leaf
  let V := (2:ℝ)^37/F.b
  have hV : 0 < V := div_pos (by norm_num) F.hb
  have hleafSize : (1/80)*(N/W) ≤ ∑ t ∈ hits x T leaf,load F x t := by
    rw [show (1/80)*(N/W)=(N/80)/W by ring,div_le_iff₀ hW]; exact hload
  have hbound : 24*(2^31/F.b)+16*F.B*(1/2:ℝ)^k ≤ V := by
    dsimp only [V]; rw [show (2:ℝ)^37/F.b=64*(2^31/F.b) by ring]; nlinarith only [hdecay,show (0:ℝ) ≤ 2^31/F.b by positivity [F.hb]]
  have hsqs : (∑ t ∈ hits x T leaf,(load F x t)^2) ≤ V*1*(N/W) := by
    rw [mul_one]
    exact hmoment.trans (mul_le_mul_of_nonneg_right hbound hscale.le)
  have hcnt := SeparableLogisticFiringMoments.count (hits x T leaf) (load F x)
    hscale (by norm_num : (0:ℝ) ≤ 1/80) hV (by norm_num : (0:ℝ) < 1) hleafSize hsqs
  have hcard : (hits x T leaf).card ≤ T := (Finset.card_le_card (show hits x T leaf ⊆ Finset.range T from Finset.filter_subset _ _)).trans_eq (Finset.card_range T)
  refine ⟨T,x,hx,halt,hm,by rwa [hx],?_⟩
  rw [div_le_iff₀ (by positivity [F.hs] : 0 < 2^51*F.s*W)]
  rw [div_le_iff₀ (mul_pos hV zero_lt_one),mul_one] at hcnt
  dsimp only [V] at hcnt
  have H := mul_le_mul_of_nonneg_right hcnt (mul_nonneg F.hb.le hW.le)
  have he₁ : (1/80:ℝ)^2*(N/W)*(F.b*W)=(1/80:ℝ)^2*N*F.b := by field_simp
  have he₂ : ((hits x T leaf).card:ℝ)*(2^37/F.b)*(F.b*W)=(hits x T leaf).card*2^37*W := by field_simp [F.hb.ne']
  rw [he₁,he₂] at H
  have hT : ((hits x T leaf).card:ℝ) ≤ T := by exact_mod_cast hcard
  nlinarith only [mul_le_mul_of_nonneg_left H F.hs.le,mul_le_mul_of_nonneg_left hlo F.hb.le,
    mul_le_mul_of_nonneg_right hT (mul_nonneg hW.le F.hs.le),mul_nonneg (Nat.cast_nonneg T) (mul_nonneg hW.le F.hs.le)]

end LongTails.Proofs.SeparableLogisticNominalHorizon
