import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticFiringDistribution
import LongTails.Proofs.SeparableLogisticFractionalMoment

namespace LongTails.Proofs.SeparableLogisticFractionalKernel

lemma kernel (t : ℕ) : (∑ j ∈ Finset.range t,((j:ℝ)+1)^2*(9/10:ℝ)^j) ≤ 2048 := by
  let f := fun j : ℕ => (10*(j:ℝ)^2+200*j+1900)*(9/10:ℝ)^j
  have hf (j : ℕ) : ((j:ℝ)+1)^2*(9/10:ℝ)^j=f j-f (j+1) := by dsimp only [f]; rw [Nat.cast_succ,pow_succ]; ring
  simp_rw [hf]; rw [Finset.sum_range_sub']
  have ht : 0 ≤ f t := by dsimp [f]; positivity
  have hzero : f 0=1900 := by norm_num [f]
  linarith

lemma propagate (E : ℕ → ℝ) {C v z : ℝ} (hv : 0 ≤ v) (hC : 0 ≤ C) (hz : 0 ≤ z)
    (hsmall : 2048*C*v ≤ 1/2) (h₀ : E 0 ≤ z)
    (hrec : ∀ t,E (t+1) ≤ C*∑ j ∈ Finset.range (t+1),
      (((j+1:ℕ):ℝ)+1)^2*(9/70:ℝ)^(j+1)*(1+v*E (t-j))) :
    ∀ t,E t ≤ 4096*C+z*(1/7:ℝ)^t := by
  let k := fun j : ℕ => ((j:ℝ)+1)^2*(9/10:ℝ)^j
  have hk (j : ℕ) : 0 ≤ k j := by dsimp only [k]; positivity
  have hk' (t : ℕ) : (∑ j ∈ Finset.range (t+1),k (j+1)) ≤ 2048 := by
    have hh := kernel (t+2)
    change (∑ j ∈ Finset.range (t+2),k j) ≤ 2048 at hh
    rw [Finset.sum_range_succ'] at hh
    linarith only [hh,hk 0]
  intro t; induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simpa using h₀.trans (show z ≤ 4096*C+z by linarith)
    | succ t =>
      let P := (1/7:ℝ)^(t+1)
      have hP : 0 ≤ P := by dsimp [P]; positivity
      let A := 1+4096*C*v+z*P*v
      have hA : 0 ≤ A := by dsimp [A]; positivity
      have bound (j : ℕ) (hj : j ∈ Finset.range (t+1)) :
          (((j+1:ℕ):ℝ)+1)^2*(9/70:ℝ)^(j+1)*(1+v*E (t-j)) ≤ k (j+1)*A := by
        have hjt := Finset.mem_range_succ_iff.mp hj
        have he := ih (t-j) (by omega)
        have h₁ : (9/70:ℝ)^(j+1) = (9/10:ℝ)^(j+1)*(1/7:ℝ)^(j+1) := by rw [← mul_pow]; norm_num
        have h₂ : (1/7:ℝ)^(j+1)*(1/7:ℝ)^(t-j)=P := by rw [← pow_add,show j+1+(t-j)=t+1 by omega]
        have h₃ := pow_le_one₀ (by norm_num : 0 ≤ (1/7:ℝ)) (by norm_num) (n := j+1)
        have h₄ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1/7:ℝ)^(j+1)*v)
        have h₅ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ C*v)
        have h₆ := congrArg (fun x : ℝ => z*v*x) h₂
        have h₇ : (1/7:ℝ)^(j+1)*(1+v*E (t-j)) ≤ A := by dsimp only [A]; nlinarith only [h₃,h₄,h₅,h₆]
        rw [h₁]; dsimp only [k]; convert mul_le_mul_of_nonneg_left h₇ (hk (j+1)) using 1; dsimp only [k]; ring
      have hsum := Finset.sum_le_sum bound
      rw [← Finset.sum_mul] at hsum
      have hfinal := (hrec t).trans (mul_le_mul_of_nonneg_left
        (hsum.trans (mul_le_mul_of_nonneg_right (hk' t) hA)) hC)
      change E (t+1) ≤ 4096*C+z*P
      dsimp only [A] at hfinal
      nlinarith only [hfinal,mul_le_mul_of_nonneg_right hsmall hC,
        mul_le_mul_of_nonneg_right hsmall (mul_nonneg hz hP),mul_nonneg hz hP]

end LongTails.Proofs.SeparableLogisticFractionalKernel

namespace LongTails.Proofs.SeparableLogisticFractionalCharge

open LongTails.Proofs.SeparableLogisticFractionalPower
open LongTails.Proofs.SeparableLogisticNormalizedCharge (sum_group group)

lemma charge {b r : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hr : 1/2 ≤ r) :
    mom (96+96*b*(1+r)) ≤ 192^2*(4*r+2*mom b*mom r) := by
  have hh : 96+96*b*(1+r) ≤ 192*(1+b*r) := by nlinarith only [hb',mul_nonneg hb.le (by linarith : 0 ≤ r)]
  have hp : 0 ≤ 96+96*b*(1+r) := by positivity [hb,hr]
  have hbase : 0 ≤ 1+b*r := by positivity [hr]
  have h₁ := mono hp hh
  rw [weighted (by norm_num) hbase] at h₁
  have h₂ := add_one (mul_nonneg hb.le (by linarith : 0 ≤ r))
  rw [weighted hb.le (by linarith : 0 ≤ r)] at h₂
  have h₃ := mul_le_mul (quadratic (by norm_num : (1:ℝ) ≤ 192)) h₂ (nonneg hbase) (by positivity)
  nlinarith only [h₁,h₃,hr]

lemma aggregate (L : ℕ → ℕ) (r : ℕ → ℝ) (root : ℕ → Prop) [DecidablePred root] (T i : ℕ)
    (b A : ℝ) (hAp : 1 ≤ A) (hb : 0 < b) (hb' : b ≤ 1) (hr : ∀ t,0 ≤ r t)
    (hroot : ∀ t < T,root t → 1/2 ≤ r t) :
    (∑ t ∈ Finset.range T,if root t ∧ L t < i then mom ((96+96*b*(1+r t))*A^(i-L t)) else 0) ≤
      ∑ j ∈ Finset.range i,192^2*(A^2)^(i-j)*
        (4*(∑ t ∈ group L T j,r t)+2*mom b*∑ t ∈ group L T j,mom (r t)) := by
  let f (j t : ℕ) := 192^2*(A^2)^(i-j)*(4*r t+2*mom b*mom (r t))
  have h (t : ℕ) (ht : t ∈ Finset.range T) : (if root t ∧ L t < i then mom ((96+96*b*(1+r t))*A^(i-L t)) else 0) ≤
      if L t < i then f (L t) t else 0 := by
    by_cases hlt : L t < i
    · rw [ite_eq_left hlt]; by_cases hrt : root t
      · rw [ite_eq_left ⟨hrt,hlt⟩,weighted (by positivity [hr t,nonneg hb.le,nonneg (hr t)]) (by positivity [hAp]),nth (by linarith only [hAp])]
        have hh := mul_le_mul_of_nonneg_right (charge hb hb' (hroot t (Finset.mem_range.mp ht) hrt))
          (pow_nonneg (sq_nonneg A) (i-L t))
        dsimp only [f]
        have hpow := pow_le_pow_left₀ (nonneg (by linarith : 0 ≤ A)) (quadratic hAp) (i-L t)
        have hv := mul_le_mul_of_nonneg_left hpow (nonneg (show 0 ≤ 96+96*b*(1+r t) by positivity [hr t,nonneg hb.le,nonneg (hr t)]))
        linarith only [hh,hv]
      · rw [ite_eq_right (by simp [hrt])]; dsimp only [f]; positivity [hr t,nonneg hb.le,nonneg (hr t)]
    · simp [hlt]
  apply (Finset.sum_le_sum h).trans_eq
  rw [sum_group]; apply Finset.sum_congr rfl; intro j _
  dsimp only [f]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]

lemma normalize (E U : ℕ → ℝ) (b A : ℝ) (N : ℕ) (hb : 0 < b) (hE : ∀ j,0 ≤ E j)
    (hU : ∀ i ≤ N,1 ≤ U i) (hA : A^2 ≤ 36/35)
    (hr : ∀ j i,j < i → i ≤ N → U j ≤ U i*(2*((i-j:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i-j)))
    (hcost : ∀ i,0 < i → i ≤ N →
      b/512*(E i*U i) ≤ 96^2+∑ j ∈ Finset.range i,
        192^2*(A^2)^(i-j)*(16*U j+2*mom b*(E j*U j))) :
    ∀ t,t < N → E (t+1) ≤ (2^31/b)*∑ j ∈ Finset.range (t+1),
        (((j+1:ℕ):ℝ)+1)^2*(9/70:ℝ)^(j+1)*(1+mom b*E (t-j)) := by
  intro t ht
  let i := t+1
  let W (j : ℕ) := (((i-j:ℕ):ℝ)+1)^2*(9/70:ℝ)^(i-j)*(1+mom b*E j)
  have hle (j : ℕ) (hj : j ∈ Finset.range i) :
      192^2*(A^2)^(i-j)*(16*U j+2*mom b*(E j*U j)) ≤ (2^21*U i)*W j := by
    let d := i-j
    have h₁ : (A^2)^d ≤ (36/35:ℝ)^d := pow_le_pow_left₀ (sq_nonneg _) hA d
    have h₂ := hr j i (Finset.mem_range.mp hj) ht
    have heq : (36/35:ℝ)^d*(1/8:ℝ)^d=(9/70:ℝ)^d := by rw [← mul_pow]; norm_num
    have hj' : 0 ≤ U j := by linarith [hU j (by dsimp only [i] at hj; simp only [Finset.mem_range] at hj; omega)]
    have hm := mul_le_mul h₁ h₂ hj' (by positivity)
    have h₃ : 0 ≤ mom b*E j := mul_nonneg (nonneg hb.le) (hE j)
    have hx : (A^2)^d*U j ≤ (U i*2*(((d:ℝ)+1)^2))*(9/70:ℝ)^d := by
      rw [← heq]; dsimp only [d] at *; nlinarith only [hm]
    have hpos : 0 ≤ (A^2)^d*U j := mul_nonneg (pow_nonneg (sq_nonneg _) _) hj'
    dsimp only [W]; change 192^2*(A^2)^d*_ ≤ 2^21*U i*((((d:ℝ)+1)^2*(9/70:ℝ)^d)*(1+mom b*E j))
    nlinarith only [hx,mul_le_mul_of_nonneg_right hx h₃,hpos,mul_nonneg hpos h₃]
  have hs := Finset.sum_le_sum hle
  rw [← Finset.mul_sum] at hs
  have hw (j : ℕ) : 0 ≤ W j := by dsimp only [W]; positivity [hE j,nonneg hb.le]
  have hone : 1/2 ≤ ∑ j ∈ Finset.range i,W j := by
    have hm := Finset.single_le_sum (s := Finset.range i) (fun j _ => hw j)
      (Finset.mem_range.mpr (show t < i from Nat.lt_succ_self _))
    have h : i-t=1 := by dsimp only [i]; omega
    have hh : 1/2 ≤ W t := by dsimp only [W]; rw [h]; norm_num; nlinarith only [mul_nonneg (nonneg hb.le) (hE t)]
    exact hh.trans hm
  have hcost' := hcost i (Nat.zero_lt_succ _) ht
  have hui := hU i ht
  have hx : b/512*E i ≤ 2^22*∑ j ∈ Finset.range i,W j := by
    apply le_of_mul_le_mul_right (a := U i) _ (by linarith)
    have hcombine := hcost'.trans (add_le_add (le_refl (96^2:ℝ)) hs)
    linarith only [hcombine,mul_le_mul hui hone (by norm_num) (by linarith only [hui])]
  have heq : (∑ j ∈ Finset.range i,W j)=∑ j ∈ Finset.range (t+1),
      (((j+1:ℕ):ℝ)+1)^2*(9/70:ℝ)^(j+1)*(1+mom b*E (t-j)) := by
    rw [← Finset.sum_range_reflect W i]; apply Finset.sum_congr rfl
    intro j hj; dsimp only [W,i] at *; simp only [Finset.mem_range] at hj
    rw [show t+1-1-j=t-j by omega,show t+1-(t-j)=j+1 by omega]
  rw [← heq,div_mul_eq_mul_div,le_div_iff₀ hb]; linarith only [hx]

end LongTails.Proofs.SeparableLogisticFractionalCharge

namespace LongTails.Proofs.SeparableLogisticFractionalFinite

open LongTails.Proofs.SeparableLogisticFractionalPower

lemma bound (E U : ℕ → ℝ) (b A z : ℝ) (N : ℕ) (hb : 0 < b) (hsmall : rad b ≤ 1/2^48)
    (hz : 0 ≤ z) (hinit : E 0 ≤ z) (hE : ∀ j,0 ≤ E j)
    (hU : ∀ i ≤ N,1 ≤ U i) (hA : A^2 ≤ 36/35)
    (hr : ∀ j i,j < i → i ≤ N → U j ≤ U i*(2*((i-j:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i-j)))
    (hcost : ∀ i,0 < i → i ≤ N →
      b/512*(E i*U i) ≤ 96^2+∑ j ∈ Finset.range i,
        192^2*(A^2)^(i-j)*(16*U j+2*mom b*(E j*U j))) :
    E N ≤ 4096*(2^31/b)+z*(1/7:ℝ)^N := by
  let F := fun i => if i ≤ N then E i else 0
  have hF (j : ℕ) : 0 ≤ F j := by dsimp only [F]; split <;> first | exact hE _ | exact le_rfl
  have hrec := SeparableLogisticFractionalCharge.normalize E U b A N hb hE hU hA hr hcost
  have h₀ : F 0 ≤ z := by simpa only [F,Nat.zero_le,ite_true] using hinit
  have hs : 2048*(2^31/b)*mom b ≤ 1/2 := by
    have he : 2048*(2^31/b)*mom b=2048*2^31*rad b := by dsimp only [mom]; field_simp [hb.ne']
    rw [he]; norm_num at hsmall ⊢; linarith
  have h := SeparableLogisticFractionalKernel.propagate F (nonneg hb.le) (by positivity : 0 ≤ (2:ℝ)^31/b) hz hs h₀ (by
    intro t
    by_cases ht : t < N
    · rw [show F (t+1)=E (t+1) by simp [F,ht]]
      convert hrec t ht using 2
      apply Finset.sum_congr rfl; intro j hj
      simp only [F,ite_eq_left (show t-j ≤ N by omega)]
    · rw [show F (t+1)=0 by simp [F,show ¬t+1 ≤ N by omega]]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity [hF (t-j),nonneg hb.le])) N
  simpa [F] using h

end LongTails.Proofs.SeparableLogisticFractionalFinite

namespace LongTails.Proofs.SeparableLogisticFractionalLeaf

open LongTails.Proofs.SeparableLogisticFractionalPower
open LongTails.Proofs.SeparableLogisticLeafMoment (root_score)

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

lemma bound (F : Model k) (x : ℕ → Node F) (T : ℕ) (N : ℝ) (hN : 0 < N)
    (hu : ∀ j : Fin (k+1),1 ≤ F.π j*N/F.w j) (hb : F.b ≤ 1/2^40) (hrad : rad F.b ≤ 1/2^48)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (hstart : 0 < T → root F x 0)
    (hinit : ∀ j : Fin (k+1),0 < j.val → potential F.π F.w (x 0).Y j ≤ 96)
    (hmass : ∀ i : Site k,total F x T i ≤ 2*F.π i.1*N) :
    (∑ t ∈ hits x T (Fin.last k),mom (load F x t)) ≤
      (4096*(2^31/F.b)+16*rad F.B*(1/7:ℝ)^k)*(F.π (Fin.last k)*N/F.w (Fin.last k)) := by
  classical
  let L := fun t => (active x t).1.val
  let r := load F x
  let A := 1+5*(96*F.b)
  let S := fun j : ℕ => SeparableLogisticNormalizedCharge.group L T j
  let U := fun j : ℕ => F.π (clip k j)*N/F.w (clip k j)
  let E := fun j : ℕ => (∑ t ∈ S j,mom (r t))/U j
  have hr (t : ℕ) : 0 ≤ r t := div_nonneg (mass_pos F _ _).le (F.wp _).le
  have hp (j : ℕ) : 0 < U j := div_pos (mul_pos (F.hp _) hN) (F.wp _)
  have hE (j : ℕ) : 0 ≤ E j := div_nonneg (Finset.sum_nonneg fun t _ => nonneg (hr t)) (hp j).le
  have hsq (j : ℕ) : E j*U j=∑ t ∈ S j,mom (r t) := div_mul_cancel₀ _ (hp j).ne'
  have hc (j : ℕ) (hj : j ≤ k) : (clip k j).val=j := Nat.min_eq_left hj
  have hs (j : ℕ) (hj : j ≤ k) : S j=hits x T (clip k j) := by
    dsimp only [S,hits,L]; rw [hc j hj]
  have hsum (j : ℕ) (hj : j ≤ k) : (∑ t ∈ S j,r t) ≤ 4*U j := by
    rw [hs j hj]; exact upper F x T (clip k j) N hmass
  have h₀ : E 0 ≤ 16*rad F.B := by
    have hmax (t : ℕ) (ht : t ∈ S 0) : r t ≤ 4*F.B := by
      have hmem := Finset.mem_filter.mp ht
      have ha : (active x t).1=0 := Fin.ext hmem.2
      have h := (x t).control 0
      change potential F.π F.w (x t).Y 0 ≤ F.B*(1+5*(96*F.b))^min 0 ((x t).p.1.val+1) at h
      simp only [Nat.zero_min,pow_zero,mul_one] at h
      exact (root_score F x t 0 ha (hm t (Finset.mem_range.mp hmem.1))).trans (mul_le_mul_of_nonneg_left h (by norm_num))
    dsimp only [E]; rw [div_le_iff₀ (hp 0)]
    have hh := Finset.sum_le_sum (s := S 0) fun t ht => show mom (r t) ≤ (4*rad F.B)*r t by
      dsimp only [mom]; rw [mul_comm (r t)]
      have hh := rad_le (hr t) (hmax t ht)
      rw [rad_mul (by norm_num) (by linarith [F.sizeBound])] at hh
      exact mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_right
        (rad_linear (by norm_num : (1:ℝ) ≤ 4)) (rad_pos (by linarith [F.sizeBound])))) (hr t)
    rw [← Finset.mul_sum] at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_left (hsum 0 (Nat.zero_le _)) (by positivity [rad_pos (by linarith [F.sizeBound] : 0 ≤ F.B)] : 0 ≤ 4*rad F.B)]
  have hA : A^2 ≤ 36/35 := by
    have h₁ : A ≤ 101/100 := by dsimp only [A]; norm_num at hb ⊢; linarith
    have hh := pow_le_pow_left₀ (show 0 ≤ A by dsimp only [A]; linarith [F.hb]) h₁ 2
    nlinarith only [hh]
  have hratio (j i : ℕ) (hj : j < i) (hi : i ≤ k) :
      U j ≤ U i*(2*((i-j:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i-j)) := by
    have hj' : j ≤ k := by omega
    have hlt : clip k j < clip k i := by
      change (clip k j).val < (clip k i).val; rwa [hc j hj',hc i hi]
    simpa only [U,hc j hj',hc i hi] using ratio F hN.le _ _ hlt
  have hcost (i : ℕ) (hi : 0 < i) (hk : i ≤ k) : F.b/512*(E i*U i) ≤ 96^2+∑ j ∈ Finset.range i,
      192^2*(A^2)^(i-j)*(16*U j+2*mom F.b*(E j*U j)) := by
    let l := clip k i
    have hl : l.val=i := hc i hk
    have h := SeparableLogisticFractionalTrace.charge F x T l (hl ▸ hi) hstart hm
    have hpot : 0 ≤ potential F.π F.w (x 0).Y l := div_nonneg
      (terminal_cap F.env (x 0).state F.π (fun j => (F.hp j).le) (l,false)).2 (mul_nonneg (F.hp _).le (F.wp _).le)
    have hfee := SeparableLogisticFractionalCharge.aggregate L r (root F x) T i F.b A (by dsimp only [A]; linarith [F.hb]) F.hb
      (by linarith [F.small]) hr (fun t ht hh => root_load F x t (hm t ht) hh)
    have heq (t : ℕ) : (l=(active x t).1) ↔ L t=i := ⟨fun he => (congrArg Fin.val he).symm.trans hl,
      fun he => Fin.ext (hl.trans he.symm)⟩
    have heq' (t : ℕ) : ((active x t).1 < l) ↔ L t < i := by dsimp only [L]; rw [Fin.lt_def,hl]
    have hh : (∑ t ∈ Finset.range T,if l=(active x t).1 then F.b/128*mom (load F x t)/4 else 0)=F.b/512*(E i*U i) := by
      rw [hsq,Finset.mul_sum]; dsimp only [S,SeparableLogisticNormalizedCharge.group]; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro t _; by_cases hti : L t=i <;> simp [heq,hti,r]; ring
    rw [hh] at h
    simp only [heq',hl] at h
    apply h.trans
    apply add_le_add ((mono hpot (hinit l (hl ▸ hi))).trans (quadratic (by norm_num)))
    apply hfee.trans
    apply Finset.sum_le_sum; intro j hj
    rw [hsq]
    have hj' : j ≤ k := (Finset.mem_range.mp hj).le.trans hk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hsum j hj']
  have h := SeparableLogisticFractionalFinite.bound E U F.b A (16*rad F.B) k F.hb hrad
    (by positivity [rad_pos (by linarith [F.sizeBound] : 0 ≤ F.B)]) h₀ hE (fun j _ => hu _) hA hratio hcost
  have he : clip k k=Fin.last k := Fin.ext (hc k le_rfl)
  have hf := mul_le_mul_of_nonneg_right h (hp k).le
  rw [hsq,hs k le_rfl,he] at hf
  simpa only [U,he,r] using hf

end LongTails.Proofs.SeparableLogisticFractionalLeaf

namespace LongTails.Proofs.SeparableLogisticFractionalCount

open LongTails.Proofs.SeparableLogisticFractionalPower

lemma truncate {ι : Type*} (S : Finset ι) (r : ι → ℝ) {U V : ℝ} (hV : 0 < V)
    (hr : ∀ i ∈ S,0 ≤ r i) (hl : U/80 ≤ ∑ i ∈ S,r i) (hu : (∑ i ∈ S,mom (r i)) ≤ V*U) :
    U ≤ 160*(S.card:ℝ)*(160*V)^16 := by
  let K := 160*V
  have hK : 0 < K := by dsimp only [K]; positivity
  have hh (i) (hi : i ∈ S) : r i ≤ K^16+mom (r i)/K := by
    by_cases hv : r i ≤ K^16
    · linarith only [hv,div_nonneg (nonneg (hr i hi)) hK.le]
    · have hv' : K ≤ rad (r i) := by
        by_contra! hc
        have := pow_lt_pow_left₀ hc (rad_pos (hr i hi)) (by decide : 16 ≠ 0)
        rw [rad_spec (hr i hi)] at this
        exact hv this.le
      have hri : r i ≤ mom (r i)/K := (le_div_iff₀ hK).mpr (mul_le_mul_of_nonneg_left hv' (hr i hi))
      linarith only [hri,pow_nonneg hK.le 16]
  have H := hl.trans (Finset.sum_le_sum hh)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div] at H
  have h := div_le_div_of_nonneg_right hu hK.le
  have heq : V*U/K=U/160 := by dsimp only [K]; field_simp
  rw [heq] at h
  dsimp only [K] at H; nlinarith only [H,h]

end LongTails.Proofs.SeparableLogisticFractionalCount

namespace LongTails.Proofs.SeparableLogisticFractionalDuration

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticTraceMoments
open LongTails.Proofs.SeparableLogisticLevelOccupancy
open LongTails.Proofs.SeparableLogisticChainMass
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticLevelCut

open LongTails.Proofs.SeparableLogisticFractionalPower
open LongTails.Proofs.SeparableLogisticNominalHorizon (initial_tail)

variable {k : ℕ}

lemma duration (F : Model k) (D z : ℝ) (hD : 0 ≤ D) (hB : 96+D/F.w 0 ≤ F.B)
    (wh : 384*F.w 0 ≤ D) (hz : 0 < z) (hπ : ∀ l,z ≤ F.π l) (hnorm : (∑ i : Site k,F.π i.1)=1)
    (hroom : 40*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8))*F.s ≤ 1)
    (hb : F.b ≤ 1/2^40) (hrad : rad F.b ≤ 1/2^48) (hdecay : rad F.B*(1/7:ℝ)^k ≤ 2^31/F.b)
    (hunits : ∀ l : Fin (k+1),2*F.s*F.w l ≤ F.π l*(F.π 0*D))
    (hleaf : 1/20 ≤ F.π (Fin.last k)) :
    ∃ T : ℕ,∃ x : ℕ → Node F,
      x 0=SeparableLogisticInitialCharge.initial F D hD hB ∧
      (¬∃ i,eligible F.w (x T).Y i) ∧ (∀ t < T,Move F (x t) (x (t+1))) ∧
      (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ energy F (x 0) ∧
      (F.π 0*D)/(512*(2^52/F.b)^16*F.s*F.w (Fin.last k)) ≤ T := by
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
  have hDp : 0 < D := by linarith [F.wp 0]
  have hNp : 0 < N := by
    by_contra! hh
    linarith only [hlo,mul_pos (F.hp 0) hDp,mul_nonpos_of_nonneg_of_nonpos F.hs.le hh]
  have hu (j : Fin (k+1)) : 1 ≤ F.π j*N/F.w j := by
    rw [le_div_iff₀ (F.wp j),one_mul]
    apply le_of_mul_le_mul_right (a := F.s) _ F.hs
    nlinarith only [hunits j,mul_le_mul_of_nonneg_left hlo (F.hp j).le]
  let leaf : Fin (k+1) := Fin.last k
  have hmoment := SeparableLogisticFractionalLeaf.bound F x T N hNp hu hb hrad hm hstart
    (fun j hj => hY ▸ initial_tail F D j hj) (fun i => (hocc i).2)
  have hload := clearing F x T leaf N rfl hm hleaf (hocc (leaf,true)).1
  let W := F.w leaf
  have hW : 0 < W := F.wp leaf
  let V := (2:ℝ)^44/F.b
  have hV : 0 < V := div_pos (by norm_num) F.hb
  have hpi : F.π leaf ≤ 1 := hnorm ▸ Finset.single_le_sum (f := fun i : Site k => F.π i.1) (fun i _ => (F.hp i.1).le) (Finset.mem_univ (leaf,true))
  have hleafSize : (1/80)*(N/W) ≤ ∑ t ∈ hits x T leaf,load F x t := by
    rw [show (1/80)*(N/W)=(N/80)/W by ring,div_le_iff₀ hW]; exact hload
  have hmul : 0 ≤ F.π leaf*N/W := div_nonneg (mul_nonneg (F.hp _).le hNp.le) hW.le
  have hbound : 4096*(2^31/F.b)+16*rad F.B*(1/7:ℝ)^k ≤ V := by
    dsimp only [V]; rw [show (2:ℝ)^44/F.b=8192*(2^31/F.b) by ring]
    linarith only [hdecay,show (0:ℝ) ≤ 2^31/F.b by positivity [F.hb]]
  have hload' : N/W/80 ≤ ∑ t ∈ hits x T leaf,load F x t := by linarith only [hleafSize]
  have hsum : (∑ t ∈ hits x T leaf,mom (load F x t)) ≤ V*(N/W) := by
    apply hmoment.trans
    apply mul_le_mul hbound _ hmul hV.le
    exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hpi hNp.le]) hW.le
  have hcnt := SeparableLogisticFractionalCount.truncate (hits x T leaf) (load F x) hV
    (fun t _ => div_nonneg (mass_pos F _ _).le (F.wp _).le) hload' hsum
  have hcard : (hits x T leaf).card ≤ T := (Finset.card_le_card (show hits x T leaf ⊆ Finset.range T from Finset.filter_subset _ _)).trans_eq (Finset.card_range T)
  refine ⟨T,x,hx,halt,hm,by rwa [hx],?_⟩
  have hV' : 160*V ≤ 2^52/F.b := by dsimp only [V]; rw [mul_div_assoc',div_le_div_iff_of_pos_right F.hb]; norm_num
  let R := (2^52/F.b)^16
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hr : (160*V)^16 ≤ R := pow_le_pow_left₀ (by positivity) hV' 16
  have hc : (hits x T leaf).card*160 ≤ (T:ℝ)*160 := by
    have hle : ((hits x T leaf).card:ℝ) ≤ T := by exact_mod_cast hcard
    linarith only [hle]
  have hh : N/W ≤ 160*(T:ℝ)*R := hcnt.trans (mul_le_mul (by linarith only [hc]) hr (by positivity) (by positivity))
  have hh' := (div_le_iff₀ hW).mp hh
  change F.π 0*D/(512*R*F.s*W) ≤ (T:ℝ)
  rw [div_le_iff₀ (by dsimp only [R]; positivity [F.hs,F.hb])]
  nlinarith only [mul_le_mul_of_nonneg_left hh' F.hs.le,hlo,
     mul_nonneg (Nat.cast_nonneg T) (mul_nonneg hR (mul_nonneg F.hs.le hW.le))]

end LongTails.Proofs.SeparableLogisticFractionalDuration
