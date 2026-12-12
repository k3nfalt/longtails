import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticAttenuatedDuration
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
  intro t
  simpa only [show (2:ℝ)*2048=4096 by norm_num] using
    SeparableLogisticLevelMoments.discounted E t (q := 9/10) (d := 1/7)
      (by norm_num) (by constructor <;> norm_num) (by norm_num : (9/10:ℝ)*(1/7)=9/70)
      (by norm_num) hC hv hz kernel hsmall h₀ (fun i _ => hrec i)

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
  exact SeparableLogisticNormalizedCharge.normalize_moment E U b A (36/35) (9/70)
    (mom b) N hb hE hU hA (by norm_num) (by norm_num) (nonneg hb.le) hr hcost

end LongTails.Proofs.SeparableLogisticFractionalCharge

namespace LongTails.Proofs.SeparableLogisticFractionalFinite

open LongTails.Proofs.SeparableLogisticFractionalPower

lemma bound (E U : ℕ → ℝ) (b A z : ℝ) (N : ℕ) (hb : 0 < b) (hsmall : rad b ≤ 1/2^45)
    (hz : 0 ≤ z) (hinit : E 0 ≤ z) (hE : ∀ j,0 ≤ E j)
    (hU : ∀ i ≤ N,1 ≤ U i) (hA : A^2 ≤ 36/35)
    (hr : ∀ j i,j < i → i ≤ N → U j ≤ U i*(2*((i-j:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i-j)))
    (hcost : ∀ i,0 < i → i ≤ N →
      b/512*(E i*U i) ≤ 96^2+∑ j ∈ Finset.range i,
        192^2*(A^2)^(i-j)*(16*U j+2*mom b*(E j*U j))) :
    E N ≤ 4096*(2^31/b)+z*(1/7:ℝ)^N := by
  have hrec := SeparableLogisticFractionalCharge.normalize E U b A N hb hE hU hA hr hcost
  have hs : 2048*(2^31/b)*mom b ≤ 1/2 := by
    have he : 2048*(2^31/b)*mom b=2048*2^31*rad b := by dsimp only [mom]; field_simp [hb.ne']
    rw [he]; norm_num at hsmall ⊢; linarith
  simpa only [show (2:ℝ)*2048=4096 by norm_num] using
    SeparableLogisticLevelMoments.discounted E N (q := 9/10) (d := 1/7)
      (by norm_num) (by constructor <;> norm_num) (by norm_num : (9/10:ℝ)*(1/7)=9/70)
      (by norm_num) (by positivity) (nonneg hb.le) hz SeparableLogisticFractionalKernel.kernel hs hinit hrec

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
    F.π j*N/F.w j ≤ (F.π i*N/F.w i)*(2*((i.val-j.val:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i.val-j.val)) :=
  SeparableLogisticLeafMoment.ratio F hN i j hj

lemma bound_with_capacity (F : Model k) (x : ℕ → Node F) (T : ℕ) (C : SeparableLogisticLeafMoment.Capacity F x T)
    (hb : F.b ≤ 1/2^40) (hrad : rad F.b ≤ 1/2^45)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (hstart : 0 < T → root F x 0)
    (hinit : ∀ j : Fin (k+1),0 < j.val → potential F.π F.w (x 0).Y j ≤ 96) :
    (∑ t ∈ hits x T (Fin.last k),mom (load F x t)) ≤
      (4096*(2^31/F.b)+16*rad F.B*(1/7:ℝ)^k)*C.scale (Fin.last k) := by
  classical
  let L := fun t => (active x t).1.val
  let r := load F x
  let A := 1+5*(96*F.b)
  let S := fun j : ℕ => SeparableLogisticNormalizedCharge.group L T j
  let U := fun j : ℕ => C.scale (clip k j)
  let E := fun j : ℕ => (∑ t ∈ S j,mom (r t))/U j
  have hr (t : ℕ) : 0 ≤ r t := div_nonneg (mass_pos F _ _).le (F.wp _).le
  have hp (j : ℕ) : 0 < U j := zero_lt_one.trans_le (C.unit _)
  have hE (j : ℕ) : 0 ≤ E j := div_nonneg (Finset.sum_nonneg fun t _ => nonneg (hr t)) (hp j).le
  have hsq (j : ℕ) : E j*U j=∑ t ∈ S j,mom (r t) := div_mul_cancel₀ _ (hp j).ne'
  have hc (j : ℕ) (hj : j ≤ k) : (clip k j).val=j := Nat.min_eq_left hj
  have hs (j : ℕ) (hj : j ≤ k) : S j=hits x T (clip k j) := by
    dsimp only [S,hits,L]; rw [hc j hj]
  have hsum (j : ℕ) (hj : j ≤ k) : (∑ t ∈ S j,r t) ≤ 4*U j := by
    rw [hs j hj]; exact C.load_bound _
  have h₀ : E 0 ≤ 16*rad F.B := by
    have hB : 0 ≤ F.B := by linarith [F.sizeBound]
    have h := C.initial_moment mom (M := 4*rad F.B) (by positivity [rad_pos hB]) (by
      intro a ha hcap
      have hh := rad_le ha hcap
      rw [rad_mul (by norm_num) hB] at hh
      have bound := hh.trans (mul_le_mul_of_nonneg_right (rad_linear (by norm_num : (1:ℝ) ≤ 4)) (rad_pos hB))
      exact (mul_le_mul_of_nonneg_left bound ha).trans_eq (mul_comm _ _)) hm
    change E 0 ≤ 4*(4*rad F.B) at h
    linarith only [h]
  have hA : A^2 ≤ 36/35 := SeparableLogisticLeafMoment.amplification_sq F hb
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
    (by positivity [rad_pos (by linarith [F.sizeBound] : 0 ≤ F.B)]) h₀ hE (fun j _ => C.unit _) hA C.transfer_nat hcost
  have he : clip k k=Fin.last k := Fin.ext (hc k le_rfl)
  have hf := mul_le_mul_of_nonneg_right h (hp k).le
  rw [hsq,hs k le_rfl,he] at hf
  simpa only [U,he,r] using hf

end LongTails.Proofs.SeparableLogisticFractionalLeaf

namespace LongTails.Proofs.SeparableLogisticFractionalDuration

open SeparableLogisticPriority SeparableLogisticControlledTrace SeparableLogisticCutEvolution
open SeparableLogisticTraceMoments SeparableLogisticLevelOccupancy SeparableLogisticChainMass
open SeparableLogisticGeometricSites SeparableLogisticInitialCharge SeparableLogisticFractionalPower

variable {k : ℕ}

lemma truncate {r θ K : ℝ} (hr : 0 ≤ r) (hθ : 0 < θ) (hK : 0 < K) (big : K ≤ rad θ) :
    r ≤ θ+mom r/K := by
  by_cases h : r ≤ θ
  · linarith only [h,div_nonneg (nonneg hr) hK.le]
  · have z := mul_le_mul_of_nonneg_left (big.trans (rad_le hθ.le (le_of_not_ge h))) hr
    have : r ≤ mom r/K := (le_div_iff₀ hK).mpr z
    linarith only [this,hθ]

lemma threshold {E : ℝ} (hE : 1 ≤ E) : 2^111*E ≤ rad (2^148*E^2) := by
  have hp : 0 ≤ E := zero_le_one.trans hE
  have two : rad ((2:ℝ)^148)=2^111 := by
    rw [rad,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_natCast]
    norm_num
  rw [rad_mul (by positivity) (by positivity),two,rad_pow hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  rw [← pow_mul,show 2*2=4 by rfl,rad_spec hp]
  exact pow_le_pow_right₀ hE (by decide)

lemma count {ι : Type*} (S : Finset ι) (f : ι → ℝ) {N T W E : ℝ}
    (hT : 0 ≤ T) (hW : 1 ≤ W) (hE : 1 ≤ E) (hf : ∀ i ∈ S,0 ≤ f i)
    (hc : (S.card:ℝ) ≤ T) (hload : N/(40*E) ≤ (∑ i ∈ S,f i)*W+T)
    (hmom : (∑ i ∈ S,mom (f i)) ≤ 2^104*(N/W)) :
    N ≤ 2^155*E^3*W*T := by
  have hpW : 0 < W := zero_lt_one.trans_le hW
  have hpE : 0 < E := zero_lt_one.trans_le hE
  have point := Finset.sum_le_sum fun i hi => truncate (θ := 2^148*E^2) (K := 2^111*E)
    (hf i hi) (by positivity) (by positivity) (threshold hE)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_div] at point
  have mass : (∑ i ∈ S,f i)*W ≤ T*(2^148*E^2)*W+N/(128*E) := by
    calc
      _ ≤ (T*(2^148*E^2)+2^104*(N/W)/(2^111*E))*W := by
        apply mul_le_mul_of_nonneg_right _ hpW.le
        exact point.trans (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
          (div_le_div_of_nonneg_right hmom (by positivity)))
      _ = _ := by field_simp; ring
  have one : 1 ≤ E^2*W := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) hW
  have total : N/(40*E) ≤ T*(2^148*E^2)*W+N/(128*E)+T := by linarith only [hload,mass]
  have scaled := mul_le_mul_of_nonneg_right total hpE.le
  have e₁ : N/(40*E)*E=N/40 := by field_simp
  have e₂ : (T*(2^148*E^2)*W+N/(128*E)+T)*E=2^148*(E^3*W*T)+N/128+T*E := by field_simp
  rw [e₁,e₂] at scaled
  have tail : T*E ≤ E^3*W*T := by
    have h := mul_le_mul_of_nonneg_right one (mul_nonneg hT hpE.le)
    linarith only [h,show E^2*W*(T*E)=E^3*W*T by ring]
  have pos : 0 ≤ E^3*W*T := by positivity
  linarith only [scaled,tail,pos]

lemma duration (F : Model k) (D z X : ℝ) (hD : 0 ≤ D) (hB : 96+D/F.w 0 ≤ F.B)
    (wh : 384*F.w 0 ≤ D) (hz : 0 < z) (hπ : ∀ l,z ≤ F.π l) (hnorm : (∑ i : Site k,F.π i.1)=1)
    (hX : 0 ≤ X) (hR : 2*F.s*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8)) ≤ X^2)
    (hshift : 4*Real.exp X*F.w 0 ≤ F.π 0*D)
    (hb : F.b=1/2^60) (hdecay : rad F.B*(1/7:ℝ)^k ≤ 2^31/F.b)
    (hunits : ∀ l : Fin (k+1),2*F.s*F.w l ≤ F.π l*(F.π 0*D))
    (hleaf : 1/20 ≤ F.π (Fin.last k)) :
    ∃ T : ℕ,∃ x : ℕ → Node F,
      x 0=initial F D hD hB ∧ (¬∃ i,eligible F.w (x T).Y i) ∧ (∀ t < T,Move F (x t) (x (t+1))) ∧
      (T:ℝ)*(F.s*(F.b*F.M/8)) ≤ energy F (x 0) ∧
      F.π 0*D ≤ 2^156*F.s*F.w (Fin.last k)*(Real.exp X)^3*T := by
  obtain ⟨T,x,hx,halt,ht,hup⟩ := run F (initial F D hD hB)
  have hm (t : ℕ) (h : t < T) := (ht t h).2
  have hY : (x 0).Y=start F D := by rw [hx]; rfl
  let E := Real.exp X
  have hp : 0 < E := Real.exp_pos _
  have he : 1 ≤ E := Real.one_le_exp hX
  let N := ∑ i,total F x T i
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => (mass_pos F _ i).le
  have hstart (hh : 0 < T) : root F x 0 := by
    have h := (hm 0 hh).chosen
    rw [hx] at h
    change regular F.w (x 0).Y (active x 0); rw [hY]
    exact first_regular F D _ h
  obtain ⟨hlo,hocc⟩ := SeparableLogisticAttenuatedDuration.distribution F x T D z X hD hY wh hm halt
    hz hπ hnorm hX hR hshift
  change F.π 0*D/2 ≤ F.s*N at hlo
  let C := SeparableLogisticLeafMoment.totalCapacity F x T N (F.π 0*D) rfl
    (mul_nonneg (F.hp 0).le hD) hlo hnorm hunits
  let leaf : Fin (k+1) := Fin.last k
  let W := F.w leaf
  have hW : 1 ≤ W := by have hh := SeparableLogisticWarmState.weight F.env leaf; change 8 ≤ W at hh; linarith
  have hrad : rad F.b ≤ 1/2^45 := by
    rw [hb,rad_inv (by positivity),rad,← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_natCast]
    norm_num
  have hmoment := SeparableLogisticFractionalLeaf.bound_with_capacity F x T C
    (by rw [hb]; norm_num) hrad hm hstart
    (fun j hj => hY ▸ SeparableLogisticNominalHorizon.initial_tail F D j hj)
  have hcoef : 4096*(2^31/F.b)+16*rad F.B*(1/7:ℝ)^k ≤ 2^104 := by
    rw [hb] at hdecay ⊢; norm_num at hdecay ⊢; linarith only [hdecay]
  have hmom : (∑ t ∈ hits x T leaf,mom (load F x t)) ≤ 2^104*(N/W) :=
    hmoment.trans (mul_le_mul_of_nonneg_right hcoef (zero_le_one.trans (C.unit leaf)))
  have hc : ((hits x T leaf).card:ℝ) ≤ T := by
    exact_mod_cast (Finset.card_le_card (show hits x T leaf ⊆ Finset.range T from Finset.filter_subset _ _)).trans_eq (Finset.card_range T)
  have hl : N/(40*E) ≤ (∑ i ∈ hits x T leaf,load F x i)*W+T := by
    apply le_trans _ ((hocc (leaf,true)).1.trans (gross F x T leaf hm))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hleaf (mul_nonneg hp.le hN)]
  have hcount := count (hits x T leaf) (load F x) (Nat.cast_nonneg T) hW he
    (fun t _ => div_nonneg (mass_pos F _ _).le (F.wp _).le) hc hl hmom
  refine ⟨T,x,hx,halt,hm,by rwa [hx],?_⟩
  have h := mul_le_mul_of_nonneg_left hcount F.hs.le
  change F.π 0*D ≤ 2^156*F.s*W*E^3*T
  linarith only [h,hlo,show F.s*(2^155*E^3*W*T)=2^155*F.s*W*E^3*T by ring]

end LongTails.Proofs.SeparableLogisticFractionalDuration
