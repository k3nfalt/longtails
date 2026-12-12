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

end LongTails.Proofs.SeparableLogisticLevelOccupancy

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

structure Capacity (F : Model k) (x : ℕ → Node F) (T : ℕ) where
  scale : Fin (k+1) → ℝ
  unit : ∀ i, 1 ≤ scale i
  transfer : ∀ i j : Fin (k+1), j < i →
    scale j ≤ scale i*(2*((i.val-j.val:ℕ)+1:ℝ)^2*(1/8:ℝ)^(i.val-j.val))
  load_bound : ∀ j, (∑ t ∈ hits x T j,load F x t) ≤ 4*scale j

noncomputable def totalCapacity (F : Model k) (x : ℕ → Node F) (T : ℕ) (N P : ℝ)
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

end LongTails.Proofs.SeparableLogisticLeafMoment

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

end LongTails.Proofs.SeparableLogisticNominalHorizon
