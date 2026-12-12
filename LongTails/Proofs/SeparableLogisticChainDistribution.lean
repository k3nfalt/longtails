import LongTails.Proofs.SeparableLogisticRelayGeometry
import Mathlib.Algebra.Order.Chebyshev
import LongTails.Proofs.SeparableLogisticControlledSchedule

namespace LongTails.Proofs.SeparableLogisticPathResistance

open LongTails.Proofs.SeparableLogisticGraphFlux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma deviation (v : ℕ → ℝ) (n : ℕ) {t : ℕ} (ht : t ≤ n) :
    (v t-v 0)^2 ≤ (n:ℝ)*∑ j ∈ Finset.range n,(v (j+1)-v j)^2 := by
  have hh := sq_sum_le_card_mul_sum_sq (s := Finset.range t) (f := fun j => v (j+1)-v j)
  rw [Finset.sum_range_sub,Finset.card_range] at hh
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : ℕ => (v (j+1)-v j)^2)
    (Finset.range_mono ht) (fun _ _ _ => sq_nonneg _)
  exact hh.trans (mul_le_mul (by exact_mod_cast ht) hle (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

lemma resistance (A : ι → ι → ℝ) (v : ι → ℝ) (hA : ∀ i j,0 ≤ A i j)
    {n : ℕ} (p : ℕ → ι) (hinj : Set.InjOn p (Finset.range n)) {b : ℝ} (hb : 0 < b)
    (hedge : ∀ j < n,b ≤ A (p j) (p (j+1))) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (v (p i)-v (p j))^2 ≤ (4*n/b)*energy A v := by
  let u := fun j => v (p j)
  let D := ∑ t ∈ Finset.range n,(u (t+1)-u t)^2
  have hsum (t : ℕ) (ht : t ∈ Finset.range n) :
      b*(u (t+1)-u t)^2 ≤ ∑ l,A (p t) l*(v (p t)-v l)^2 := by
    have hh := Finset.single_le_sum (s := Finset.univ) (f := fun l => A (p t) l*(v (p t)-v l)^2)
      (fun l _ => mul_nonneg (hA _ _) (sq_nonneg _)) (Finset.mem_univ (p (t+1)))
    have hx := mul_le_mul_of_nonneg_right (hedge t (Finset.mem_range.mp ht)) (sq_nonneg (u (t+1)-u t))
    dsimp only [u] at hx ⊢
    exact hx.trans (by convert hh using 1; ring)
  have hE : b*D ≤ energy A v := by
    dsimp only [D]; rw [Finset.mul_sum]
    apply (Finset.sum_le_sum hsum).trans
    classical
    let f := fun i => ∑ l,A i l*(v i-v l)^2
    change (∑ i ∈ Finset.range n,f (p i)) ≤ _
    rw [← Finset.sum_image (f := f) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
      Finset.sum_nonneg (fun l _ => mul_nonneg (hA _ _) (sq_nonneg _)))
  have hu := deviation u n hi
  have hv := deviation u n hj
  change _ ≤ (n:ℝ)*D at hu hv
  have hh : (u i-u j)^2 ≤ 4*(n:ℝ)*D := by
    nlinarith only [hu,hv,sq_nonneg ((u i-u 0)+(u j-u 0))]
  change (u i-u j)^2 ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  nlinarith only [mul_le_mul_of_nonneg_right hh hb.le,
    mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end LongTails.Proofs.SeparableLogisticPathResistance

namespace LongTails.Proofs.SeparableLogisticReverseVoltage

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticInitialCharge
open LongTails.Proofs.SeparableLogisticGraphFlux
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticCenteredStep
open LongTails.Proofs.SeparableLogisticGramInverse

variable {k : ℕ}

noncomputable def wire (F : Model k) (i j : Site k) := F.π i.1*F.π j.1*F.K i j

lemma voltage (F : Model k) (Q : Site k → ℝ) (i : Site k) :
    current (wire F) (fun j => Q j/F.π j.1) i=F.π i.1*(Q i-off F.K Q i)-F.s*Q i := by
  have h (j : Site k) : wire F i j*(Q i/F.π i.1-Q j/F.π j.1)=
      Q i*(F.π j.1*F.K i j)-F.π i.1*(F.K i j*Q j) := by
    dsimp only [wire]; field_simp [(F.hp i.1).ne',(F.hp j.1).ne']
  have hb := SeparableLogisticLevelGram.balance F.π (s := F.s) (b := F.b) F.hp i
  change (∑ j,F.π j.1*F.K i j)=F.π i.1-F.s at hb
  have hall : (∑ j,F.K i j*Q j)=off F.K Q i := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),Frame.K,SeparableLogisticLevelGram.diagonal,zero_mul,add_zero]; rfl
  rw [current,Finset.sum_congr rfl (fun j _ => h j),Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hb,hall]; ring

lemma conservation (F : Model k) (x : ℕ → Node F) (T : ℕ) (hm : ∀ t < T,Move F (x t) (x (t+1))) :
    let Q := fun i => ∑ t ∈ Finset.range T,mass F (x (t+1)) i
    (∀ i,(x 0).Y i-(x T).Y i=Q i-off F.K Q i) ∧
      energy F (x 0)-energy F (x T)=F.s*∑ i,Q i := by
  let q := fun t => mass F (x (t+1))
  constructor
  · intro i
    have hh := Finset.sum_congr (s₁ := Finset.range T) rfl (fun t ht => show (x t).Y i-(x (t+1)).Y i=
        q t i-off F.K (q t) i by
      rw [(hm t (Finset.mem_range.mp ht)).update]; dsimp only [reverseStep,q]; ring)
    rw [Finset.sum_range_sub',Finset.sum_sub_distrib] at hh
    rw [hh]; congr 1
    dsimp only [off,q]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl
    intro j _; rw [Finset.mul_sum]
  · apply SeparableLogisticFiniteTrace.telescope (energy F ∘ x) q F.s T
    intro t ht
    dsimp only [Function.comp_apply,SeparableLogisticControlledTrace.energy]
    rw [(hm t ht).update]
    exact SeparableLogisticTailFlux.full F.K (fun i => F.π i.1) (q t) (x t).Y
      (SeparableLogisticLevelGram.diagonal F.π F.s F.b) F.bal

lemma terminal_abs (F : Model k) (x : Node F) (hx : ¬∃ i,eligible F.w x.Y i) (i : Site k) :
    |x.Y i| ≤ F.w i.1 := by
  have lt (i : Site k) : x.Y i < F.w i.1 := lt_of_not_ge (fun hh => hx ⟨i,hh⟩)
  have hh := (cap F.env x.state i).2
  have hm : x.Y (mate i) < F.w i.1 := lt (mate i)
  exact abs_le.mpr ⟨by linarith only [hm,hh],(lt i).le⟩

end LongTails.Proofs.SeparableLogisticReverseVoltage

namespace LongTails.Proofs.SeparableLogisticConductance

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticReverseVoltage
open LongTails.Proofs.SeparableLogisticGraphFlux
open LongTails.Proofs.SeparableLogisticPathResistance

variable {k : ℕ}

def walk (k t : ℕ) : Site k := (⟨min (t/2) k,by omega⟩,decide (t%2=1))

def index (a : Site k) := 2*a.1.val+if a.2 then 1 else 0

lemma inverse (a : Site k) : walk k (index a)=a := by
  obtain ⟨i,b⟩ := a; have hi := i.isLt
  cases b <;> apply Prod.ext <;> simp [walk,index,Fin.ext_iff] <;> omega

lemma reverse (t : ℕ) (ht : t ≤ 2*k+1) : index (walk k t)=t := by
  simp only [walk,index,decide_eq_true_eq]
  split <;> omega

lemma index_bound (a : Site k) : index a ≤ 2*k+1 := by
  have h := a.1.isLt; unfold index; split <;> omega

lemma path (F : Model k) (v : Site k → ℝ) (i j : Site k) {z : ℝ} (hz : 0 < z)
    (hmin : ∀ l,z ≤ F.π l) :
    (v i-v j)^2 ≤ (4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8))*energy (wire F) v := by
  let n := 2*k+1
  have hn : Set.InjOn (walk k) (Finset.range n) := by
    intro x hx y hy hw
    have h₁ := reverse x (k := k) (Finset.mem_range.mp hx).le
    have h₂ := reverse y (k := k) (Finset.mem_range.mp hy).le
    rw [hw] at h₁; omega
  have he (t : ℕ) (ht : t < n) : z^2*F.b/8 ≤ wire F (walk k t) (walk k (t+1)) := by
    have hne : walk k t ≠ walk k (t+1) := by
      intro h; have h₁ := reverse t (k := k) (by dsimp only [n] at ht; omega)
      rw [h,reverse (k := k) (t+1) (by dsimp only [n] at ht; omega)] at h₁; omega
    have ha : (walk k t).1.val ≤ (walk k (t+1)).1.val := by simp only [walk]; omega
    have hb : (walk k (t+1)).1.val ≤ (walk k t).1.val+1 := by simp only [walk]; omega
    have hc : F.b/8 ≤ F.K (walk k t) (walk k (t+1)) := (F.env.adjacent _ _ hne ha hb).1
    have hp := mul_le_mul (hmin (walk k t).1) (hmin (walk k (t+1)).1) hz.le (F.hp _).le
    dsimp only [wire]; rw [sq,mul_div_assoc]
    simpa only [mul_assoc] using mul_le_mul hp hc (show 0 ≤ F.b/8 by linarith [F.hb]) (mul_nonneg (F.hp _).le (F.hp _).le)
  have hb : 0 < z^2*F.b/8 := by positivity [F.hb]
  simpa only [inverse] using resistance (wire F) v (fun i j => mul_nonneg (mul_nonneg (F.hp _).le (F.hp _).le)
    (F.nonneg _ _)) (walk k) hn hb he (index_bound i) (index_bound j)

end LongTails.Proofs.SeparableLogisticConductance

namespace LongTails.Proofs.SeparableLogisticMacroPartition

open LongTails.Proofs.SeparableLogisticMacroCharge

lemma charge_moment (φ : Moment) (P : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (level : ℕ → ℕ) (root : ℕ → Prop)
    [DecidablePred root] (T i : ℕ) (C d b : ℝ) (hC : 1 ≤ C) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hstart : 0 < T → root 0) (hrelay : ∀ t,t+1 < T → ¬root (t+1) → level (t+1)=level t+1)
    (hr : ∀ t,0 ≤ r t) (hp : ∀ t,0 ≤ P i t)
    (hroot : ∀ t < T,root t → ∀ l,level t < l → P l t ≤ C)
    (hup : ∀ t < T,∀ l, level t < l → P l (t+1) ≤ P l t+d*(1+r t))
    (hcap : ∀ t < T,r t ≤ 4*P (level t) t)
    (hdec : ∀ t < T,i ≤ level t → P i (t+1)+(if i=level t then b*r t else 0) ≤ P i t) :
    φ.value (P i T)+(∑ t ∈ Finset.range T,if i=level t then b*φ.value (r t)/4 else 0) ≤
      φ.value (P i 0)+∑ t ∈ Finset.range T,if root t ∧ level t < i then
        φ.value ((C+d*(1+r t))*(1+5*d)^(i-level t)) else 0 := by
  let cost (t : ℕ) := if i=level t then b*φ.value (r t)/4 else 0
  let fee (t : ℕ) := if root t ∧ level t < i then φ.value ((C+d*(1+r t))*(1+5*d)^(i-level t)) else 0
  have claim (n : ℕ) (hn : n ≤ T) : φ.value (P i n)+(∑ t ∈ Finset.range n,cost t) ≤ φ.value (P i 0)+∑ t ∈ Finset.range n,fee t := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hzero : n=0
      · subst n; simp
      let S := (Finset.range n).filter root
      have hs : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hstart (by omega)⟩⟩
      let t := S.max' hs
      have hts := Finset.mem_filter.mp (Finset.max'_mem S hs)
      have htn : t < n := Finset.mem_range.mp hts.1
      have htr : root t := hts.2
      have hno (j : ℕ) (hj : t < j) (hn' : j < n) : ¬root j := by
        intro hh
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn',hh⟩
        exact (not_le_of_gt hj) (Finset.le_max' S j hmem)
      let m := n-t
      have hm : t+m=n := by dsimp only [m]; omega
      have hlevel (u : ℕ) (hu : u < m) : level (t+u)=level t+u := by
        induction u with
        | zero => simp
        | succ j hj =>
          rw [← Nat.add_assoc,hrelay (t+j) (by omega) (hno _ (by omega) (by omega)),hj (by omega),Nat.add_assoc]
      have h := φ.account (fun l u => P l (t+u)) (fun u => r (t+u)) (level t) m i
        hC hd hb (fun u => hr _) (fun u => hp _) (by simpa using hroot t (by omega) htr)
        (by
          intro u hu l hl
          simpa only [← Nat.add_assoc] using hup (t+u) (by omega) l ((hlevel u hu).symm ▸ hl))
        (by
          intro u hu; rw [← hlevel u hu]; exact hcap _ (by omega))
        (by
          intro u hu hl; rw [← hlevel u hu] at hl ⊢
          simpa only [← Nat.add_assoc] using hdec (t+u) (by omega) hl)
      have hsum : (∑ u ∈ Finset.range m,cost (t+u))=(∑ u ∈ Finset.range m,if i=level t+u then b*φ.value (r (t+u))/4 else 0) :=
        Finset.sum_congr rfl (fun u hu => by dsimp only [cost]; rw [hlevel u (Finset.mem_range.mp hu)])
      have hfee : (if level t < i then φ.value ((C+d*(1+r t))*(1+5*d)^(i-level t)) else 0) ≤
          ∑ u ∈ Finset.range m,fee (t+u) := by
        have hz : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
        have hx := Finset.single_le_sum (f := fun u => fee (t+u)) (fun j _ => by
          dsimp only [fee]; split
          · apply φ.nonneg; positivity [hC,hr (t+j)]
          · exact le_rfl) hz
        simpa only [Nat.add_zero,fee,htr,true_and] using hx
      simp only [hm,Nat.add_zero] at h
      rw [← hm,Finset.sum_range_add,Finset.sum_range_add,hm,hsum]
      linarith only [h,ih t htn (by omega),hfee]
  exact claim T le_rfl

end LongTails.Proofs.SeparableLogisticMacroPartition

namespace LongTails.Proofs.SeparableLogisticTraceMoments

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticGeometricSites

variable {k : ℕ}

abbrev active {F : Model k} (x : ℕ → Node F) (t : ℕ) := (x (t+1)).p

noncomputable def load (F : Model k) (x : ℕ → Node F) (t : ℕ) :=
  mass F (x (t+1)) (active x t)/F.w (active x t).1

def root (F : Model k) (x : ℕ → Node F) (t : ℕ) := regular F.w (x t).Y (active x t)

noncomputable def extended (F : Model k) (x : ℕ → Node F) (j t : ℕ) :=
  if h : j < k+1 then potential F.π F.w (x t).Y ⟨j,h⟩ else 0

lemma mass_pos (F : Model k) (v : Node F) (i : Site k) : 0 < mass F v i :=
  mul_pos (F.positive i) (Real.sigmoid_pos _)

end LongTails.Proofs.SeparableLogisticTraceMoments

namespace LongTails.Proofs.SeparableLogisticChainMass

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticInitialCharge
open LongTails.Proofs.SeparableLogisticReverseVoltage
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticTraceMoments

variable {k : ℕ}

noncomputable def total (F : Model k) (x : ℕ → Node F) (T : ℕ) (i : Site k) :=
  ∑ t ∈ Finset.range T,mass F (x (t+1)) i

lemma totals (F : Model k) (x : ℕ → Node F) (T : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hx : (x 0).Y=start F D) (wh : 384*F.w 0 ≤ D)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (halt : ¬∃ i,eligible F.w (x T).Y i)
    : let N := ∑ i,total F x T i
      F.π 0*D/2 ≤ F.s*N ∧ F.s*N ≤ 2*(F.π 0*D) ∧
      energy F (x 0) ≤ 2*(F.π 0*D) ∧ (∑ i : Site k,F.π i.1*F.w i.1) ≤ F.π 0*D/4 := by
  let Q := total F x T
  let N := ∑ i,Q i
  let W := ∑ i : Site k,F.π i.1*F.w i.1
  let P := F.π 0*D
  have hP : 0 ≤ P := mul_nonneg (F.hp 0).le hD
  have hW : W ≤ P/4 := by
    have hh := weight_total (M := F.M) (0 : Fin (k+1)) (by linarith [F.hM]) F.π (fun j => (F.hp j).le) F.ratio
    rw [zero_tail] at hh
    change W ≤ 96*F.π 0*F.w 0 at hh
    dsimp only [P]; nlinarith only [hh,mul_le_mul_of_nonneg_left wh (F.hp 0).le]
  have hW' : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg (F.hp _).le (F.wp _).le
  have hstart : energy F (x 0)=F.b/2*W+P := by
    have hh := tail_value F D 0
    rw [zero_tail,ite_eq_left rfl] at hh
    dsimp only [energy]; rw [hx]; exact hh
  have hval : P ≤ energy F (x 0) ∧ energy F (x 0) ≤ 2*P := by
    rw [hstart]
    have h := mul_le_mul_of_nonneg_right (show F.b/2 ≤ 1 by linarith [F.small]) hW'
    constructor <;> nlinarith only [mul_nonneg (show 0 ≤ F.b/2 by linarith [F.hb]) hW',h,hW,hP]
  have hfin : 0 ≤ energy F (x T) ∧ energy F (x T) ≤ W := by
    refine ⟨?_,Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (terminal_abs F (x T) halt i)) (F.hp _).le)⟩
    have hh := (terminal_cap F.env (x T).state F.π (fun i => (F.hp i).le) (0,false)).2
    simpa only [energy,zero_tail] using hh
  obtain ⟨hv,he⟩ := conservation F x T hm
  change energy F (x 0)-energy F (x T)=F.s*N at he
  have hlo : P/2 ≤ F.s*N := by linarith only [he,hval.1,hfin.2,hW,hP]
  have hup : F.s*N ≤ 2*P := by linarith only [he,hval.2,hfin.1]
  exact ⟨hlo,hup,hval.2,hW⟩

end LongTails.Proofs.SeparableLogisticChainMass
