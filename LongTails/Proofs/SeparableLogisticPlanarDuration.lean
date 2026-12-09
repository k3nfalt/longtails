import LongTails.Proofs.SeparableLogisticPlanarAlternation

namespace LongTails.Proofs.SeparableLogisticPlanarDuration

open LongTails.Proofs.SeparableLogisticPlanarStrips
open LongTails.Proofs.SeparableLogisticPlanarWarmup
open LongTails.Proofs.SeparableLogisticPlanarPath
open LongTails.Proofs.SeparableLogisticPlanarShooting
open LongTails.Proofs.SeparableLogisticPlanarBurn
open LongTails.Proofs.SeparableLogisticPlanarAlternation
open Set

lemma start {B G v d ε : ℝ} (hd : 0 < d) (hd' : d ≤ 1/200) (hB : 0 < B) (hG : 0 ≤ G)
    (he : Real.exp (-(B*(d/32))) ≤ d/100) (hv : 99/100 ≤ v) (hv' : v ≤ 1)
    (hε : ε ≤ d/10) (k : ℕ) (hk : d ≤ (k+1:ℕ)*G)
    (hsmall : 2*(7+3*(k:ℝ))*G ≤ 1/256) :
    let t := 7+3*k
    span (strip B G v d t false) (fun r =>
      r ∈ Icc (57/100) (63/100) ∧ failed B G v ε t r ∧ d ≤ (path B G v r t).1 ∧
      (path B G v r t).1 ≤ 2*(7+3*(k:ℝ))*G) := by
  let t := 4+3*k
  have ht : 7+3*k=t+3 := by dsimp [t]; omega
  dsimp only; rw [ht]
  have htime : 2*((t:ℝ)+3)*G ≤ 1/256 := by dsimp [t]; push_cast; linarith only [hsmall]
  have hε' : ε ≤ 1/4 := by linarith
  have htail : Real.exp (-(B*(1/512))) ≤ d/100 :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [hd'] : d/32 ≤ 1/512) hB.le))).trans he
  have he' : Real.exp (-(B*(1/512))) ≤ 1/4096 := htail.trans (by linarith)
  have h := burn hB.le he' hG hv hv' hε' k (by nlinarith only [hsmall,hG])
  let good := fun r => r ∈ Icc (57/100) (63/100) ∧ failed B G v ε t r ∧ k*G ≤ (path B G v r t).1
  change span (band B G v t) good at h
  have blk (r : ℝ) (hr : good r) (hw : band B G v t r ∈ Icc 0 1) :=
    block hB.le he' hG hr.1.1 hr.1.2 hv hv' hε' t htime hr.2.1 hw
  have lo (r : ℝ) (hr : good r) (hw : band B G v t r ∈ Icc 0 1) : d ≤ (path B G v r (t+3)).1 := by
    have hh := (blk r hr hw).2.1
    push_cast at hk
    nlinarith only [hk,hh,hr.2.2]
  have up (r : ℝ) : (path B G v r (t+3)).1 ≤ 2*(7+3*(k:ℝ))*G := by
    rw [← ht]
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using (axial_bounds (B:=B) (v:=v) (r:=r) hG (7+3*k)).2
  apply transfer h (continuous_strip hd _ _ _ _ _)
  · intro r hr hw
    exact ⟨hr.1,(blk r hr hw).1,lo r hr hw,up r⟩
  · right
    intro r hr
    let A := (path B G v r (t+3)).1
    let y := (path B G v r (t+3)).2
    have hA : A ≤ 1/256 := (up r).trans hsmall
    constructor
    · intro hz
      have hw : band B G v t r ∈ Icc 0 1 := by rw [hz]; constructor <;> norm_num
      have hy : 1/32 ≤ y := (blk r hr hw).2.2.1 hz
      apply (strip_cases (plus:=false) hd (lo r hr hw)).2.2.2.2.mpr
      change 8*A ≤ q B (A-r*y)
      have hs : A-r*y ≤ -(1/512) := by nlinarith only [hA,mul_le_mul hr.1.1 hy (by norm_num) (by linarith only [hr.1.1])]
      exact (by linarith only [hA,hd'] : 8*A ≤ 1-d/100).trans ((separated hB.le htail).2 hs)
    · intro hz
      have hw : band B G v t r ∈ Icc 0 1 := by rw [hz]; constructor <;> norm_num
      have hy : y ≤ -(1/32) := (blk r hr hw).2.2.2 hz
      apply (strip_cases (plus:=false) hd (lo r hr hw)).2.2.2.1.mpr
      change q B (A-r*y) ≤ A/10
      have hA' : d ≤ A := lo r hr hw
      have hs : 1/512 ≤ A-r*y := by
        nlinarith only [hd,hA',mul_le_mul hr.1.1 (show 1/32 ≤ -y by linarith) (by norm_num) (by linarith only [hr.1.1])]
      exact ((separated hB.le htail).1 hs).trans (by linarith)

lemma iterate {B G v d ε C : ℝ} (hd : 0 < d) (hB : 0 < B) (hG : 0 ≤ G) (hG' : G ≤ 1/100)
    (he : Real.exp (-(B*(d/32))) ≤ d/100) (hv : 99/100 ≤ v) (hv' : v ≤ 1)
    (hε : ε ≤ d/10) (t : ℕ) (hC : 0 ≤ C)
    (hstart : span (strip B G v d t false) (fun r => r ∈ Icc (57/100) (63/100) ∧
      failed B G v ε t r ∧ d ≤ (path B G v r t).1 ∧ (path B G v r t).1 ≤ C))
    (J : ℕ) (hroom : (1+9*G)^J*C ≤ 1/200) :
    ∃ r ∈ Icc (57/100:ℝ) (63/100),failed B G v ε (t+J) r := by
  let flip : ℕ → Bool := Nat.rec false (fun _ b => !b)
  let ok := fun j r => r ∈ Icc (57/100:ℝ) (63/100) ∧ failed B G v ε (t+j) r ∧
    d ≤ (path B G v r (t+j)).1 ∧ (path B G v r (t+j)).1 ≤ (1+9*G)^j*C
  have all (j : ℕ) (hj : j ≤ J) : span (strip B G v d (t+j) (flip j)) (ok j) := by
    induction j with
    | zero =>
      rw [show flip 0=false from rfl]
      simpa only [ok,Nat.add_zero,pow_zero,one_mul] using hstart
    | succ j ih =>
      have prev := ih (by omega)
      have hstep (r : ℝ) (hr : ok j r) (hw : strip B G v d (t+j) (flip j) r ∈ Icc 0 1) :=
        swap hd hB hG hG' hr.1.1 hr.1.2 hv hv' he (t+j) (flip j) hr.2.2.1
          (hr.2.2.2.trans ((mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 1+9*G) (by omega : j ≤ J)) hC).trans hroom)) hw
      apply transfer prev (continuous_strip hd _ _ _ _ _)
      · intro r hr hw
        obtain ⟨ha,hot',_⟩ := hstep r hr hw
        refine ⟨hr.1,?_,hr.2.2.1.trans (axial hG (t+j)).1,?_⟩
        · intro i hi
          by_cases h : i<t+j
          · exact hr.2.1 i h
          have hh : i=t+j := by omega
          subst i
          have hhot : ε ≤ hot B G v (t+j) r (flip j) :=
            hε.trans ((div_le_div_of_nonneg_right hr.2.2.1 (by norm_num)).trans hot')
          cases hflip : flip j <;> simp only [hot,hflip,Bool.false_eq_true,↓reduceIte] at hhot
          · exact hhot.trans (le_max_right _ _)
          · exact hhot.trans (le_max_left _ _)
        · rw [pow_succ]
          apply ha.trans
          nlinarith only [mul_le_mul_of_nonneg_left hr.2.2.2 (by linarith : 0 ≤ 1+9*G)]
      · left
        intro r hr
        constructor <;> intro hz
        · have hw : strip B G v d (t+j) (flip j) r ∈ Icc 0 1 := by rw [hz]; constructor <;> norm_num
          exact (hstep r hr hw).2.2.1 hz
        · have hw : strip B G v d (t+j) (flip j) r ∈ Icc 0 1 := by rw [hz]; constructor <;> norm_num
          exact (hstep r hr hw).2.2.2 hz
  obtain ⟨a,b,hab,_,hvals⟩ := all J le_rfl
  have h := (hvals a (left_mem_Icc.mpr hab)).1
  exact ⟨a,h.1,h.2.1⟩

end LongTails.Proofs.SeparableLogisticPlanarDuration
