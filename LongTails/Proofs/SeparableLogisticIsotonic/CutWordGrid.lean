import LongTails.Proofs.SeparableLogisticGridDuration
import LongTails.Proofs.SeparableLogisticIsotonic.PrecisionInterior

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutWordGrid

open SeparableLogisticEnergyBlocks SeparableLogisticEnergyGrid SeparableLogisticCellPrefix
open SeparableLogisticGridPacking

def Admits (U:ℝ) (w:ℕ→ℝ) := Monotone w ∧ ∀i, 0≤w i ∧ w i≤U

noncomputable def weight (b : ℝ) (s : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | k+1,i => weight b s k i + if s k ≤ i then (2:ℝ)^k/b else 0

lemma bounds {b : ℝ} (bp : 0<b) (s : ℕ → ℕ) (k : ℕ) :
    Admits ((2:ℝ)^k/b) (weight b s k) := by
  induction k with
  | zero => exact ⟨monotone_const,fun _ => ⟨le_rfl,by positivity⟩⟩
  | succ k ih =>
    have u : 0≤(2:ℝ)^k/b := by positivity
    constructor
    · intro i j ij
      change weight b s k i + _ ≤ weight b s k j + _
      apply add_le_add (ih.1 ij)
      by_cases h : s k ≤ i
      · simp only [ite_eq_left h,ite_eq_left (h.trans ij),le_refl]
      · rw [ite_eq_right h];split <;> first | exact u | exact le_rfl
    · intro i
      rw [weight,show (2:ℝ)^(k+1)/b=2*((2:ℝ)^k/b) by rw [pow_succ];ring]
      split <;> constructor <;> linarith only [(ih.2 i).1,(ih.2 i).2,u]

lemma suffix (e : ℕ → ℝ) {s T : ℕ} (st : s≤T) :
    (∑ i ∈ Finset.range T,if s ≤ i then e i else 0)=accum e T-accum e s := by
  induction T,st using Nat.le_induction with
  | base =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun i hi=>ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hi))
  | succ t st ih => rw [Finset.sum_range_succ,ite_eq_left st,ih,accum_succ];ring

lemma lin (f : ℕ → ℝ) (b : ℝ) (s : ℕ → ℕ) (k T : ℕ) (valid : ∀ j,s j≤T) :
    (∑ i ∈ Finset.range T,weight b s k i*f i)=
      ∑ j ∈ Finset.range k,(2:ℝ)^j/b*(accum f T-accum f (s j)) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    simp only [weight,add_mul,Finset.sum_add_distrib,Finset.sum_range_succ (n:=k),ih]
    congr 1
    rw [←suffix f (valid k),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp_all

lemma quadratic {b : ℝ} (bp : 0<b) (s : ℕ → ℕ) (e : ℕ → ℝ) (ep : ∀ i,0≤e i)
    (T : ℕ) (valid : ∀ j,s j≤T) (small : ∀ j,accum e T-accum e (s j)≤(b/2^j)^2) (k : ℕ) :
    (∑ i ∈ Finset.range T,(weight b s k i)^2*e i)≤3*(k:ℝ) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    let r:ℝ:=2^k/b
    have rp : 0≤r := by positivity
    have cap:=bounds bp s k
    have per (i : ℕ) : (weight b s (k+1) i)^2*e i ≤ (weight b s k i)^2*e i+
        3*r^2*(if s k ≤ i then e i else 0) := by
      rw [weight]
      split
      · change (weight b s k i+r)^2*e i ≤ _
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cap.2 i).2 rp) (ep i)]
      · simp
    have add:=(Finset.sum_le_sum (s:=Finset.range T) (fun i _=>per i))
    rw [Finset.sum_add_distrib,←Finset.mul_sum,suffix e (valid k)] at add
    have eq : r^2*(b/2^k)^2=1 := by dsimp only [r];field_simp
    have room:=mul_le_mul_of_nonneg_left (small k) (sq_nonneg r)
    rw [eq] at room
    push_cast
    linarith only [add,ih,room]

lemma dyadic (k : ℕ) : (∑ j ∈ Finset.range k,(1/(2:ℝ))^j) ≤ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,pow_succ',←Finset.mul_sum]
    linarith only [ih]


end LongTails.Proofs.SeparableLogisticIsotonic.CutWordGrid
