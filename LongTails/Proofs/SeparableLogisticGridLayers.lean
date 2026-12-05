import LongTails.Proofs.SeparableLogisticGridTransfer

namespace LongTails.Proofs.SeparableLogisticGridLayers

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticEnergyGrid
open LongTails.Proofs.SeparableLogisticCellPrefix
open LongTails.Proofs.SeparableLogisticCellWeights
open LongTails.Proofs.SeparableLogisticGridPacking
open LongTails.Proofs.SeparableLogisticGridTransfer

noncomputable def level (b : ℝ) (j : ℕ) := b/2^j

lemma level_add (b : ℝ) (m n : ℕ) : level b (m+n)=level b m/2^n := by
  simp only [level,pow_add,div_div]

lemma coarser {E : ℕ → ℝ} {b : ℝ} (hb : 0<b) (hm : Monotone E) (hn : ∀ t,0≤E t)
    {s t : ℕ} (hst : s≤t) {j i : ℕ} (hj : i≤j)
    (h : cell E (level b j) s=cell E (level b j) t) : cell E (level b i) s=cell E (level b i) t := by
  induction j with
  | zero => simpa [Nat.eq_zero_of_le_zero hj] using h
  | succ j ih =>
    rcases eq_or_lt_of_le hj with rfl|hij
    · exact h
    · apply ih (by omega)
      rw [level_add,pow_one] at h
      exact same_quarter (by dsimp [level]; positivity) hm hn hst h

noncomputable def tag (E : ℕ → ℝ) (b : ℝ) (d : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | i+1 => cell E (level b (2*d*i)/2^(d-1))

noncomputable def spent (a E : ℕ → ℝ) (b : ℝ) (d i t : ℕ) :=
  ∑ j ∈ Finset.range i,load a E (level b (2*d*j)) d t

noncomputable def density (a E : ℕ → ℝ) (b : ℝ) (d i t : ℕ) :=
  Real.exp (-(16384/(d:ℝ)^2)*spent a E b d i t)

lemma spent_le (a E : ℕ → ℝ) (ha : ∀ t,0≤a t) {b : ℝ} (hb : 0<b) (d i t : ℕ) :
    spent a E b d i t ≤ load a E b (2*d*i) t := by
  induction i with
  | zero => simp [spent,load]
  | succ i ih =>
    rw [Nat.mul_succ,add_load,spent,Finset.sum_range_succ]
    apply add_le_add ih
    change load a E (level b (2*d*i)) d t ≤ load a E (level b (2*d*i)) (2*d) t
    rw [two_mul,add_load]
    exact le_add_of_nonneg_right (load_nonneg a E ha (by dsimp [level]; positivity) _ _)

lemma density_succ (a E : ℕ → ℝ) (b : ℝ) (d i t : ℕ) :
    density a E b d (i+1) t=density a E b d i t*Real.exp (-(16384/(d:ℝ)^2)*load a E (level b (2*d*i)) d t) := by
  simp only [density,spent,Finset.sum_range_succ,mul_add,Real.exp_add]

lemma density_falls (a E : ℕ → ℝ) (ha : ∀ t,0≤a t) {b : ℝ} (hb : 0<b)
    (hm : Monotone E) (hn : ∀ t,0≤E t) (d i t : ℕ) (h : tag E b d i t=tag E b d i (t+1)) :
    density a E b d i (t+1)≤density a E b d i t := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
  cases i with
  | zero => simp [spent]
  | succ i =>
    apply Finset.sum_le_sum; intro j hj
    apply Finset.sum_le_sum; intro k hk
    have hj' : j ≤ i := by simpa using Finset.mem_range.mp hj
    have hk' : k≤d-1 := by have := Finset.mem_range.mp hk; omega
    have hi : 2*d*j+k ≤ 2*d*i+(d-1) := Nat.add_le_add (Nat.mul_le_mul_left _ hj') hk'
    change cell E (level b (2*d*i)/2^(d-1)) t=cell E (level b (2*d*i)/2^(d-1)) (t+1) at h
    rw [← level_add] at h
    have hc := coarser hb hm hn (Nat.le_succ t) hi h
    rw [level_add] at hc
    exact before_le ha (by dsimp [level]; positivity) (Nat.le_succ t) hc

noncomputable def resource (a E : ℕ → ℝ) (b : ℝ) (d i T : ℕ) :=
  accum (fun t => density a E b d i t*cost a (level b (2*d*i)) (tag E b d i) t) T

lemma shrink (a E : ℕ → ℝ) {b K : ℝ} (ha : ∀ t,0≤a t) (hb : 0<b) (hK : 0≤K)
    (hm : Monotone E) (hn : ∀ t,0≤E t) (hs : ∀ t,E (t+1)=E t+(3*(a t)^2+K*a t))
    {d : ℕ} (hd : 64≤d) (i T : ℕ) (hcut : 2^d*K≤level b (2*d*i)) :
    resource a E b d (i+1) T ≤ resource a E b d i T/2 := by
  have h := transfer a E (density a E b d i) (tag E b d i)
    (by cases i <;> first | exact monotone_const | exact monotone E hm _)
    (fun _ => Real.exp_pos _ |>.le) (density_falls a E ha hb hm hn d i) ha
    (by dsimp [level]; positivity) hK hm hn hs hd hcut T
  change accum (fun t => density a E b d (i+1) t*cost a (level b (2*d*(i+1))) (tag E b d (i+1)) t) T ≤ _
  rw [Nat.mul_succ,level_add,show (2:ℝ)^(2*d)=(2^d)^2 by rw [Nat.mul_comm 2 d,pow_mul]]
  simp_rw [density_succ]
  exact h

end LongTails.Proofs.SeparableLogisticGridLayers
