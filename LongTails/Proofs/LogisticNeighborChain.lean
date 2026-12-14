import LongTails.Proofs.SeparableLogisticLogTransport
import LongTails.Proofs.SeparableLogisticExecution

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

abbrev Site (d : ℕ) := Fin (d+1)

variable {d : ℕ}

def edge (i j : Site d) : ℝ :=
  if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

lemma edge_symm (i j : Site d) : edge i j = edge j i := by
  simp only [edge, or_comm]

@[simp] lemma edge_self (i : Site d) : edge i i = 0 := by simp [edge]

lemma edge_nonneg (i j : Site d) : 0 ≤ edge i j := by unfold edge; split <;> norm_num

structure Chain (d : ℕ) where
  h : ℝ
  B : ℝ
  D : ℝ
  s : ℝ
  c : ℝ
  π : Site d → ℝ
  μ : Site d → ℝ
  a : Site d → ℝ
  depth : 0 < d
  h_min : 1024 ≤ h
  b_min : 4096 * Real.log h ≤ B
  b_pos : 0 < B
  b_small : B ≤ D/1024
  d_eq : D = h/10^9
  s_pos : 0 < s
  s_min : 1 ≤ s*h
  s_le : s ≤ 1/64
  c_le : c ≤ 3
  c_eq : ∃ i, a i = c
  norm_lower : ∀ i, 9/10 ≤ a i
  norm_upper : ∀ i, a i ≤ c
  pos : ∀ i, 0 < π i
  sum : ∑ i, π i = 1
  first : 1/21 ≤ π 0
  last : 1/21 ≤ π (Fin.last d)
  lo : ∀ i, π i/64 ≤ μ i
  hi : ∀ i, μ i ≤ π i
  total : ∑ i, μ i ≤ 1/32
  balance : ∀ i, π i * a i = s + ∑ j, π j * edge i j
  split : ∀ i j, 0 < i.val → i.val + 1 = j.val → π j ≤ 2/3 * (π i * a i)
  cap : ∀ i, 3*D*(2/3:ℝ)^i.val + 3*B ≤ h*π i*μ i/100
  end_cap : 3*D*(2/3:ℝ)^d ≤ B
  small_end : B^2 * c ≤ (h/1000)^2 * s
  visits : 64 * D ≤ h^2 * (s*B)

namespace Chain

variable (C : Chain d)

def A (i j : Site d) : ℝ := (if i = j then C.a i else 0) - edge i j

def potential (f : Site d → ℝ) : ℝ := ∑ i, C.π i * f i

lemma h_pos : 0 < C.h := by linarith only [C.h_min]
lemma d_pos : 0 < C.D := by linarith only [C.b_pos,C.b_small]
lemma c_min : 9/10 ≤ C.c := (C.norm_lower 0).trans (C.norm_upper 0)
lemma c_pos : 0 < C.c := by linarith only [C.c_min]
lemma mu_pos (i : Site d) : 0 < C.μ i := by linarith only [C.pos i,C.lo i]
lemma mu_le (i : Site d) : C.μ i ≤ 1 :=
  (C.hi i).trans ((Finset.single_le_sum (f := C.π) (fun j _ => (C.pos j).le)
    (Finset.mem_univ i)).trans_eq C.sum)

@[simp] lemma diag (i : Site d) : C.A i i = C.a i := by simp [A]

lemma symm (i j : Site d) : C.A i j = C.A j i := by
  by_cases h : i = j
  · rw [h]
  simp only [A, ite_eq_right h, ite_eq_right (Ne.symm h), edge_symm i j]

lemma weighted (i : Site d) : ∑ j, C.π j * C.A i j = C.s := by
  simp only [A, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, C.balance, add_sub_cancel_right]

end Chain

structure Move (C : Chain d) (i : Site d) (q : ℝ) (f f' : Site d → ℝ) : Prop where
  update : ∀ j, f' j = f j - C.A i j * q
  coeff : q = C.h * C.μ i / C.c * Real.sigmoid (-(f' i))
  lower : C.B/32 ≤ q
  upper : i = Fin.last d → q ≤ 100*C.B
  score : 1 < f' i ∧ f' i < Real.log C.h
  quiet : ∀ j, j ≠ i → C.B/32 ≤ f' j
  before : C.B/8 ≤ f i ∧ f i ≤ C.h*C.μ i/100

structure Path (C : Chain d) where
  J : ℕ
  f : ℕ → Site d → ℝ
  i : ℕ → Site d
  q : ℕ → ℝ
  start : ∀ j, f 0 j = if j = 0 then C.D else C.B/2
  finish : ∀ j, f J j < C.B
  pos : ∀ t, t ≤ J → ∀ j, 0 < f t j
  bound : ∀ t, t ≤ J → C.potential (f t) ≤ 2*C.D
  step : ∀ t, t < J → Move C (i t) (q t) (f t) (f (t+1))
  length : (J:ℝ) ≤ C.h^2

end LongTails.Proofs.LogisticNeighbor
