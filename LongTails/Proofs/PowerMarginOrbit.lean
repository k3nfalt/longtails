import LongTails.Proofs.PowerMarginPrivate

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit

variable {ι α : Type} [Fintype ι] [DecidableEq ι]

abbrev Pair (ι α : Type) := ι → α × α

def take (s : ι → Bool) (x : Pair ι α) (i : ι) : α :=
  if s i then (x i).1 else (x i).2

def turn (i : ι) (x : Pair ι α) : Pair ι α := Function.update x i (x i).swap

def turnBit (i : ι) (s : ι → Bool) := Function.update s i (!(s i))

noncomputable def avg (S : Finset ι) (f : (ι → α) → ℝ) (x : Pair ι α) :=
  𝔼 s : ι → Bool, f (fun j => if j ∈ S then take s x j else (x j).1)

noncomputable def M (f : (ι → α) → ℝ) (x : Pair ι α) := 𝔼 s : ι → Bool, f (take s x)

variable (S : Finset ι) (f g : (ι → α) → ℝ) (x : Pair ι α) (i : ι)

omit [Fintype ι] in
lemma turn_self : turn i (turn i x) = x := by
  ext j <;> by_cases h : j = i <;> simp [turn,h]

omit [Fintype ι] in
lemma turnBit_self (s : ι → Bool) : turnBit i (turnBit i s) = s := by
  ext j
  by_cases h : j = i <;> simp [turnBit,h]

omit [Fintype ι] in
lemma take_turn (s : ι → Bool) :
    take s (turn i x) = take (turnBit i s) x := by
  funext j
  by_cases h : j = i
  · subst j; cases e : s i <;> simp [take,turn,turnBit,e]
  simp [take,turn,turnBit,h]

lemma add (f g : (ι → α) → ℝ) : M (fun y => f y + g y) x = M f x + M g x := by
  simp [M,expect_add_distrib]

lemma full : avg univ f x = M f x := by simp [M,avg]

lemma invariant : M f (turn i x) = M f x := by
  unfold M
  simp_rw [take_turn]
  exact Fintype.expect_equiv (Function.Involutive.toPerm _ (turnBit_self i)) _ _ fun s => rfl

lemma step (hi : i ∉ S) :
    avg (insert i S) f x = (avg S f x + avg S f (turn i x))/2 := by
  let a (s : ι → Bool) := f (fun j => if j ∈ insert i S then take s x j else (x j).1)
  have ha : (𝔼 s, a (turnBit i s)) = 𝔼 s, a s :=
    Fintype.expect_equiv (Function.Involutive.toPerm _ (turnBit_self i)) _ _ fun s => rfl
  rw [eq_div_iff (by norm_num),mul_two]
  change (𝔼 s, a s) + (𝔼 s, a s) = _
  have hb (s : ι → Bool) :
      a s + a (turnBit i s) =
        f (fun j => if j ∈ S then take s x j else (x j).1) +
        f (fun j => if j ∈ S then take s (turn i x) j else (turn i x j).1) := by
    unfold a
    cases e : s i
    · rw [add_comm]
      congr 2 <;> funext j <;> by_cases h : j = i
      all_goals first | subst j; simp [take,hi,turn,turnBit,e] | simp [take,turn,turnBit,h]
    · congr 2 <;> funext j <;> by_cases h : j = i
      all_goals first | subst j; simp [take,hi,turn,turnBit,e] | simp [take,turn,turnBit,h]
  exact (by simpa [expect_add_distrib,avg,ha] using
    congrArg (fun v : (ι → Bool) → ℝ => 𝔼 s, v s) (funext hb))

end LongTails.Proofs.PowerMarginOrbit
