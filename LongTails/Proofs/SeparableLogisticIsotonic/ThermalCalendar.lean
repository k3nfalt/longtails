import LongTails.Proofs.SeparableLogisticIsotonic.ThermalPartition
import Mathlib.Data.Nat.Nth

namespace LogisticRenewal.Thermal
noncomputable section

lemma spacing {v : ℕ→ℕ} (inc : StrictMono v) (i k : ℕ) : v i+k≤v (i+k) :=by
  induction k with
  | zero => simp
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (inc (Nat.lt_succ_self (i+k))))

lemma blocks (good : ℕ→Prop) [DecidablePred good] {N : ℕ} (zero : good 0) :
    ∃J : ℕ,∃u : ℕ→ℕ, u 0=0 ∧ (∀j,u j+65536≤u (j+1)) ∧ u J≤N ∧
    (∀j<J,good (u j)) ∧ Nat.count good N≤65536*(J+1) := by
  classical
  let p (i:ℕ):=good i ∨ N≤ i
  have ip : (Set.ofPred p).Infinite := (Set.Ici_infinite N).mono (fun _ hi=>Or.inr hi)
  let J:= Nat.count p N/65536
  let u:=fun j=>Nat.nth p (65536*j)
  have pN : p N:=Or.inr le_rfl
  have eq : Nat.count good N=Nat.count p N :=by
    simp only [Nat.count_eq_card_filter_range];congr 1
    apply Finset.filter_congr;intro i hi;have lt:=Finset.mem_range.mp hi;dsimp only [p];simp [lt.not_ge]
  have total : 65536*J≤Nat.count p N:=by dsimp [J];omega
  have finish : u J≤N:=by
    have h:=(Nat.nth_monotone ip) total;dsimp only [u];rwa [Nat.nth_count pN] at h
  have grow j : u j+65536≤u (j+1):=by dsimp only [u];rw [Nat.mul_succ];exact spacing (Nat.nth_strictMono ip) _ _
  refine ⟨J,u,by simp only [u,Nat.mul_zero];apply Nat.nth_zero_of_zero;exact Or.inl zero,
    grow,finish,?_,?_⟩
  · intro j jl;have h:=Nat.nth_mem_of_infinite ip (65536*j)
    change good (u j) ∨ N≤u j at h
    have mon : StrictMono u:=strictMono_nat_of_lt_succ (fun j=>by have q:=grow j;omega)
    have e:=mon jl;exact h.resolve_right (not_le.mpr (e.trans_le finish))
  · rw [eq];dsimp only [J];omega
end
end LogisticRenewal.Thermal
