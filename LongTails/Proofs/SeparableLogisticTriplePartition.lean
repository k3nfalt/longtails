import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticTriplePartition

def Run {ι : Type*} (label : ℕ→Option ι) (s k : ℕ) (i : ι) :=
  ∀ j<k,label (s+j)=some i

lemma length {ι : Type*} (label : ℕ→Option ι) (cost : ℕ→ℝ) (T : ℕ) {A U : ℝ}
    (az : 0≤A) (non : 0≤U)
    (single : ∀ s<T,label s=none → 1≤A*(cost (s+1)-cost s))
    (complete : ∀ s k i,0<k → s+k<T → Run label s k i → label (s+k)≠some i →
      (k+1:ℕ) ≤ A*(cost (s+k+1)-cost s))
    (suffix : ∀ s k i,s+k=T → Run label s k i → (k:ℝ)≤U) (mono : Monotone cost) :
    ∀ s n,s+n=T → (n:ℝ)≤A*(cost T-cost s)+U := by
  classical
  intro s n range
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases ne : n=0
    · subst n;simp_all
    cases q : label s with
    | none =>
      have next := ih (n-1) (by omega) (s+1) (by omega)
      have step := single s (by omega) q
      have eq : (n:ℝ)=((n-1:ℕ):ℝ)+1 := by exact_mod_cast (show n=n-1+1 by omega)
      linarith only [next,step,eq]
    | some i =>
      by_cases stop : ∃ j,j<n ∧ label (s+j)≠some i
      · let k := Nat.find stop
        obtain ⟨kn,endRun⟩ := Nat.find_spec stop
        have run : Run label s k i := by
          intro j hj
          by_contra h
          exact (Nat.find_min stop hj) ⟨by omega,h⟩
        have kp : 0<k := by
          change label (s+k)≠some i at endRun
          by_contra! hk
          have k0 : k=0 := by omega
          simp only [k0,Nat.add_zero,q,ne_self_iff_false] at endRun
        change k<n at kn
        have payment := complete s k i kp (by omega) run endRun
        have next := ih (n-(k+1)) (by omega) (s+k+1) (by omega)
        have eq : (n:ℝ)=((n-(k+1):ℕ):ℝ)+((k+1:ℕ):ℝ) := by
          exact_mod_cast (show n=n-(k+1)+(k+1) by omega)
        linarith only [next,payment,eq]
      · have run : Run label s n i := by
          intro j hj;by_contra h;exact stop ⟨j,hj,h⟩
        have paid := suffix s n i range run
        exact paid.trans (le_add_of_nonneg_left (mul_nonneg az (sub_nonneg.mpr (mono (by omega)))))

end LongTails.Proofs.SeparableLogisticTriplePartition
