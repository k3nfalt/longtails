import LongTails.Proofs.Execution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.Floor.Semiring

open OracleTemplate
open scoped BigOperators

namespace LongTails.Proofs.BitBudgetCounting

universe u

structure Model (H : Type*) (Q R P : Type u) where
  ora : H → Q → R
  pt : Q → P
  cert : ℕ → H → P → Prop
  gate : ℕ → H → P → Prop
  zu : ℕ → H → H
  zv : ℕ → H → H
  iso_u : ∀ j h q, ¬cert j h (pt q) → ¬gate j h (pt q) → ora h q = ora (zu j h) q
  iso_v : ∀ j h q, ¬(j = 0 ∨ cert (j - 1) h (pt q)) → ora h q = ora (zv j h) q

section Run

variable {H : Type*} {Q R P : Type u} (M : Model H Q R P) (A : Algorithm Q R P)

def step (h : H) (s : A.State) : A.State := A.update s (M.ora h (A.query s).2)

def st (z : A.Seed) (h : H) (t : ℕ) : A.State := (step M A h)^[t] (A.initial z)

def probe (z : A.Seed) (N : ℕ) (h : H) (t : ℕ) : P :=
  if t < N then M.pt (A.query (st M A z h t)).2 else A.output (st M A z h N)

def adv (s : A.State) (rs : ℕ → R) : ℕ → A.State
  | 0 => s
  | k + 1 => A.update (adv s rs k) (rs k)

lemma st_succ (z : A.Seed) (h : H) (t : ℕ) :
    st M A z h (t + 1) = step M A h (st M A z h t) :=
  Function.iterate_succ_apply' _ _ _

lemma st_eq_of_agree (z : A.Seed) (h h' : H) :
    ∀ t, (∀ t', t' < t → M.ora h (A.query (st M A z h t')).2 =
      M.ora h' (A.query (st M A z h t')).2) → st M A z h t = st M A z h' t
  | 0, _ => rfl
  | t + 1, hag => by
    have ih := st_eq_of_agree z h h' t (fun t' ht' => hag t' (by omega))
    rw [st_succ, st_succ, step, step, hag t (by omega), ih]

lemma st_adv (z : A.Seed) (h : H) (τ : ℕ) :
    ∀ k, st M A z h (τ + k) =
      adv A (st M A z h τ) (fun i => M.ora h (A.query (st M A z h (τ + i))).2) k
  | 0 => rfl
  | k + 1 => by
    rw [← add_assoc, st_succ, st_adv z h τ k, adv, step, ← st_adv z h τ k]

lemma adv_congr (s : A.State) (rs rs' : ℕ → R) :
    ∀ k, (∀ i, i < k → rs i = rs' i) → adv A s rs k = adv A s rs' k
  | 0, _ => rfl
  | k + 1, h => by
    rw [adv, adv, adv_congr s rs rs' k (fun i hi => h i (by omega)), h k (by omega)]

def ext [Inhabited R] {n : ℕ} (rs : Fin n → R) : ℕ → R :=
  fun i => if h : i < n then rs ⟨i, h⟩ else default

def Bad1 (z : A.Seed) (N j : ℕ) (h : H) : Prop :=
  ∃ t, t ≤ N ∧ M.cert j h (probe M A z N h t) ∧
    ∀ t', t' < t → ¬M.cert j h (probe M A z N h t') ∧ ¬M.gate j h (probe M A z N h t')

def Bad2 (z : A.Seed) (N n j : ℕ) (h : H) : Prop :=
  ∃ t, t < N ∧ M.gate j h (probe M A z N h t) ∧
    ∀ t', t' + n < t → ¬(j = 0 ∨ M.cert (j - 1) h (probe M A z N h t'))

lemma probe_lt (z : A.Seed) {N : ℕ} (h : H) {t : ℕ} (ht : t < N) :
    probe M A z N h t = M.pt (A.query (st M A z h t)).2 := by
  simp only [probe, ht, ↓reduceIte]

theorem bad1_mem (z : A.Seed) (N j : ℕ) (h : H) (hb : Bad1 M A z N j h) :
    ∃ t, t ≤ N ∧ M.cert j h (probe M A z N (M.zu j h) t) := by
  obtain ⟨t, htN, hc, hpre⟩ := hb
  have hst : ∀ t', t' ≤ t → st M A z h t' = st M A z (M.zu j h) t' := by
    intro t' ht'
    apply st_eq_of_agree
    intro t'' ht''
    have h1 := hpre t'' (by omega)
    rw [probe_lt M A z h (by omega : t'' < N)] at h1
    exact M.iso_u j h _ h1.1 h1.2
  refine ⟨t, htN, ?_⟩
  have e : probe M A z N (M.zu j h) t = probe M A z N h t := by
    unfold probe
    by_cases ht : t < N
    · simp only [ht, ↓reduceIte, hst t le_rfl]
    · simp only [ht, ↓reduceIte, hst N (by omega)]
  rw [e]
  exact hc

theorem bad2_mem [Inhabited R] (z : A.Seed) (N n j : ℕ) (h : H) (hb : Bad2 M A z N n j h) :
    ∃ τ k, τ ≤ N ∧ k ≤ n ∧ ∃ rs : Fin n → R,
      M.gate j h (M.pt (A.query (adv A (st M A z (M.zv j h) τ) (ext rs) k)).2) := by
  obtain ⟨t, htN, hg, hpre⟩ := hb
  have hst : st M A z h (t - n) = st M A z (M.zv j h) (t - n) := by
    apply st_eq_of_agree
    intro t' ht'
    have h1 := hpre t' (by omega)
    rw [probe_lt M A z h (by omega : t' < N)] at h1
    exact M.iso_v j h _ h1
  refine ⟨t - n, t - (t - n), by omega, by omega,
    fun i => M.ora h (A.query (st M A z h (t - n + i))).2, ?_⟩
  rw [probe_lt M A z h htN] at hg
  have e : st M A z h t = adv A (st M A z (M.zv j h) (t - n))
      (ext fun i : Fin n => M.ora h (A.query (st M A z h (t - n + i))).2) (t - (t - n)) := by
    have h1 := st_adv M A z h (t - n) (t - (t - n))
    rw [show t - n + (t - (t - n)) = t by omega] at h1
    rw [h1, hst]
    apply adv_congr
    intro i hi
    have hin : i < n := by omega
    simp only [ext, hin, ↓reduceDIte]
  rw [← e]
  exact hg

theorem good_late (z : A.Seed) (N n T : ℕ) (h : H)
    (hgood : ∀ j, j < T → ¬Bad1 M A z N j h ∧ ¬Bad2 M A z N n j h) :
    ∀ j, j < T → ∀ t, t ≤ N → M.cert j h (probe M A z N h t) → (j + 1) * (n + 2) ≤ t := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjT t htN hc
    have hex : ∃ t, t ≤ N ∧ M.cert j h (probe M A z N h t) := ⟨t, htN, hc⟩
    have h1 : Nat.find hex ≤ t := Nat.find_min' hex ⟨htN, hc⟩
    obtain ⟨hfN, hfc⟩ := Nat.find_spec hex
    have hnb1 := (hgood j hjT).1
    have hnb2 := (hgood j hjT).2
    have hx : ∃ t', t' < Nat.find hex ∧ M.gate j h (probe M A z N h t') := by
      by_contra hcon
      push Not at hcon
      apply hnb1
      refine ⟨Nat.find hex, hfN, hfc, fun t' ht' => ⟨?_, hcon t' ht'⟩⟩
      intro hc'
      exact Nat.find_min hex ht' ⟨by omega, hc'⟩
    obtain ⟨t', ht', hg'⟩ := hx
    have hy : ∃ t'', t'' + n < t' ∧ (j = 0 ∨ M.cert (j - 1) h (probe M A z N h t'')) := by
      by_contra hcon
      push Not at hcon
      apply hnb2
      exact ⟨t', by omega, hg', fun t'' ht'' => by
        have := hcon t'' ht''
        push Not
        exact this⟩
    obtain ⟨t'', ht'', hprev⟩ := hy
    rcases hprev with h0 | hc''
    · subst h0
      simp only [zero_add, one_mul]
      omega
    · by_cases hj0 : j = 0
      · subst hj0
        simp only [zero_add, one_mul]
        omega
      · have hih := ih (j - 1) (by omega) (by omega) t'' (by omega) hc''
        have e1 : j - 1 + 1 = j := by omega
        rw [e1] at hih
        have e2 : (j + 1) * (n + 2) = j * (n + 2) + (n + 2) := by ring
        rw [e2]
        omega

end Run

section Fiber

theorem fiber_count {κ α : Type*} [Fintype κ] [Fintype α] [DecidableEq κ] (j : κ)
    (bad : (κ → α) → Prop) [DecidablePred bad] (S : (κ → α) → Finset α) (c : ℕ)
    (hS : ∀ w, (S w).card ≤ c)
    (hinv : ∀ w a, S (Function.update w j a) = S w) (hbad : ∀ w, bad w → w j ∈ S w) :
    (Finset.univ.filter bad).card * Fintype.card α ≤ c * Fintype.card (κ → α) := by
  classical
  let σ : (κ → α) × α → (κ → α) × α := fun x => (Function.update x.1 j x.2, x.1 j)
  have hσ : Function.Involutive σ := by
    intro x
    simp only [σ, Function.update_idem, Function.update_eq_self, Function.update_self]
  have key : ∑ x : (κ → α) × α, (if x.2 ∈ S x.1 then 1 else 0) =
      ∑ x : (κ → α) × α, (if (σ x).2 ∈ S (σ x).1 then 1 else 0) :=
    (Equiv.sum_comp hσ.toPerm (fun x : (κ → α) × α => if x.2 ∈ S x.1 then 1 else 0)).symm
  have hl : ∑ x : (κ → α) × α, (if x.2 ∈ S x.1 then 1 else 0) ≤ c * Fintype.card (κ → α) := by
    rw [Fintype.sum_prod_type]
    calc ∑ w : κ → α, ∑ a : α, (if a ∈ S w then 1 else 0)
        = ∑ w : κ → α, (S w).card := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ _w : κ → α, c := Finset.sum_le_sum fun w _ => hS w
      _ = c * Fintype.card (κ → α) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hr : (Finset.univ.filter bad).card * Fintype.card α ≤
      ∑ x : (κ → α) × α, (if (σ x).2 ∈ S (σ x).1 then 1 else 0) := by
    rw [Fintype.sum_prod_type]
    have e : ∀ w : κ → α, ∑ a : α, (if (σ (w, a)).2 ∈ S (σ (w, a)).1 then 1 else 0) =
        Fintype.card α * (if w j ∈ S w then 1 else 0) := by
      intro w
      simp only [σ, hinv]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    simp only [e]
    rw [← Finset.mul_sum, mul_comm]
    apply Nat.mul_le_mul_left
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun w _ => by
      by_cases hb : bad w
      · simp only [hb, hbad w hb, ↓reduceIte, le_refl]
      · simp only [hb, ↓reduceIte]; exact Nat.zero_le _
  exact (hr.trans (le_of_eq key.symm)).trans hl

theorem fiber_count_real {κ α : Type*} [Fintype κ] [Fintype α] [Nonempty α] [DecidableEq κ]
    (j : κ) (bad : (κ → α) → Prop) [DecidablePred bad] (S : (κ → α) → Finset α) (c : ℝ)
    (hc : 0 ≤ c) (hS : ∀ w, ((S w).card : ℝ) ≤ c * Fintype.card α)
    (hinv : ∀ w a, S (Function.update w j a) = S w) (hbad : ∀ w, bad w → w j ∈ S w) :
    ((Finset.univ.filter bad).card : ℝ) ≤ c * Fintype.card (κ → α) := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h0 : 0 ≤ c * Fintype.card α := mul_nonneg hc hα.le
  have h1 := fiber_count j bad S ⌊c * Fintype.card α⌋₊ (fun w => Nat.le_floor (hS w)) hinv hbad
  have h2 : ((Finset.univ.filter bad).card : ℝ) * Fintype.card α ≤
      (⌊c * Fintype.card α⌋₊ : ℝ) * Fintype.card (κ → α) := by exact_mod_cast h1
  have h3 : (⌊c * Fintype.card α⌋₊ : ℝ) * Fintype.card (κ → α) ≤
      c * Fintype.card α * Fintype.card (κ → α) :=
    mul_le_mul_of_nonneg_right (Nat.floor_le h0) (Nat.cast_nonneg _)
  have h4 : ((Finset.univ.filter bad).card : ℝ) * Fintype.card α ≤
      c * Fintype.card (κ → α) * Fintype.card α := by linarith
  exact le_of_mul_le_mul_right h4 hα

lemma card_biUnion_le_mul {β γ : Type*} [DecidableEq γ] (s : Finset β) (t : β → Finset γ)
    (c : ℝ) (h : ∀ b ∈ s, ((t b).card : ℝ) ≤ c) : ((s.biUnion t).card : ℝ) ≤ s.card * c := by
  calc ((s.biUnion t).card : ℝ) ≤ ((∑ b ∈ s, (t b).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ b ∈ s, ((t b).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _b ∈ s, c := Finset.sum_le_sum h
    _ = s.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

end Fiber

section Chernoff

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

theorem chernoff_count {κ : Type*} [Fintype κ] [DecidableEq κ] (y : κ → ℝ) (lam r : ℝ) (hl : 0 ≤ lam)
    [DecidablePred fun σ : κ → Bool => r ≤ ∑ i, sgn (σ i) * y i] :
    ((Finset.univ.filter (fun σ : κ → Bool => r ≤ ∑ i, sgn (σ i) * y i)).card : ℝ) *
        Real.exp (lam * r) ≤
      2 ^ Fintype.card κ * Real.exp (lam ^ 2 * (∑ i, y i ^ 2) / 2) := by
  have h1 : ((Finset.univ.filter (fun σ : κ → Bool => r ≤ ∑ i, sgn (σ i) * y i)).card : ℝ) *
      Real.exp (lam * r) ≤ ∑ σ : κ → Bool, Real.exp (lam * ∑ i, sgn (σ i) * y i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _σ ∈ Finset.univ.filter (fun σ : κ → Bool => r ≤ ∑ i, sgn (σ i) * y i),
          Real.exp (lam * r)
        ≤ ∑ σ ∈ Finset.univ.filter (fun σ : κ → Bool => r ≤ ∑ i, sgn (σ i) * y i),
          Real.exp (lam * ∑ i, sgn (σ i) * y i) := by
          refine Finset.sum_le_sum fun σ hσ => Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2 hl
      _ ≤ ∑ σ : κ → Bool, Real.exp (lam * ∑ i, sgn (σ i) * y i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (Real.exp_pos _).le)
  have h2 : ∑ σ : κ → Bool, Real.exp (lam * ∑ i, sgn (σ i) * y i) =
      ∏ i : κ, (Real.exp (lam * y i) + Real.exp (-(lam * y i))) := by
    have e : ∀ σ : κ → Bool, Real.exp (lam * ∑ i, sgn (σ i) * y i) =
        ∏ i, Real.exp (lam * (sgn (σ i) * y i)) := by
      intro σ
      rw [Finset.mul_sum, Real.exp_sum]
    simp only [e]
    have e2 := Finset.prod_univ_sum (fun _ : κ => (Finset.univ : Finset Bool))
      (fun (i : κ) (b : Bool) => Real.exp (lam * (sgn b * y i)))
    rw [Fintype.piFinset_univ] at e2
    rw [← e2]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, mul_neg]
  have h3 : ∏ i : κ, (Real.exp (lam * y i) + Real.exp (-(lam * y i))) ≤
      ∏ i : κ, (2 * Real.exp ((lam * y i) ^ 2 / 2)) := by
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    have := Real.cosh_le_exp_half_sq (lam * y i)
    rw [Real.cosh_eq] at this
    linarith
  have h4 : ∏ i : κ, (2 * Real.exp ((lam * y i) ^ 2 / 2)) =
      2 ^ Fintype.card κ * Real.exp (lam ^ 2 * (∑ i, y i ^ 2) / 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 2
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith [h1, h2.le, h3, h4.le]

end Chernoff

end LongTails.Proofs.BitBudgetCounting
