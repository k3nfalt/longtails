import LongTails.Proofs.EscapeChainHiding

namespace LongTails.Proofs.CurvatureBits

open scoped BigOperators
open Classical

variable {K M m : ℕ}

abbrev Labels (K M : ℕ) := Fin K → Fin M

noncomputable def count (on : ℕ → Prop) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range t, if on i then 1 else 0

lemma count_succ (on : ℕ → Prop) (t : ℕ) :
    count on (t + 1) = count on t + if on t then 1 else 0 := by
  unfold count
  rw [Finset.sum_range_succ]

lemma count_mono (on : ℕ → Prop) : Monotone (count on) :=
  monotone_nat_of_le_succ fun t => by rw [count_succ]; omega

lemma unique_coin {on : ℕ → Prop} {t s : ℕ} (ht : on t) (hs : on s)
    (h : count on t = count on s) : t = s := by
  rcases lt_trichotomy t s with hts | he | hst
  · have := count_mono on (Nat.succ_le_of_lt hts)
    rw [count_succ, ite_eq_left ht] at this
    omega
  · exact he
  · have := count_mono on (Nat.succ_le_of_lt hst)
    rw [count_succ, ite_eq_left hs] at this
    omega

noncomputable def code (m l : ℕ) (on : ℕ → Prop) (bit : ℕ → Fin M → Bool)
    (a : Fin M) (i : Fin m) : Bool :=
  decide (∃ t, on t ∧ count on t = l * m + i.val ∧ bit t a = true)

lemma same_bit {on : ℕ → Prop} {bit : ℕ → Fin M → Bool} {a b : Fin M} {t l : ℕ}
    (he : code m l on bit a = code m l on bit b) (ht : on t)
    (hl : l * m ≤ count on t) (hu : count on t < (l + 1) * m) : bit t a = bit t b := by
  rw [Nat.add_mul, one_mul] at hu
  let i : Fin m := ⟨count on t - l * m, by omega⟩
  have hi : count on t = l * m + i.val := by dsimp [i]; omega
  have key (c : Fin M) : code m l on bit c i = bit t c := by
    apply Bool.eq_iff_iff.mpr
    rw [code, decide_eq_true_eq]
    constructor
    · rintro ⟨s, hs, h, hbit⟩
      rwa [unique_coin hs ht (h.trans hi.symm)] at hbit
    · exact fun h => ⟨t, ht, hi, h⟩
  rw [← key a, ← key b, he]

variable {S : Type*}

def Safe (m : ℕ) (on : ℕ → Prop) (state : Labels K M → ℕ → S)
    (hit : ℕ → S → Fin K → Fin M → Prop) (θ : Labels K M) (t : ℕ) : Prop :=
  ∀ l : Fin K, count on t < (l.val + 1) * m → ¬ hit t (state θ t) l (θ l)

def First (m : ℕ) (on : ℕ → Prop) (state : Labels K M → ℕ → S)
    (hit : ℕ → S → Fin K → Fin M → Prop) (t : ℕ) (l : Fin K) (θ : Labels K M) : Prop :=
  (∀ s < t, Safe m on state hit θ s) ∧
    count on t < (l.val + 1) * m ∧ hit t (state θ t) l (θ l)

structure Process (m : ℕ) (on : ℕ → Prop) (bit : ℕ → Fin M → Bool)
    (state : Labels K M → ℕ → S) (hit : ℕ → S → Fin K → Fin M → Prop) : Prop where
  initial : ∀ θ θ', state θ 0 = state θ' 0
  step : ∀ (θ θ' : Labels K M) (l : Fin K) (t : ℕ),
    (∀ i, i ≠ l → θ i = θ' i) →
    Safe m on state hit θ t → Safe m on state hit θ' t →
    count on t < (l.val + 1) * m →
    (on t → l.val * m ≤ count on t → bit t (θ l) = bit t (θ' l)) →
    state θ t = state θ' t → state θ (t + 1) = state θ' (t + 1)

variable {on : ℕ → Prop} {bit : ℕ → Fin M → Bool} {state : Labels K M → ℕ → S}
  {hit : ℕ → S → Fin K → Fin M → Prop}

lemma Process.agree (h : Process m on bit state hit) {t : ℕ} {l : Fin K} {θ θ' : Labels K M}
    (hd : ∀ i, i ≠ l → θ i = θ' i)
    (hc : code m l.val on bit (θ l) = code m l.val on bit (θ' l))
    (ha : First m on state hit t l θ) (hb : First m on state hit t l θ') :
    state θ t = state θ' t := by
  suffices ∀ s ≤ t, state θ s = state θ' s from this t le_rfl
  intro s
  induction s with
  | zero => exact fun _ => h.initial θ θ'
  | succ s ih =>
    intro hs
    have hu := lt_of_le_of_lt (count_mono on (show s ≤ t by omega)) ha.2.1
    exact h.step θ θ' l s hd (ha.1 s hs) (hb.1 s hs) hu
      (fun hon hl => same_bit hc hon hl hu) (ih (by omega))

noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num

lemma Process.fiber (h : Process m on bit state hit) {C : ℝ}
    (hc : ∀ t x l, ∑ a, ind (hit t x l a) ≤ C) (t : ℕ) (l : Fin K) (θ : Labels K M) :
    ∑ a : Fin M, ind (First m on state hit t l (Function.update θ l a)) ≤ 2 ^ m * C := by
  let P := fun a => First m on state hit t l (Function.update θ l a)
  let Z := code m l.val on bit
  have one (z : Fin m → Bool) : ∑ a : Fin M, ind (P a ∧ Z a = z) ≤ C := by
    by_cases hex : ∃ b, P b ∧ Z b = z
    · obtain ⟨b, hb, hzb⟩ := hex
      refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hc t (state (Function.update θ l b) t) l)
      by_cases hp : P a ∧ Z a = z
      · have he := h.agree (θ := Function.update θ l a) (θ' := Function.update θ l b)
          (l := l) (t := t) (fun i hi => by simp [hi])
          (by simpa only [Function.update_self] using hp.2.trans hzb.symm) hp.1 hb
        have hh := hp.1.2.2
        rw [he, Function.update_self] at hh
        simp [ind, hp, hh]
      · rw [ind, ite_eq_right hp]
        exact ind_nonneg _
    · push Not at hex
      have hC := (Finset.sum_nonneg fun a _ => ind_nonneg _).trans (hc t (state θ t) l)
      refine le_trans (le_of_eq (Finset.sum_eq_zero fun a _ => ?_)) hC
      exact ite_eq_right (fun hp => hex a hp.1 hp.2)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun z _ => one z)
  rw [Finset.sum_comm] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hs
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) hs
  have hs' := Finset.single_le_sum (f := fun z => ind (P a ∧ Z a = z))
    (fun _ _ => ind_nonneg _) (Finset.mem_univ (Z a))
  simpa only [and_true] using hs'

lemma Process.total (h : Process m on bit state hit) {C : ℝ}
    (hc : ∀ t x l, ∑ a, ind (hit t x l a) ≤ C) (N : ℕ) (win : Labels K M → Prop)
    (hw : ∀ θ, win θ → ∃ t ≤ N, ¬ Safe m on state hit θ t) :
    (M : ℝ) * (∑ θ, ind (win θ)) ≤
      (N + 1 : ℝ) * K * (Fintype.card (Labels K M) * (2 ^ m * C)) := by
  let F := fun t l θ => ind (First m on state hit t l θ)
  have bound (t : ℕ) (l : Fin K) :
      (M : ℝ) * ∑ θ, F t l θ ≤ Fintype.card (Labels K M) * (2 ^ m * C) := by
    have H := Finset.sum_le_sum (s := Finset.univ) (fun θ _ => h.fiber hc t l θ)
    rw [EscapeChainHiding.sum_update l (F t l), Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at H
    exact H
  have cover (θ : Labels K M) :
      ind (win θ) ≤ ∑ t ∈ Finset.range (N + 1), ∑ l, F t l θ := by
    have nn (t : ℕ) (l : Fin K) : 0 ≤ F t l θ := ind_nonneg _
    by_cases hw' : win θ
    · obtain ⟨t, ht, hb⟩ := hw θ hw'
      have hex : ∃ i, ¬ Safe m on state hit θ i := ⟨t, hb⟩
      let i := Nat.find hex
      have hi : i ≤ t := Nat.find_min' hex hb
      have hbad : ¬ Safe m on state hit θ i := Nat.find_spec hex
      unfold Safe at hbad
      push Not at hbad
      obtain ⟨l, hl, hl'⟩ := hbad
      have hf : First m on state hit i l θ :=
        ⟨fun s hs => not_not.mp (Nat.find_min hex hs), hl, hl'⟩
      calc
        _ = F i l θ := by simp [F, ind, hw', hf]
        _ ≤ ∑ j, F i j θ := Finset.single_le_sum (fun j _ => nn i j) (Finset.mem_univ l)
        _ ≤ _ := Finset.single_le_sum (f := fun s => ∑ j, F s j θ)
          (fun s _ => Finset.sum_nonneg (fun j _ => nn s j))
          (Finset.mem_range.mpr (by omega : i < N + 1))
    · rw [ind, ite_eq_right hw']
      exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun l _ => nn t l
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun θ _ => cover θ))
    (Nat.cast_nonneg _)) ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  have outer := Finset.sum_le_sum (s := Finset.range (N + 1)) (fun t _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun l _ => bound t l))
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc] at outer ⊢
  refine le_trans (Finset.sum_le_sum fun t _ => ?_) outer
  rw [Finset.sum_comm, Finset.mul_sum]

end LongTails.Proofs.CurvatureBits
