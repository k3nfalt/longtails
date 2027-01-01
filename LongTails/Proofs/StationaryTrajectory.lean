import LongTails.Proofs.StationaryCertificate

namespace LongTails.Proofs.StationaryReadout

open LongTails.Setups.DeterministicStationarity3D LongTails.Algorithms.StationaryReadout
open OracleTemplate

noncomputable section

def correct (p : Params) (f : Point → ℝ) (n : ℕ) : State → Prop
  | .start x => n = 0 ∧ x = p.x0
  | .done x => ‖gradient f x‖ ≤ p.ε
  | .last a =>
    a = sample f a.x ∧ p.ε < ‖a.g‖ ∧
    ((n : ℝ) - 1) * (100955 / 100000) * p.ε ^ 2 ≤ f p.x0 - a.v
  | .half a b =>
    a = sample f a.x ∧ b = sample f b.x ∧ b.x = advance a ∧
    p.ε < ‖a.g‖ ∧ p.ε < ‖b.g‖ ∧ p.ε ^ 2 < score b a (61/100) (43/100) ∧ 0 ≤ slack a b ∧
    ((n : ℝ) - 2) * (100955 / 100000) * p.ε ^ 2 ≤ f p.x0 - a.v

variable {p : Params} {f : Point → ℝ}

def transition (p : Params) (f : Point → ℝ) (s : State) :=
  update p.ε s (f (query s), gradient f (query s))

lemma correct_transition (hp : 0 < p.ε) (hf : Admissible p.x0 f) {n : ℕ} {s : State}
    (hs : correct p f n s) : correct p f (n+1) (transition p f s) := by
  cases s with
  | done x => exact hs
  | start x =>
    obtain ⟨rfl,rfl⟩ := hs
    change correct p f (0 + 1) (if ‖gradient f p.x0‖ ≤ p.ε then State.done p.x0
      else State.last (sample f p.x0))
    by_cases h : ‖gradient f p.x0‖ ≤ p.ε
    · rw [ite_eq_left h]
      exact h
    · rw [ite_eq_right h]
      exact ⟨rfl, lt_of_not_ge h, by norm_num [sample]⟩
  | last a =>
    obtain ⟨ha,hg,hd⟩ := hs
    let x := advance a
    let b := sample f x
    change correct p f (n+1) (if ‖b.g‖ ≤ p.ε then State.done x else
      if score b a (61/100) (43/100) ≤ p.ε ^ 2 then State.done (candidate b a (61/100)) else
      State.half a b)
    split
    · assumption
    · rename_i h
      split
      · rename_i htest
        rw [ha] at htest ⊢
        exact le_of_sq_le_sq ((certified (q := 61/100) (r := 43/100) hf x a.x
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans htest) hp.le
      · rename_i hn
        have hc := lt_of_not_ge hn
        have ht := lt_of_not_ge h
        have hs' : 0 ≤ slack a b := by
          rw [ha]
          exact consistent hf a.x x
        refine ⟨ha,rfl,rfl,hg,ht,hc,hs',?_⟩
        push_cast
        linarith
  | half w a =>
    obtain ⟨hw,ha,ha',hwg,hg,hwa,hsl,hd⟩ := hs
    let x := extend w a
    let b := sample f x
    change correct p f (n+1) (if ‖b.g‖ ≤ p.ε then State.done x else
      if score b a (61/100) (43/100) ≤ p.ε ^ 2 then State.done (candidate b a (61/100)) else
      State.last b)
    split
    · assumption
    · rename_i h
      split
      · rename_i htest
        rw [ha] at htest ⊢
        exact le_of_sq_le_sq ((certified (q := 61/100) (r := 43/100) hf x a.x
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans htest) hp.le
      · rename_i hn
        have hc := lt_of_not_ge hn
        have ht := lt_of_not_ge h
        have hs' : 0 ≤ slack a b := by
          rw [ha]
          exact consistent hf a.x x
        have hw' : 0 ≤ slack w b := by
          rw [hw]
          exact consistent hf w.x x
        have hdrop := block_drop w a b ha' rfl
          (pow_lt_pow_left₀ hwg hp.le (by decide : 2 ≠ 0))
          (pow_lt_pow_left₀ hg hp.le (by decide : 2 ≠ 0))
          (pow_lt_pow_left₀ ht hp.le (by decide : 2 ≠ 0)) hwa hc hsl hs' hw'
        refine ⟨rfl, ht, ?_⟩
        push_cast
        linarith

lemma accuracy (hp : 0 < p.ε) (hf : Admissible p.x0 f) (n : ℕ)
    (hn : 1 ≤ ((n : ℝ) * (100955 / 100000) + 259 / 1000) * p.ε ^ 2) :
    ‖gradient f (finish ((transition p f)^[n] (.start p.x0)))‖ ≤ p.ε := by
  have inv (i : ℕ) : correct p f i ((transition p f)^[i] (.start p.x0)) := by
    induction i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact correct_transition hp hf ih
  have hs := inv n
  cases he : (transition p f)^[n] (.start p.x0) with
  | start x =>
    rw [he] at hs
    obtain ⟨rfl,rfl⟩ := hs
    have hu := floor_bound hf p.x0
    simp only [sample, Reading.low] at hu
    norm_num at hn
    apply le_of_sq_le_sq _ hp.le
    change ‖gradient f p.x0‖ ^ 2 ≤ _
    linarith
  | done x =>
    rw [he] at hs
    exact hs
  | last a =>
    rw [he] at hs
    obtain ⟨ha,hg,hd⟩ := hs
    by_contra! h
    change p.ε < ‖gradient f (a.x - (15/13:ℝ) • a.g)‖ at h
    have hav : a.v = f a.x := congrArg Reading.v ha
    have hag : a.g = gradient f a.x := congrArg Reading.g ha
    rw [hav] at hd
    rw [hag] at h hg
    have hl := final_drop hf a.x (pow_lt_pow_left₀ hg hp.le (by decide : 2 ≠ 0))
      (pow_lt_pow_left₀ h hp.le (by decide : 2 ≠ 0))
    linarith [sq_nonneg p.ε]
  | half w a =>
    rw [he] at hs
    obtain ⟨hw,ha,ha',hwg,hg,hwa,hsl,hd⟩ := hs
    have hdrop := pair_drop w a ha' (pow_lt_pow_left₀ hwg hp.le (by decide : 2 ≠ 0))
      (pow_lt_pow_left₀ hg hp.le (by decide : 2 ≠ 0)) hwa hsl
    by_contra! h
    change p.ε < ‖gradient f (a.x - (15/13:ℝ) • a.g)‖ at h
    have hav : a.v = f a.x := congrArg Reading.v ha
    have hag : a.g = gradient f a.x := congrArg Reading.g ha
    rw [hav] at hdrop
    rw [hag] at h hg
    have hl := final_drop hf a.x (pow_lt_pow_left₀ hg hp.le (by decide : 2 ≠ 0))
      (pow_lt_pow_left₀ h hp.le (by decide : 2 ≠ 0))
    linarith [sq_nonneg p.ε]

end

end LongTails.Proofs.StationaryReadout
