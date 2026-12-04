import LongTails.Proofs.SeparableLogisticEnergyBlocks

namespace LongTails.Proofs.SeparableLogisticEnergyGrid

open LongTails.Proofs.SeparableLogisticEnergyBlocks

noncomputable def cell (E : ℕ → ℝ) (z : ℝ) (t : ℕ) := ⌊E t/z^2⌋₊
noncomputable def residual (E : ℕ → ℝ) (z : ℝ) (t : ℕ) := E t-(cell E z t:ℝ)*z^2

lemma remainder {E : ℕ → ℝ} {z : ℝ} (hz : 0<z) (t : ℕ) (ht : 0≤E t) :
    0≤residual E z t ∧ residual E z t<z^2 := by
  have h := Nat.floor_le (div_nonneg ht (sq_nonneg z))
  have h' := Nat.lt_floor_add_one (E t/z^2)
  dsimp only [residual,cell]
  constructor
  · linarith only [(le_div_iff₀ (sq_pos_of_pos hz)).mp h]
  · linarith only [(div_lt_iff₀ (sq_pos_of_pos hz)).mp h']

lemma monotone (E : ℕ → ℝ) (hE : Monotone E) (z : ℝ) : Monotone (cell E z) :=
  fun _ _ h => Nat.floor_mono (div_le_div_of_nonneg_right (hE h) (sq_nonneg z))

noncomputable def left (k : ℕ → ℕ) (t : ℕ) := Nat.find (show ∃ s,k s=k t from ⟨t,rfl⟩)

lemma left_le (k : ℕ → ℕ) (t : ℕ) : left k t ≤ t := Nat.find_min' _ rfl
lemma left_eq (k : ℕ → ℕ) (t : ℕ) : k (left k t)=k t := Nat.find_spec (p:=fun s => k s=k t) _

lemma inside {k : ℕ → ℕ} (hk : Monotone k) {i t : ℕ} (hs : left k t ≤ i) (ht : i≤t) :
    k i=k t := le_antisymm (hk ht) ((left_eq k t) ▸ hk hs)

lemma starts {k : ℕ → ℕ} (hk : Monotone k) (t : ℕ) :
    left k (t+1) = if k t=k (t+1) then left k t else t+1 := by
  by_cases h : k t=k (t+1)
  · rw [ite_eq_left h]
    apply Nat.le_antisymm
    · exact Nat.find_min' _ ((left_eq k t).trans h)
    · exact Nat.find_min' _ ((left_eq k (t+1)).trans h.symm)
  · rw [ite_eq_right h]
    apply le_antisymm (left_le _ _)
    by_contra! h'
    exact h (inside hk (Nat.le_of_lt_succ h') (Nat.le_succ t))

lemma short {E : ℕ → ℝ} {z : ℝ} (hz : 0<z) (hE : ∀ t,0≤E t) (t : ℕ) :
    E t-E (left (cell E z) t)<z^2 := by
  have h := (remainder hz t (hE t)).2
  have h' := (remainder hz (left (cell E z) t) (hE _)).1
  dsimp only [residual] at h h'; rw [left_eq (cell E z) t] at h'
  linarith only [h,h']

lemma same_quarter {E : ℕ → ℝ} {z : ℝ} (hz : 0<z) (hE : Monotone E) (hn : ∀ t,0≤E t)
    {s t : ℕ} (hst : s≤t) (h : cell E (z/2) s=cell E (z/2) t) : cell E z s=cell E z t := by
  have h₁ := (remainder hz s (hn s)).1
  have h₂ := (remainder hz t (hn t)).1
  have h₃ := (remainder hz s (hn s)).2
  have h₄ := (remainder (half_pos hz) t (hn t)).2
  have h₅ := (remainder (half_pos hz) s (hn s)).1
  by_contra! hdiff
  have hlt := lt_of_le_of_ne (monotone E hE z hst) hdiff
  have ha : cell E (z/2) s < 4*(cell E z s+1) := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    apply lt_of_mul_lt_mul_right (a:=(z/2)^2) _ (sq_nonneg _)
    dsimp only [residual] at h₃ h₅
    nlinarith only [h₃,h₅]
  have hb : 4*cell E z t ≤ cell E (z/2) t := by
    by_contra! hh
    have hh' : cell E (z/2) t+1 ≤ 4*cell E z t := by omega
    have hh'' : (cell E (z/2) t:ℝ)+1 ≤ 4*(cell E z t:ℝ) := by exact_mod_cast hh'
    dsimp only [residual] at h₂ h₄
    nlinarith only [h₂,h₄,mul_le_mul_of_nonneg_right hh'' (sq_nonneg (z/2))]
  omega

noncomputable def crossed (E : ℕ → ℝ) (z : ℝ) (t : ℕ) : ℝ :=
  if cell E z t=cell E z (t+1) then 0 else 1

lemma one_cut {E a e : ℕ → ℝ} {z : ℝ} (hz : 0<z) (hE : Monotone E) (hn : ∀ t,0≤E t)
    (t : ℕ) (he : E (t+1)=E t+e t) :
    z^2*crossed E z t+residual E z (t+1) ≤
      residual E z t+(if z<a t then 2*z^2 else e t) := by
  have h' := (remainder hz (t+1) (hn _)).2
  have h₀ := (remainder hz t (hn _)).1
  by_cases high : z<a t
  · rw [ite_eq_left high]
    unfold crossed; split <;> nlinarith only [h',h₀,sq_nonneg z]
  · rw [ite_eq_right high]
    unfold crossed residual
    by_cases h : cell E z t=cell E z (t+1)
    · rw [ite_eq_left h,h,he]; ring_nf; rfl
    · rw [ite_eq_right h,he]
      have hk : cell E z t+1 ≤ cell E z (t+1) :=
        lt_of_le_of_ne (monotone E hE z (Nat.le_succ t)) h
      have hk' : (cell E z t:ℝ)+1 ≤ (cell E z (t+1):ℝ) := by exact_mod_cast hk
      nlinarith only [mul_le_mul_of_nonneg_right hk' (sq_nonneg z)]

end LongTails.Proofs.SeparableLogisticEnergyGrid
