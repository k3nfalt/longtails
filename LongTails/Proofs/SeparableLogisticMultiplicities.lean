import LongTails.Proofs.SeparableLogisticRareGeometry

open LongTails.Proofs.SeparableLogisticRareGeometry

namespace LongTails.Proofs.SeparableLogisticMultiplicities

lemma choose_counts (n : ℕ) {ε L : ℝ} (hn : 5 ≤ n) (hε : 0 < ε) (hL : 1 ≤ L)
    (hsmall : ε ≤ 1/512) :
    ∃ k r : ℕ, 0 < k ∧ 0 < r ∧ k+k+r=n ∧
      let α := (r : ℝ)/n
      let m := (k : ℝ)/n
      1/3 ≤ m ∧ 4*ε ≤ α*L ∧ α ≤ 4*ε/L + 2/n := by
  let d := 4*ε/L
  let k := ⌊(1-d)*n/2⌋₊
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hLp : 0 < L := by linarith
  have hd : 0 < d := div_pos (by positivity) hLp
  have hd' : d ≤ 1/128 := by
    rw [show d = 4*ε/L from rfl, div_le_iff₀ hLp]; linarith
  have hsub : 0 ≤ 1-d := by linarith
  have hval : 0 ≤ (1-d)*n/2 := by positivity
  have hlo := Nat.floor_le hval
  have hhi := Nat.lt_floor_add_one ((1-d)*n/2)
  change (k : ℝ) ≤ _ at hlo
  change _ < (k : ℝ) + 1 at hhi
  have hnk : k+k ≤ n := by
    exact_mod_cast (show (k : ℝ)+k ≤ n by nlinarith [mul_nonneg hd.le hp.le])
  let r := n-(k+k)
  have hsum : k+k+r=n := by dsimp [r]; omega
  have he : (k : ℝ)+k+r=n := by exact_mod_cast hsum
  have hr : 0 < (r : ℝ) := by nlinarith [mul_pos hd hp]
  have hk : 0 < (k : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hd' hp.le]
  refine ⟨k,r,by exact_mod_cast hk,by exact_mod_cast hr,hsum,?_⟩
  dsimp only
  have hα : (r : ℝ)/n ≤ d+2/n := by
    field_simp [hp.ne']
    nlinarith
  have common : 1/3 ≤ (k : ℝ)/n := by
    have count : n ≤ 3*k := by
      by_contra! h
      have cap : 3*(k:ℝ)+1 ≤ n := by exact_mod_cast h
      linarith only [cap,hhi,hn',mul_le_mul_of_nonneg_right hd' hp.le]
    rw [le_div_iff₀ hp]
    linarith only [show (n:ℝ) ≤ 3*k by exact_mod_cast count]
  have hl : d ≤ (r : ℝ)/n := by rw [le_div_iff₀ hp]; linarith
  exact ⟨common, (div_le_iff₀ hLp).mp hl, hα⟩

lemma budget_mass {ε L g α : ℝ} (n t : ℕ) (hε : 0 < ε) (hL : 0 < L)
    (hn : 0 < (n : ℝ)) (hg : 0 < g) (hα : 0 ≤ α)
    (hm : α ≤ 4*ε/L + 2/n) (ht : (t : ℝ) ≤ min (n : ℝ) (L/ε) / (17179869184*g^2)) :
    (t : ℝ)*α*g^2 ≤ 1/1073741824 := by
  let M := min (n : ℝ) (L/ε)
  have hM : 0 ≤ M := le_min hn.le (div_pos hL hε).le
  have h₁ : M * (ε/L) ≤ 1 := by
    calc
      _ ≤ (L/ε)*(ε/L) := mul_le_mul_of_nonneg_right (min_le_right _ _) (div_pos hε hL).le
      _ = _ := by field_simp
  have h₂ : M * (1/(n:ℝ)) ≤ 1 := by
    calc
      _ ≤ (n : ℝ)*(1/n) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := by field_simp
  have hαM : M*α ≤ 6 := by
    calc
      _ ≤ M*(4*ε/L+2/n) := mul_le_mul_of_nonneg_left hm hM
      _ = 4*(M*(ε/L)) + 2*(M*(1/n)) := by ring
      _ ≤ _ := by linarith
  have ht' := (le_div_iff₀ (show 0 < 17179869184*g^2 by positivity)).mp ht
  change _ ≤ M at ht'
  nlinarith only [mul_le_mul_of_nonneg_right ht' hα, hαM]

end LongTails.Proofs.SeparableLogisticMultiplicities
