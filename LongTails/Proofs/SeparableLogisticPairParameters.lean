import LongTails.Proofs.SeparableLogisticPairFrame
import LongTails.Proofs.SeparableLogisticPairScale

open LongTails.Proofs.SeparableLogisticPairFrame
open LongTails.Proofs.SeparableLogisticPairSchedule
open LongTails.Proofs.SeparableLogisticGramTrace
open LongTails.Proofs.SeparableLogisticPairScale

namespace LongTails.Proofs.SeparableLogisticPairParameters

noncomputable def turns (g : ℝ) : ℕ := ⌊1/(256*g^2)⌋₊
noncomputable def cut (g : ℝ) : ℝ := g^8/16384
noncomputable def slack (g B : ℝ) : ℝ := Real.log (2/cut g)/B
noncomputable def noise (B : ℝ) : ℝ := 1/B^2
def levels : List (Fin 4) := [0,1,2,3]

lemma nested_upper {ι : Type*} (J : ℕ) (l : List ι) :
    (nested J l).length+1 ≤ (J+1)^l.length := by
  induction l with
  | nil => simp [nested]
  | cons i l ih =>
    rw [nested,rounds_length,List.length_cons,pow_succ]
    have hpos : 1 ≤ (J+1)^l.length := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left J ih]

lemma horizon {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/128) :
    (((nested (turns g) levels).length : ℝ)+1)*g^8 ≤ 1 := by
  have h := nested_upper (turns g) levels
  change _ ≤ (turns g+1)^4 at h
  have ht := Nat.floor_le (by positivity : 0 ≤ 1/(256*g^2))
  change (turns g : ℝ) ≤ 1/(256*g^2) at ht
  have hr := (le_div_iff₀ (by positivity)).mp ht
  have hsmall := pow_le_pow_left₀ hg.le hg' 2
  have h₁ : ((turns g : ℝ)+1)*g^2 ≤ 1 := by nlinarith [sq_nonneg g]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ ((turns g : ℝ)+1)*g^2) h₁ 4
  rw [mul_pow,← pow_mul] at hp
  have hc : ((nested (turns g) levels).length : ℝ)+1 ≤ ((turns g : ℝ)+1)^4 := by exact_mod_cast h
  exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hg.le _)).trans (by norm_num at hp ⊢; exact hp)

lemma controls {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^128) (hB : 1 ≤ B*g^11) :
    4 ≤ B ∧ 0 ≤ slack g B ∧ slack g B ≤ g^10/2^32 ∧ noise B ≤ g^22 ∧
      Kernel (cross g) (32*g^2) (g^2) B (cut g) (noise B) (slack g B) := by
  have hg₁ : g ≤ 1 := by linarith
  have hbp : 0 < B := by by_contra! hb; linarith [mul_nonpos_of_nonpos_of_nonneg hb (pow_nonneg hg.le 11)]
  have h₁ (m : ℕ) : g^(m+1) ≤ 1/2^128 := by
    apply le_trans _ hg'
    simpa [pow_succ] using mul_le_mul_of_nonneg_right (pow_le_one₀ hg.le hg₁ (n := m)) hg.le
  have hfour : 4 ≤ B := by nlinarith [mul_le_mul_of_nonneg_left (h₁ 10) hbp.le]
  have hlog := log_bound hg hg' hB
  have hlog₀ := Real.log_nonneg (show 1 ≤ B by linarith)
  have hcut : 0 < cut g := by dsimp only [cut]; positivity
  have hcut' : cut g ≤ 1 := by dsimp only [cut]; linarith [pow_le_one₀ hg.le hg₁ (n := 8)]
  have harg : 2/cut g ≤ B := by
    rw [div_le_iff₀ hcut]
    dsimp only [cut]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg.le hg₁ (show 8 ≤ 10 by decide)) hbp.le
    nlinarith
  have hsl₀ : 0 ≤ slack g B := div_nonneg (Real.log_nonneg ((le_div_iff₀ hcut).mpr (by linarith))) hbp.le
  have hsl : slack g B ≤ g^10/2^32 := by
    unfold slack; rw [div_le_iff₀ hbp]
    linarith [Real.log_le_log (by positivity : 0 < 2/cut g) harg]
  have hD : noise B ≤ g^22 := by
    unfold noise; rw [div_le_iff₀ (sq_pos_of_pos hbp)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hB 2
    rw [mul_pow,← pow_mul] at hh
    simpa [mul_comm] using hh
  have hs : g^2 ≤ 1/2^128 := h₁ 1
  refine ⟨hfour,hsl₀,hsl,hD,?_⟩
  constructor
  · positivity
  · linarith
  · positivity
  · exact hbp
  · exact hcut
  · dsimp only [noise]; positivity
  · exact hD.trans (by linarith [h₁ 21])
  · intro i j; dsimp only [cross]; split <;> try positivity
    split <;> nlinarith [sq_nonneg g]
  · intro i; simp [cross]
  · intro i j; by_cases hi : i=j
    · subst i; rfl
    · by_cases hk : i.1=j.1 <;> simp [cross,hi,Ne.symm hi,hk,eq_comm]
  · exact cross_sum g
  · intro i j hij; simp only [cross,ite_eq_right hij]
    split <;> nlinarith [sq_nonneg g]
  · rfl
  · apply hsl.trans
    unfold cut; nlinarith [pow_le_pow_of_le_one hg.le hg₁ (show 8 ≤ 10 by decide),pow_nonneg hg.le 8]
  · unfold cut noise
    have he : 1/B^2=Real.exp (-(2*Real.log B)) := by
      rw [Real.exp_neg,show 2*Real.log B=Real.log (B^2) by rw [Real.log_pow]; norm_num,Real.exp_log (sq_pos_of_pos hbp),one_div]
    rw [he]; apply Real.exp_le_exp.mpr
    nlinarith
  · apply hD.trans
    unfold cut
    have hh := mul_le_mul_of_nonneg_right (h₁ 11) (pow_nonneg hg.le 10)
    nlinarith only [hh,pow_nonneg hg.le 10]
  · dsimp only [cut]; nlinarith
  · dsimp only [noise]; rw [mul_one_div,div_le_one (sq_pos_of_pos hbp)]
    nlinarith [mul_le_mul_of_nonneg_right hfour hbp.le]

end LongTails.Proofs.SeparableLogisticPairParameters
