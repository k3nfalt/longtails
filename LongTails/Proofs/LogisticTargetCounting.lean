import LongTails.Proofs.LogisticTargetUpper
import LongTails.Proofs.LogisticTargetLower
import Mathlib.Data.Nat.Choose.Bounds

open Real
open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Proofs.LogisticTargetLoss

lemma quality {p : Params} (ep : 0 < p.ε) (n5 : 5 ≤ (p.n : ℕ)) (fine : (p.n : ℝ) < 1/sqrt p.ε)
    (hc : 64 ≤ (p.R/p.γ)^2) :
    let c := (p.R/p.γ)^2
    let L := log (1/sqrt p.ε)
    let B := 512*(p.n : ℝ)*c*(1+L)
    1 ≤ L ∧ 512*(p.n*c) ≤ B ∧ 512*(1+L) ≤ B ∧ 320 ≤ p.n*c ∧ c ≤ p.n*c ∧
      log (4*c/p.ε) = log (4*c)+2*L ∧ 0 ≤ log (4*c) ∧ log (4*c) ≤ 4*c := by
  intro c L B
  have hn : 5 ≤ (p.n : ℝ) := by exact_mod_cast n5
  change 64 ≤ c at hc
  have l1 : 1 ≤ L := (precision ep n5 fine).1
  have cp : 0 < c := by linarith
  have np : 0 < (p.n : ℝ) := by linarith
  have big : 320 ≤ p.n*c := by nlinarith only [hn, hc]
  have inv : 1/p.ε = (1/sqrt p.ε)^2 := by rw [div_pow, one_pow, sq_sqrt ep.le]
  refine ⟨l1, ?_, ?_, big, le_mul_of_one_le_left cp.le (by linarith), ?_, log_nonneg (by linarith),
    (log_le_sub_one_of_pos (by positivity)).trans (by linarith)⟩
  · dsimp only [B]
    nlinarith only [mul_nonneg (mul_nonneg np.le cp.le) (show 0 ≤ L by linarith)]
  · dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ p.n*c by linarith) (show 0 ≤ 1+L by linarith)]
  · have root := sqrt_pos.mpr ep
    rw [div_eq_mul_one_div, inv, log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat]

lemma rank_count {p : Params} (ep : 0 < p.ε) (n5 : 5 ≤ (p.n : ℕ))
    (fine : (p.n : ℝ) < 1/sqrt p.ε) (hc : 64 ≤ (p.R/p.γ)^2) :
    let c := (p.R/p.γ)^2
    let B := 512*(p.n : ℝ)*c*(1+log (1/sqrt p.ε))
    (LongTails.Algorithms.LogisticTargetLoss.rankCount p : ℝ) ≤ exp ((c+4)*log B) := by
  intro c B
  obtain ⟨l1, bb, bl, big, cn, ld, zc, lc⟩ := quality ep n5 fine hc
  let L := log (1/sqrt p.ε)
  change 64 ≤ c at hc
  change 1 ≤ L at l1
  change 512*(p.n*c) ≤ B at bb
  change 512*(1+L) ≤ B at bl
  change c ≤ p.n*c at cn
  change 320 ≤ p.n*c at big
  change log (4*c/p.ε) = log (4*c)+2*L at ld
  have b4 : 4 ≤ B := by linarith
  have b1 : 1 ≤ B := by linarith
  let d := ⌊c⌋₊+1
  let K := ⌊log (4*c/p.ε)/log 2⌋₊+1
  have dc : (d : ℝ) ≤ c+1 := by dsimp only [d]; push_cast; linarith only [Nat.floor_le (show 0 ≤ c by linarith)]
  have kB : (K : ℝ) ≤ B := by
    have log2 : 1/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    have f := Nat.floor_le (div_nonneg (by rw [ld]; linarith only [zc, l1] : 0 ≤ log (4*c/p.ε)) (by positivity : 0 ≤ log 2))
    have h : log (4*c/p.ε)/log 2 ≤ 8*c+4*L := (div_le_iff₀ (by positivity)).mpr (by
      rw [ld]
      nlinarith only [lc, mul_le_mul_of_nonneg_right log2 (show 0 ≤ 8*c+4*L by linarith)])
    dsimp only [K]; push_cast
    linarith only [f, h, bb, bl, hc, cn]
  have sum : ((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) ≤ B*B^d := by
    push_cast
    calc
      _ ≤ ∑ _i ∈ Finset.range (d+1), B^d := by
        apply Finset.sum_le_sum
        intro i hi
        exact (show (K.choose i : ℝ) ≤ (K : ℝ)^i by exact_mod_cast Nat.choose_le_pow K i).trans
          ((pow_le_pow_left₀ (by positivity) kB i).trans (pow_le_pow_right₀ b1 (by simpa using Finset.mem_range.mp hi)))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_right (by linarith only [dc, hc, cn, bb]) (by positivity)
  have major : (LongTails.Algorithms.LogisticTargetLoss.rankCount p : ℝ) ≤ B^(d+2) := by
    change ((⌈4*(p.n : ℝ)*c⌉₊+(∑ i ∈ Finset.range (d+1), K.choose i)+1 : ℕ) : ℝ) ≤ _
    have ce := Nat.ceil_lt_add_one (show 0 ≤ 4*(p.n : ℝ)*c by nlinarith only [big])
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, show B^(d+2) = B*(B*B^d) by ring]
    have p1 : 1 ≤ B^d := one_le_pow₀ b1
    have pB : B ≤ B*B^d := le_mul_of_one_le_right (by linarith) p1
    nlinarith only [ce, sum, bb, big, pB, b4, mul_le_mul_of_nonneg_right b4 (show 0 ≤ B*B^d by linarith)]
  apply major.trans
  rw [← rpow_natCast, rpow_def_of_pos (by linarith : 0 < B), mul_comm]
  apply exp_le_exp.mpr
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [dc]) (log_nonneg b1)

lemma sample_count {p : Params} (ep : 0 < p.ε) (n5 : 5 ≤ (p.n : ℕ))
    (fine : (p.n : ℝ) < 1/sqrt p.ε) (hc : 64 ≤ (p.R/p.γ)^2) :
    let c := (p.R/p.γ)^2
    let B := 512*(p.n : ℝ)*c*(1+log (1/sqrt p.ε))
    (LongTails.Algorithms.LogisticTargetLoss.sampleCount p : ℝ) ≤ exp ((2*(p.n : ℝ)+4)*log B) := by
  intro c B
  obtain ⟨l1, bb, bl, big, cn, ld, zc, lc⟩ := quality ep n5 fine hc
  let L := log (1/sqrt p.ε)
  change 64 ≤ c at hc
  change 1 ≤ L at l1
  change 512*(p.n*c) ≤ B at bb
  change 512*(1+L) ≤ B at bl
  change c ≤ p.n*c at cn
  change 320 ≤ p.n*c at big
  change log (4*c/p.ε) = log (4*c)+2*L at ld
  have b4 : 4 ≤ B := by linarith
  have b1 : 1 ≤ B := by linarith
  have cp : 0 < c := by linarith
  let J := ⌊4*(p.n : ℝ)*c⌋₊+1
  let K := ⌊log (4*c/p.ε)/log (1+1/(2*c))⌋₊+1
  have jB : (J : ℝ) ≤ B := by
    have f := Nat.floor_le (show 0 ≤ 4*(p.n : ℝ)*c by nlinarith only [big])
    dsimp only [J]; push_cast; linarith only [f, bb, big]
  have kB : ((K+1 : ℕ) : ℝ) ≤ B^2 := by
    have base : 1+1/(2*c) = (2*c+1)/(2*c) := by field_simp
    have slope : 1 ≤ (2*c+1)*log (1+1/(2*c)) := by
      have h := one_sub_inv_le_log_of_pos (show 0 < 1+1/(2*c) by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*c+1 by positivity))
      rw [base]; field_simp; ring_nf; rfl
    have lb : 0 < log (1+1/(2*c)) := log_pos (by linarith only [show 0 < 1/(2*c) by positivity])
    have nonneg : 0 ≤ log (4*c/p.ε) := by rw [ld]; linarith only [zc, l1]
    have la : log (4*c/p.ε) ≤ B/2 := by rw [ld]; linarith only [lc, bb, bl, cn, hc]
    have co : log (4*c/p.ε)/log (1+1/(2*c)) ≤ B/2*(2*c+1) := by
      apply (div_le_iff₀ lb).mpr
      nlinarith only [la, mul_le_mul_of_nonneg_left slope (show 0 ≤ B by linarith)]
    have f := Nat.floor_le (div_nonneg nonneg lb.le)
    have h : 2*c+1 ≤ B := by linarith only [bb, cn, hc]
    dsimp only [K]; push_cast
    nlinarith only [f, co, mul_le_mul_of_nonneg_left h (show 0 ≤ B by linarith), b4, sq_nonneg (B-1)]
  have main : (LongTails.Algorithms.LogisticTargetLoss.sampleCount p : ℝ) ≤ B^(2*(p.n : ℕ)+4) := by
    change ((J*(K+1)^(p.n : ℕ) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ B*(B^2)^(p.n : ℕ) := mul_le_mul jB (pow_le_pow_left₀ (by positivity) kB _) (by positivity) (by linarith)
      _ = B^(2*(p.n : ℕ)+1) := by rw [← pow_mul]; ring
      _ ≤ _ := pow_le_pow_right₀ b1 (by omega)
  apply main.trans
  rw [← rpow_natCast, rpow_def_of_pos (by linarith : 0 < B), mul_comm]
  apply le_of_eq
  push_cast; rfl

end LongTails.Proofs.LogisticTargetLoss
