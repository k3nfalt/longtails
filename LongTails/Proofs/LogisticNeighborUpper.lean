import LongTails.Proofs.LogisticNeighborMisses
import LongTails.Proofs.LogisticTargetLower

open Real
open LongTails.Proofs.SeparableLogisticSquare

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Proofs.SeparableLogisticExecution

open LongTails.Proofs.LogisticNeighborMisses

namespace LongTails.Proofs.LogisticNeighborUpper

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
    (rankCount p : ℝ) ≤ exp ((c+4)*log B) := by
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
  have major : (rankCount p : ℝ) ≤ B^(d+2) :=
    LogisticMissCounting.count_size (a := 4*p.n*c) (by nlinarith only [big])
      (by linarith only [big,bb]) kB (by linarith only [dc, hc, cn, bb])
  apply major.trans
  rw [← rpow_natCast, rpow_def_of_pos (by linarith : 0 < B), mul_comm]
  apply exp_le_exp.mpr
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [dc]) (log_nonneg b1)

lemma sample_count {p : Params} (ep : 0 < p.ε) (n5 : 5 ≤ (p.n : ℕ))
    (fine : (p.n : ℝ) < 1/sqrt p.ε) (hc : 64 ≤ (p.R/p.γ)^2) :
    let c := (p.R/p.γ)^2
    let B := 512*(p.n : ℝ)*c*(1+log (1/sqrt p.ε))
    (sampleCount p : ℝ) ≤ exp ((2*(p.n : ℝ)+4)*log B) := by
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
  let K := ⌊log (4*c/p.ε)/log (1+1/(2*c))⌋₊+1
  have kB : (K : ℝ) ≤ B^2 := by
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
  have nq : (p.n:ℝ)+1 ≤ B := by
    have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
    nlinarith only [bb,hc,n1]
  have main : (sampleCount p : ℝ) ≤ B^(2*(p.n : ℕ)+4) := by
    rw [show 2*(p.n : ℕ)+4 = 2*((p.n : ℕ)+2) by omega,pow_mul]
    have sq : B ≤ B^2 := le_self_pow₀ b1 (by decide)
    exact LogisticMissCounting.count_size (a := 4*p.n*c) (by nlinarith only [big])
      (by linarith only [big,bb,sq]) kB (nq.trans sq)
  apply main.trans
  rw [← rpow_natCast, rpow_def_of_pos (by linarith : 0 < B), mul_comm]
  apply le_of_eq
  push_cast; rfl

private lemma middle_depth {L c : ℝ} (l1 : 1 ≤ L) (hc : 2^91*L ≤ c) (band : c < L^3) :
    2^45 ≤ L := by
  by_contra! z
  have h := pow_le_pow_left₀ (zero_le_one.trans l1) z.le 2
  nlinarith only [hc, band, mul_le_mul_of_nonneg_right h (zero_le_one.trans l1), l1]

lemma middle_count {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (gate : 2^91*log (1/sqrt p.ε) ≤ (p.R/p.γ)^2)
    (cube : (p.R/p.γ)^2 < (log (1/sqrt p.ε))^3) :
    let H := 1/sqrt p.ε
    ⌈2144*(p.R/p.γ)^2*H⌉₊ ≤ ⌊exp (2*log H)⌋₊ := by
  intro H
  let L := log H
  apply Nat.le_floor
  have l1 : 1 ≤ L := (precision hp.2.2.1 hp.1 fine).1
  have depth := middle_depth l1 gate cube
  have big : 2145 ≤ L := by linarith only [depth]
  have hH : 1 ≤ H := by
    have hn1 : 1 ≤ (p.n : ℝ) := by exact_mod_cast p.n.pos
    exact hn1.trans fine.le
  have hpow : L^4 ≤ H := by
    have b : L ≤ exp (L/4) := by
      nlinarith only [quadratic_le_exp_of_nonneg (show 0 ≤ L/4 by linarith),big,sq_nonneg (L-2145)]
    have e := pow_le_pow_left₀ (zero_le_one.trans l1) b 4
    rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(L/4)=L by push_cast; ring] at e
    exact e.trans_eq (exp_log (zero_lt_one.trans_le hH))
  have cap : 2145*(p.R/p.γ)^2 ≤ H := calc
    _ ≤ L*L^3 := mul_le_mul big cube.le (sq_nonneg _) (by linarith)
    _ = L^4 := by ring
    _ ≤ _ := hpow
  have c1 : 1 ≤ (p.R/p.γ)^2 := by linarith only [hp.2.1]
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2144*(p.R/p.γ)^2*H by positivity)
  change (⌈2144*(p.R/p.γ)^2*H⌉₊:ℝ) ≤ exp (2*L)
  rw [two_mul, exp_add, show exp L = H from exp_log (zero_lt_one.trans_le hH)]
  nlinarith only [ceil, one_le_mul_of_one_le_of_one_le c1 hH,
    mul_le_mul_of_nonneg_right cap (zero_le_one.trans hH)]

lemma coarse_hit (p : Params) (hp : spec.valid p) (room : 1/Real.sqrt p.ε ≤ (p.n : ℝ)) (I : Instance p) :
    let κ := (p.R / p.γ)^2
    let Δ := Real.log 2 - p.ε
    let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
    0 < LongTails.Algorithms.LogisticTargetLoss.lowStep p ∧ loss I.val ((stoppedStep I.val (LongTails.Algorithms.LogisticTargetLoss.lowStep p))^[⌈2^17*κ*Δ*M⌉₊] 0) ≤ p.ε := by
  intro κ Δ M
  obtain ⟨n5, _, ep, eu, gp, _⟩ := hp
  have rp := LongTails.Proofs.LogisticNeighborDistance.radius_pos I gp
  have hn : 5 ≤ (p.n : ℝ) := by exact_mod_cast n5
  have e1 : p.ε < 1 := by linarith only [eu, Real.log_two_lt_d9]
  let l := Real.log (2/p.ε)
  have lp : 0 < l := Real.log_pos (by rw [lt_div_iff₀ ep]; linarith)
  have m1 : 1 ≤ M := le_min (by linarith) ((le_div_iff₀ ep).mpr (by
    simpa using eu.le.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ ep).mpr (by linarith)))))
  have small : 0 ≤ κ*Δ := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr eu.le)
  have large : 0 ≤ κ*M := mul_nonneg (sq_nonneg _) (zero_le_one.trans m1)
  by_cases near : Δ ≤ 1/32
  · have hs : LongTails.Algorithms.LogisticTargetLoss.lowStep p = 1/8/p.R^2 := by
      rw [LongTails.Algorithms.LogisticTargetLoss.lowStep, ite_eq_left near]
      ring
    rw [hs]
    obtain ⟨j, hj, good⟩ := LongTails.Proofs.LogisticNeighborDistance.near I gp eu near
    refine ⟨by positivity, stopped_reaches _ _ (hj.trans (Nat.ceil_mono ?_)) good⟩
    change 256*κ*Δ ≤ 2^17*κ*Δ*M
    nlinarith only [small, le_mul_of_one_le_right small m1]
  have far := lt_of_not_ge near
  have enough : 2144*κ*M ≤ 2^17*κ*Δ*M := by
    nlinarith only [large, mul_le_mul_of_nonneg_right far.le large]
  by_cases few : (p.n : ℝ) ≤ l/p.ε
  · have hs : LongTails.Algorithms.LogisticTargetLoss.lowStep p = p.n/p.R^2 := by
      dsimp only [Δ] at near
      dsimp only [l] at few
      simp only [LongTails.Algorithms.LogisticTargetLoss.lowStep, ite_eq_right near,
        LongTails.Algorithms.SeparableLogisticLossGD.standardRate, ite_eq_right eu.not_ge, max_eq_left room, ite_eq_left few]
    rw [hs]
    obtain ⟨j, hj, good⟩ := LongTails.Proofs.LogisticNeighborDistance.descent I gp ep (by linarith only [hn]) le_rfl room
    have hM : M = p.n := min_eq_left few
    refine ⟨by positivity, stopped_reaches _ _ (hj.trans (Nat.ceil_mono ?_)) good⟩
    rw [hM] at enough ⊢; exact enough
  · have hs : LongTails.Algorithms.LogisticTargetLoss.lowStep p = 2*l/p.R^2 := by
      dsimp only [Δ] at near
      dsimp only [l] at few ⊢
      simp only [LongTails.Algorithms.LogisticTargetLoss.lowStep, ite_eq_right near,
        LongTails.Algorithms.SeparableLogisticLossGD.standardRate, ite_eq_right eu.not_ge, max_eq_left room, ite_eq_right few]
    rw [hs]
    obtain ⟨j, hj, good⟩ := LongTails.Proofs.LogisticNeighborDistance.coarse I gp ep e1
    have hM : M = l/p.ε := min_eq_right (le_of_not_ge few)
    refine ⟨by positivity, stopped_reaches _ _ (hj.trans (Nat.ceil_mono (le_trans ?_ enough))) good⟩
    change 2*κ*l/p.ε ≤ _
    rw [hM] at large ⊢
    calc
      _ = 2*(κ*(l/p.ε)) := by ring
      _ ≤ _ := by linarith only [large]

lemma fine_hits {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (I : Instance p) :
    let H := 1/sqrt p.ε
    let hit := fun (η : ℝ) (N : ℕ) =>
      0 < η ∧ loss I.val ((stoppedStep I.val η)^[N] 0) ≤ p.ε
    hit (H/p.R^2) ⌈2144*(p.R/p.γ)^2*H⌉₊ ∧
      hit (rankStep p) (rankCount p) ∧ hit (sampleRate p) (sampleCount p) := by
  intro H hit
  have ⟨_, hc, ep, eu, gp, _⟩ := hp
  have rp := (LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I gp).1
  have e1 := eu.trans (by linarith only [Real.log_two_lt_d9] : Real.log 2 < 1)
  have c1 : 1 ≤ (p.R/p.γ)^2 := by linarith only [hc]
  have room : (p.n:ℝ)*p.ε/2 ≤ 1/2 := by
    have hn : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
    have h := (lt_div_iff₀ (Real.sqrt_pos.mpr ep)).mp fine
    have sq := pow_le_pow_left₀ (by positivity) h.le 2
    rw [mul_pow,Real.sq_sqrt ep.le,one_pow] at sq
    nlinarith only [sq,mul_le_mul_of_nonneg_right hn (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (p.n:ℕ)) ep.le)]
  obtain ⟨j,hj,good⟩ := LongTails.Proofs.LogisticNeighborDistance.descent I gp ep
    (by exact_mod_cast p.n.pos) fine.le le_rfl
  obtain ⟨r,i,hi,ri⟩ := rank_hit I gp ep e1 room c1
  obtain ⟨s,k,hk,sk⟩ := sample_hit I gp ep e1 room c1
  exact ⟨⟨by dsimp [H]; positivity, stopped_reaches _ _ hj good⟩,
    ⟨r, stopped_reaches _ _ hi ri⟩, ⟨s, stopped_reaches _ _ hk sk⟩⟩

end LongTails.Proofs.LogisticNeighborUpper
