import LongTails.Proofs.LogisticTargetComplexity
import LongTails.Proofs.LogisticTargetCounting
import LongTails.Theorems.LogisticTargetLoss
import LongTails.Theorems.LogisticTargetLossLowerBound

open Real OracleTemplate
open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Proofs.LogisticTargetLoss

lemma table {p : Params} (hp : spec.valid p) :
    OracleTemplate.LogisticTargetLossLowerBound.budget p (0 : Fin 1) + 1 ≤ optimal p ∧
      optimal p ≤ OracleTemplate.LogisticTargetLoss.budget p (0 : Fin 1) :=
  bracket OracleTemplate.LogisticTargetLossLowerBound.result OracleTemplate.LogisticTargetLoss.result
    hp

lemma accuracy_boundary {p : Params} (ep : 0 < p.ε) :
    1/sqrt p.ε ≤ (p.n : ℝ) ↔ 1/(p.n : ℝ)^2 ≤ p.ε := by
  have np : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  rw [div_le_iff₀ (sqrt_pos.mpr ep), div_le_iff₀ (sq_pos_of_pos np)]
  have square := sq_le_sq₀ (show (0:ℝ) ≤ 1 by norm_num) (mul_nonneg np.le (sqrt_nonneg p.ε))
  rw [one_pow,mul_pow,sq_sqrt ep.le,mul_comm ((p.n:ℝ)^2)] at square
  exact square.symm

lemma low_constants {p : Params} (hp : spec.valid p) (coarse : 1/sqrt p.ε ≤ (p.n:ℝ)) :
    let c := (p.R/p.γ)^2
    let Δ := log 2-p.ε
    let M := min (p.n:ℝ) (log (2/p.ε)/p.ε)
    (1+c*Δ*M)/2^43 ≤ (optimal p : ℝ) ∧ (optimal p : ℝ) ≤ 2^17*(1+c*Δ*M) := by
  intro c Δ M
  obtain ⟨lo,hi⟩ := table hp
  simp only [OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget,
    ite_eq_left coarse] at lo hi
  have he := hp.2.2.1
  have eu := hp.2.2.2.1
  have nn : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have cp : 0 ≤ c := sq_nonneg _
  have dp : 0 ≤ Δ := sub_nonneg.mpr eu.le
  have m1 : 1 ≤ M := le_min nn ((le_div_iff₀ he).mpr (by
    linarith only [(SeparableLogisticPracticalScale.logs he eu).1,eu,log_two_lt_d9]))
  have cm := mul_nonneg cp dp
  have x0 := mul_nonneg cm (zero_le_one.trans m1)
  change ⌊c*Δ*M/2^42⌋₊+1 ≤ _ at lo
  have a := Nat.cast_le (α:=ℝ).mpr lo
  push_cast at a
  have floor := Nat.lt_floor_add_one (c*Δ*M/2^42)
  constructor
  · have one : 1 ≤ (optimal p:ℝ) := by linarith only [a,Nat.cast_nonneg (α:=ℝ) ⌊c*Δ*M/2^42⌋₊]
    linarith only [a,floor,one]
  change optimal p ≤ (if Δ ≤ 1/32 then ⌈1024*c*Δ⌉₊ else ⌈2144*c*M⌉₊) at hi
  split_ifs at hi with near
  · have ceil := Nat.ceil_lt_add_one (show 0 ≤ 1024*c*Δ by positivity)
    nlinarith only [Nat.cast_le (α:=ℝ).mpr hi,ceil,le_mul_of_one_le_right cm m1,x0]
  · have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2144*c*M by positivity)
    have h := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge near)) (mul_nonneg cp (zero_le_one.trans m1))
    nlinarith only [Nat.cast_le (α:=ℝ).mpr hi,ceil,h,x0]

lemma middle_constants {p : Params} (hp : spec.valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) (hn : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.n:ℝ))
    (gate : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.R/p.γ)^2)
    (band : (p.R/p.γ)^2 < min ((log (1/sqrt p.ε))^3) (1/sqrt p.ε)) :
    let c := (p.R/p.γ)^2
    exp (c^(1/3:ℝ)/2)/2^18000 ≤ (optimal p : ℝ) ∧ (optimal p : ℝ) ≤ exp (2*c+10) := by
  intro c
  let L := log (1/sqrt p.ε)
  obtain ⟨lo,hi⟩ := table hp
  simp only [OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget,
    ite_eq_right fine.not_ge, ite_eq_left hn, ite_eq_right gate.not_gt, ite_eq_left band] at lo hi
  change 2^91*L ≤ c at gate
  have cp : 0 ≤ c := sq_nonneg _
  have l1 : 1 ≤ L := (precision hp.2.2.1 hp.1 fine).1
  have room : c ≤ L^3 := (lt_min_iff.mp band).1.le
  have root : c^(1/3:ℝ) ≤ L := by
    have h := Real.rpow_le_rpow cp room (by norm_num : (0:ℝ) ≤ 1/3)
    rwa [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ L),
      show (↑(3:ℕ):ℝ)*(1/3)=1 by norm_num, Real.rpow_one] at h
  constructor
  · change ⌊exp (L/2)/2^18000⌋₊+1 ≤ optimal p at lo
    calc
      _ ≤ exp (L/2)/2^18000 := div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity)
      _ ≤ _ := (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast lo)
  · let H := 1/sqrt p.ε
    change optimal p ≤ ⌈2144*c*H⌉₊ at hi
    have hpH : 0 < H := one_div_pos.mpr (sqrt_pos.mpr hp.2.2.1)
    have he : H ≤ exp c := (exp_log hpH) ▸ exp_le_exp.mpr (show L ≤ c by linarith only [gate,l1])
    have ce : c ≤ exp c := by linarith only [add_one_le_exp c]
    have ce2 := mul_le_mul ce he hpH.le (exp_pos _).le
    rw [← exp_add, ← two_mul] at ce2
    have a : 2145 ≤ exp (10:ℝ) := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (5/2:ℝ)) (by linarith only [exp_one_gt_d9] : 5/2 ≤ exp 1) 10
      rw [← exp_nat_mul] at h; norm_num at h ⊢; linarith
    have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2144*c*H by positivity)
    rw [exp_add]
    nlinarith only [Nat.cast_le (α:=ℝ).mpr hi, ceil,ce2,one_le_exp (show 0 ≤ 2*c by positivity),
      mul_le_mul_of_nonneg_left a (exp_pos (2*c)).le]


lemma log_size {n c L : ℝ} (hn : 0 < n) (hc : 0 < c) (hL : 0 ≤ L) :
    log (512*n*c*(1+L)) = 9*log 2 + log n + log c + log (1+L) := by
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) hc.ne',
    log_mul (by norm_num) hn.ne',show (512:ℝ)=2^9 by norm_num,log_pow,Nat.cast_ofNat]

private lemma floor_bound (x : ℝ) {k : ℕ} (h : ⌊x⌋₊+1 ≤ k) : x ≤ (k:ℝ) :=
  (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast h)

lemma rank_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (kn : (p.R/p.γ)^2 ≤ (p.n:ℝ)) (kg : (p.R/p.γ)^2 < (2:ℝ)^91*log (1/sqrt p.ε)) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    exp (c/2^94)/2^18000 ≤ (optimal p:ℝ) ∧
      (optimal p:ℝ) ≤ exp ((c+4)*(9*log 2+log n+log c+log (1+L))) := by
  intro c n L
  have l1 : 1 ≤ L := (precision hp.2.2.1 hp.1 fine).1
  have nc : 0 < n := by dsimp only [n]; exact_mod_cast p.n.pos
  have cp : 0 < c := by have h : 64 ≤ c := hp.2.1; linarith
  have bounds : ⌊exp (c/2^94)/2^18000⌋₊ + 1 ≤ optimal p ∧
      optimal p ≤ LongTails.Algorithms.SeparableLogisticBinomialRate.count p := by
    have h := table hp
    by_cases hn : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.n:ℝ)
    · simpa only [OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget,
        ite_eq_right fine.not_ge, ite_eq_left hn, ite_eq_left kg, LongTails.Theorems.LogisticTargetLoss.binom,
        Fin.sum_univ_eq_sum_range, LongTails.Algorithms.SeparableLogisticBinomialRate.count] using h
    · simpa only [OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget,
        ite_eq_right fine.not_ge, ite_eq_right hn, ite_eq_left kn, LongTails.Theorems.LogisticTargetLoss.binom,
        Fin.sum_univ_eq_sum_range, LongTails.Algorithms.SeparableLogisticBinomialRate.count] using h
  have count := rank_count hp.2.2.1 hp.1 fine hp.2.1
  change _ ≤ exp ((c+4)*log (512*n*c*(1+L))) at count
  rw [log_size nc cp (by linarith)] at count
  exact ⟨floor_bound _ bounds.1, (Nat.cast_le.mpr bounds.2).trans count⟩

lemma sample_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hn : (p.n:ℝ) < (2:ℝ)^91*log (1/sqrt p.ε)) (nk : (p.n:ℝ) < (p.R/p.γ)^2) (kh : (p.R/p.γ)^2 < 1/sqrt p.ε) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    exp (n/2^94)/2^18000 ≤ (optimal p:ℝ) ∧
      (optimal p:ℝ) ≤ exp ((2*n+4)*(9*log 2+log n+log c+log (1+L))) := by
  intro c n L
  obtain ⟨lo,hi⟩ := table hp
  simp only [OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget,
    ite_eq_right fine.not_ge, ite_eq_right hn.not_ge, ite_eq_right nk.not_ge, ite_eq_left kh] at lo hi
  obtain ⟨I⟩ := instance_exists hp
  have gp := hp.2.2.2.2.1
  have rp := (SeparableLogisticNormalization.rows_scaled I gp).1
  have l1 : 1 ≤ L := (precision hp.2.2.1 hp.1 fine).1
  have nc : 0 < n := by dsimp only [n]; exact_mod_cast p.n.pos
  have cp : 0 < c := by have h : 64 ≤ c := hp.2.1; linarith
  have count := sample_count hp.2.2.1 gp rp hp.1 fine hp.2.1
  change _ ≤ exp ((2*n+4)*log (512*n*c*(1+L))) at count
  rw [log_size nc cp (by linarith)] at count
  constructor
  · exact floor_bound _ lo
  · exact (Nat.cast_le.mpr hi).trans count

lemma linear_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (h : 1/sqrt p.ε ≤ (p.R/p.γ)^2 ∨
      2^91*log (1/sqrt p.ε) ≤ (p.n:ℝ) ∧
      max (2^91*log (1/sqrt p.ε)) ((log (1/sqrt p.ε))^3) ≤ (p.R/p.γ)^2) :
    let c := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    let A := if H ≤ c then exp (10^34) else 2^18000*exp (3*2^42)
    c*H/A ≤ (optimal p:ℝ) ∧ (optimal p:ℝ) ≤ 2145*c*H := by
  intro c H A
  let G := 2^91*log H
  let B := min ((log H)^3) H
  have bounds : ⌊c*H/A⌋₊+1 ≤ optimal p ∧ optimal p ≤ ⌈2144*c*H⌉₊ := by
    have z := table hp
    by_cases big : H ≤ c
    · have outside : ¬ c < B := not_lt.mpr ((min_le_right ..).trans big)
      by_cases hn : G ≤ (p.n:ℝ)
      · have hk : ¬ c < G := not_lt.mpr (hn.trans (fine.le.trans big))
        dsimp only [G, B, H, c] at hn hk big outside
        simpa only [A, H, c, OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget, ite_eq_right fine.not_ge, ite_eq_left hn,
          ite_eq_right hk, ite_eq_right outside, ite_eq_right big.not_gt, ite_eq_left big] using z
      · have hk : ¬ c ≤ (p.n:ℝ) := (fine.trans_le big).not_ge
        dsimp only [G, H, c] at hn hk big
        simpa only [A, H, c, OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget, ite_eq_right fine.not_ge, ite_eq_right hn,
          ite_eq_right hk, ite_eq_right big.not_gt, ite_eq_left big] using z
    · obtain ⟨hn, hc⟩ := h.resolve_left big
      have outside : ¬ c < B := not_lt.mpr ((min_le_left ..).trans ((le_max_right ..).trans hc))
      have hk : ¬ c < G := not_lt.mpr ((le_max_left ..).trans hc)
      dsimp only [G, B, H, c] at hk outside big
      simpa only [A, H, c, OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget, ite_eq_right fine.not_ge, ite_eq_left hn,
        ite_eq_right hk, ite_eq_right outside, ite_eq_left (lt_of_not_ge big), ite_eq_right big] using z
  have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hc : 64 ≤ c := hp.2.1
  have h1 := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ c) (n1.trans fine.le)
  have ce := Nat.ceil_lt_add_one (show 0 ≤ 2144*c*H by nlinarith only [h1])
  exact ⟨floor_bound _ bounds.1, by nlinarith only [ce,h1,Nat.cast_le (α:=ℝ).mpr bounds.2]⟩

end LongTails.Proofs.LogisticTargetLoss
