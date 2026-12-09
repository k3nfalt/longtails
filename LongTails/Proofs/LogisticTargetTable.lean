import LongTails.Proofs.LogisticTargetComplexity
import LongTails.Proofs.LogisticTargetCounting
import LongTails.Proofs.SeparableLogisticPaddedBounds
import LongTails.Theorems.LogisticTargetLow
import LongTails.Theorems.LogisticTargetLowLowerBound
import LongTails.Theorems.LogisticTargetRank
import LongTails.Theorems.LogisticTargetRankLowerBound
import LongTails.Theorems.LogisticTargetMiddle
import LongTails.Theorems.LogisticTargetMiddleLowerBound
import LongTails.Theorems.LogisticTargetCubic
import LongTails.Theorems.LogisticTargetCubicLowerBound
import LongTails.Theorems.LogisticTargetLarge
import LongTails.Theorems.LogisticTargetLargeLowerBound
import LongTails.Theorems.LogisticTargetFewRank
import LongTails.Theorems.LogisticTargetFewRankLowerBound
import LongTails.Theorems.LogisticTargetFewSamples
import LongTails.Theorems.LogisticTargetFewSamplesLowerBound
import LongTails.Theorems.LogisticTargetFewLarge
import LongTails.Theorems.LogisticTargetFewLargeLowerBound

open Real OracleTemplate
open LongTails.Setups.SeparableLogisticLossGD hiding spec
open LongTails.Setups.LogisticTargetLoss

namespace LongTails.Proofs.LogisticTargetLoss

noncomputable def upperBudget : Regime → Params → Fin 1 → ℕ
  | .low => OracleTemplate.LogisticTargetLow.budget
  | .rank => OracleTemplate.LogisticTargetRank.budget
  | .middle => OracleTemplate.LogisticTargetMiddle.budget
  | .cubic => OracleTemplate.LogisticTargetCubic.budget
  | .large => OracleTemplate.LogisticTargetLarge.budget
  | .fewRank => OracleTemplate.LogisticTargetFewRank.budget
  | .fewSamples => OracleTemplate.LogisticTargetFewSamples.budget
  | .fewLarge => OracleTemplate.LogisticTargetFewLarge.budget

noncomputable def lowerBudget : Regime → Params → Fin 1 → ℕ
  | .low => OracleTemplate.LogisticTargetLowLowerBound.budget
  | .rank => OracleTemplate.LogisticTargetRankLowerBound.budget
  | .middle => OracleTemplate.LogisticTargetMiddleLowerBound.budget
  | .cubic => OracleTemplate.LogisticTargetCubicLowerBound.budget
  | .large => OracleTemplate.LogisticTargetLargeLowerBound.budget
  | .fewRank => OracleTemplate.LogisticTargetFewRankLowerBound.budget
  | .fewSamples => OracleTemplate.LogisticTargetFewSamplesLowerBound.budget
  | .fewLarge => OracleTemplate.LogisticTargetFewLargeLowerBound.budget

lemma table (row : Regime) {p : Params} (hp : (spec row).valid p) :
    lowerBudget row p 0 + 1 ≤ optimal p ∧ optimal p ≤ upperBudget row p 0 := by
  cases row with
  | low =>
    exact bracket (row := .low) OracleTemplate.LogisticTargetLowLowerBound.result
      OracleTemplate.LogisticTargetLow.result hp
  | rank =>
    exact bracket (row := .rank) OracleTemplate.LogisticTargetRankLowerBound.result
      OracleTemplate.LogisticTargetRank.result hp
  | middle =>
    exact bracket (row := .middle) OracleTemplate.LogisticTargetMiddleLowerBound.result
      OracleTemplate.LogisticTargetMiddle.result hp
  | cubic =>
    exact bracket (row := .cubic) OracleTemplate.LogisticTargetCubicLowerBound.result
      OracleTemplate.LogisticTargetCubic.result hp
  | large =>
    exact bracket (row := .large) OracleTemplate.LogisticTargetLargeLowerBound.result
      OracleTemplate.LogisticTargetLarge.result hp
  | fewRank =>
    exact bracket (row := .fewRank) OracleTemplate.LogisticTargetFewRankLowerBound.result
      OracleTemplate.LogisticTargetFewRank.result hp
  | fewSamples =>
    exact bracket (row := .fewSamples) OracleTemplate.LogisticTargetFewSamplesLowerBound.result
      OracleTemplate.LogisticTargetFewSamples.result hp
  | fewLarge =>
    exact bracket (row := .fewLarge) OracleTemplate.LogisticTargetFewLargeLowerBound.result
      OracleTemplate.LogisticTargetFewLarge.result hp

lemma valid_of_parameters {row : Regime} {p : Params} (hn : 5 ≤ (p.n : ℕ)) (ep : 0 < p.ε)
    (eu : p.ε < log 2) (gp : 0 < p.γ) (gr : p.γ ≤ p.R) (hc : 64 ≤ (p.R/p.γ)^2)
    (regime : inRegime row p) : (spec row).valid p :=
  ⟨⟨⟨ep,gp,SeparableLogisticPaddedBounds.inhabited p (by omega) gp gr⟩,eu⟩,hn,hc,regime⟩

lemma covers (p : Params) : ∃ row : Regime, inRegime row p := by
  let n : ℝ := p.n
  let c := (p.R/p.γ)^2
  let H := 1/sqrt p.ε
  let L := log H
  rcases le_or_gt H n with h | h
  · exact ⟨.low,h⟩
  rcases le_or_gt (threshold*L) n with hn | hn
  · rcases le_or_gt H c with hc | hc
    · exact ⟨.large,h,hn,hc⟩
    rcases lt_or_ge c (threshold*L) with hr | hr
    · exact ⟨.rank,h,hn,hr⟩
    rcases lt_or_ge c (L^3) with h3 | h3
    · exact ⟨.middle,h,hn,hr,lt_min h3 hc⟩
    · exact ⟨.cubic,h,hn,max_le hr h3,hc⟩
  · rcases le_or_gt H c with hc | hc
    · exact ⟨.fewLarge,h,hn,hc⟩
    rcases le_or_gt c n with hr | hr
    · exact ⟨.fewRank,h,hn,hr⟩
    · exact ⟨.fewSamples,h,hn,hr,hc⟩

lemma accuracy_boundary {p : Params} (ep : 0 < p.ε) :
    1/sqrt p.ε ≤ (p.n : ℝ) ↔ 1/(p.n : ℝ)^2 ≤ p.ε := by
  have np : (0 : ℝ) < p.n := by exact_mod_cast p.n.pos
  rw [div_le_iff₀ (sqrt_pos.mpr ep), div_le_iff₀ (sq_pos_of_pos np)]
  have square := sq_le_sq₀ (show (0:ℝ) ≤ 1 by norm_num) (mul_nonneg np.le (sqrt_nonneg p.ε))
  rw [one_pow,mul_pow,sq_sqrt ep.le,mul_comm ((p.n:ℝ)^2)] at square
  exact square.symm

lemma low_constants {p : Params} (hp : (spec .low).valid p) :
    let c := (p.R/p.γ)^2
    let Δ := log 2-p.ε
    let M := min (p.n:ℝ) (log (2/p.ε)/p.ε)
    (1+c*Δ*M)/2^43 ≤ (optimal p : ℝ) ∧ (optimal p : ℝ) ≤ 2^17*(1+c*Δ*M) := by
  intro c Δ M
  obtain ⟨lo,hi⟩ := table .low hp
  have he := hp.1.1.1
  have eu := hp.1.2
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

lemma middle_constants {p : Params} (hp : (spec .middle).valid p) :
    let c := (p.R/p.γ)^2
    exp (c^(1/3:ℝ)/2)/2^18000 ≤ (optimal p : ℝ) ∧ (optimal p : ℝ) ≤ exp (2*c+10) := by
  intro c
  let L := log (1/sqrt p.ε)
  obtain ⟨lo,hi⟩ := table .middle hp
  obtain ⟨fine, _, gate, band⟩ := hp.2.2.2
  change 2^91*L ≤ c at gate
  have cp : 0 ≤ c := sq_nonneg _
  have l1 : 1 ≤ L := (precision hp.1.1.1 hp.2.1 fine).1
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
    have hpH : 0 < H := one_div_pos.mpr (sqrt_pos.mpr hp.1.1.1)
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

lemma rank_constants {row : Regime} (hr : row = .rank ∨ row = .fewRank)
    {p : Params} (hp : (spec row).valid p) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    exp (c/2^94)/2^18000 ≤ (optimal p:ℝ) ∧
      (optimal p:ℝ) ≤ exp ((c+4)*(9*log 2+log n+log c+log (1+L))) := by
  intro c n L
  have fine : n < 1/sqrt p.ε := by rcases hr with rfl | rfl <;> exact hp.2.2.2.1
  have l1 : 1 ≤ L := (precision hp.1.1.1 hp.2.1 fine).1
  have nc : 0 < n := by dsimp only [n]; exact_mod_cast p.n.pos
  have cp : 0 < c := by have h : 64 ≤ c := hp.2.2.1; linarith
  obtain ⟨lo,hi⟩ := table row hp
  have count := rank_count hp.1.1.1 hp.2.1 fine hp.2.2.1
  change _ ≤ exp ((c+4)*log (512*n*c*(1+L))) at count
  rw [log_size nc cp (by linarith)] at count
  rcases hr with rfl | rfl <;> constructor
  all_goals first
    | exact floor_bound _ lo
    | exact (Nat.cast_le.mpr hi).trans count

lemma sample_constants {p : Params} (hp : (spec .fewSamples).valid p) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    exp (n/2^94)/2^18000 ≤ (optimal p:ℝ) ∧
      (optimal p:ℝ) ≤ exp ((2*n+4)*(9*log 2+log n+log c+log (1+L))) := by
  intro c n L
  obtain ⟨lo,hi⟩ := table .fewSamples hp
  obtain ⟨I⟩ := hp.1.1.2.2
  have gp := hp.1.1.2.1
  have rp := (SeparableLogisticNormalization.rows_scaled I gp).1
  have fine := hp.2.2.2.1
  have l1 : 1 ≤ L := (precision hp.1.1.1 hp.2.1 fine).1
  have nc : 0 < n := by dsimp only [n]; exact_mod_cast p.n.pos
  have cp : 0 < c := by have h : 64 ≤ c := hp.2.2.1; linarith
  have count := sample_count hp.1.1.1 gp rp hp.2.1 fine hp.2.2.1
  change _ ≤ exp ((2*n+4)*log (512*n*c*(1+L))) at count
  rw [log_size nc cp (by linarith)] at count
  constructor
  · exact floor_bound _ lo
  · exact (Nat.cast_le.mpr hi).trans count

lemma linear_constants {row : Regime} (hr : row = .cubic ∨ row = .large ∨ row = .fewLarge)
    {p : Params} (hp : (spec row).valid p) :
    let c := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    let A := match row with
      | .cubic => 2^18000*exp (3*2^42)
      | _ => exp (10^34)
    c*H/A ≤ (optimal p:ℝ) ∧ (optimal p:ℝ) ≤ 2145*c*H := by
  intro c H A
  have fine : (p.n:ℝ) < H := by rcases hr with rfl | rfl | rfl <;> exact hp.2.2.2.1
  have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hc : 64 ≤ c := hp.2.2.1
  have h1 := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ c) (n1.trans fine.le)
  have ce := Nat.ceil_lt_add_one (show 0 ≤ 2144*c*H by nlinarith only [h1])
  obtain ⟨lo,hi⟩ := table row hp
  rcases hr with rfl | rfl | rfl <;> constructor
  all_goals first
    | exact floor_bound _ lo
    | change optimal p ≤ ⌈2144*c*H⌉₊ at hi
      nlinarith only [ce,h1,Nat.cast_le (α:=ℝ).mpr hi]

end LongTails.Proofs.LogisticTargetLoss
