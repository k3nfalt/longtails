import LongTails.Proofs.LogisticTargetComplexity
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
  change optimal p ≤ ⌈2^17*c*Δ*M⌉₊ at hi
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2^17*c*Δ*M by positivity)
  nlinarith only [Nat.cast_le (α:=ℝ).mpr hi, ceil]

lemma fine_bounds {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε) :
    let c := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    let L := log H
    let x := min c (p.n:ℝ)
    let D := if H ≤ c then c*H/2^720
      else if 2^91*L ≤ x then
        if c < L^3 then exp (L/2) else c*H/exp (2^44)
      else exp (x/2^99)/2
    ⌊D⌋₊ + 1 ≤ optimal p ∧ optimal p ≤ ⌈2144*c*H⌉₊ := by
  intro c H L x D
  obtain ⟨I⟩ := instance_exists hp
  have ⟨_, _, ep, eu, gp, _⟩ := hp
  have good : sufficient p ⌈2144*c*H⌉₊ := by
    refine ⟨_, (high_hit I ep eu gp fine.le).1, fun J => ?_⟩
    exact (stopped_iff J _ _).mp (high_hit J ep eu gp fine.le).2
  refine ⟨?_, Nat.sInf_le (s := {K | sufficient p K}) good⟩
  have hit : sufficient p (optimal p) := Nat.sInf_mem (s := {K | sufficient p K}) ⟨_, good⟩
  obtain ⟨η, hη, all⟩ := hit
  by_contra! h
  have ht := Nat.le_of_lt_succ h
  have miss : ∃ J : Instance p, p.ε < loss J.val ((SeparableLogisticExecution.stoppedStep J.val η)^[optimal p] 0) := by
    dsimp only [D] at ht
    by_cases big : H ≤ c
    · rw [ite_eq_left big] at ht
      exact large_hard hp fine big hη _ ht
    rw [ite_eq_right big] at ht
    by_cases gate : 2^91*L ≤ x
    · rw [ite_eq_left gate] at ht
      obtain ⟨hc, hn⟩ := le_min_iff.mp gate
      by_cases band : c < L^3
      · rw [ite_eq_left band] at ht
        exact middle_scale hp fine hn hc band hη _ ht
      rw [ite_eq_right band] at ht
      exact cubic_hard hp fine hn (max_le hc (le_of_not_gt band)) (lt_of_not_ge big) hη _ ht
    rw [ite_eq_right gate] at ht
    exact proportional_hard hp fine (min_le_right ..) (min_le_left ..) (le_of_not_ge gate) hη _ ht
  obtain ⟨J, bad⟩ := miss
  exact bad.not_ge ((stopped_iff J η _).mpr (all J))

lemma middle_constants {p : Params} (hp : spec.valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) (hn : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.n:ℝ))
    (gate : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.R/p.γ)^2)
    (band : (p.R/p.γ)^2 < min ((log (1/sqrt p.ε))^3) (1/sqrt p.ε)) :
    let H := 1/sqrt p.ε
    let L := log H
    exp (L/2) ≤ (optimal p : ℝ) ∧ (optimal p : ℝ) ≤ 2145*exp (2*L) := by
  intro H L
  obtain ⟨lo,hi⟩ := fine_bounds hp fine
  obtain ⟨cube, room⟩ := lt_min_iff.mp band
  rw [ite_eq_right room.not_ge, ite_eq_left (le_min gate hn), ite_eq_left cube] at lo
  constructor
  · exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast lo)
  have hH : 1 ≤ H := by
    have hn1 : 1 ≤ (p.n : ℝ) := by exact_mod_cast p.n.pos
    exact hn1.trans fine.le
  have cap : (p.R/p.γ)^2 ≤ H := (lt_min_iff.mp band).2.le
  change optimal p ≤ ⌈2144*(p.R/p.γ)^2*H⌉₊ at hi
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ 2144*(p.R/p.γ)^2*H by positivity)
  rw [two_mul, exp_add, show exp L = H from exp_log (zero_lt_one.trans_le hH)]
  nlinarith only [Nat.cast_le (α:=ℝ).mpr hi, ceil, one_le_mul_of_one_le_of_one_le hH hH,
    mul_le_mul_of_nonneg_right cap (zero_le_one.trans hH)]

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
    exp (c/2^99)/2 ≤ (optimal p:ℝ) ∧
      (optimal p:ℝ) ≤ exp ((c+4)*(9*log 2+log n+log c+log (1+L))) := by
  intro c n L
  have l1 : 1 ≤ L := (precision hp.2.2.1 hp.1 fine).1
  have nc : 0 < n := by dsimp only [n]; exact_mod_cast p.n.pos
  have cp : 0 < c := by have h : 64 ≤ c := hp.2.1; linarith
  have bounds : ⌊exp (c/2^99)/2⌋₊ + 1 ≤ optimal p ∧
      optimal p ≤ ⌊exp ((c+4)*log (512*n*c*(1+L)))⌋₊ := by
    have h := table hp
    by_cases hn : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.n:ℝ)
    · simpa only [OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget,
        ite_eq_right fine.not_ge, ite_eq_left hn, ite_eq_left kg] using h
    · simpa only [OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget,
        ite_eq_right fine.not_ge, ite_eq_right hn, ite_eq_left kn] using h
  rw [← log_size nc cp (by linarith)]
  exact ⟨floor_bound _ bounds.1, (Nat.cast_le.mpr bounds.2).trans (Nat.floor_le (exp_pos _).le)⟩

lemma sample_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hn : (p.n:ℝ) < (2:ℝ)^91*log (1/sqrt p.ε)) (nk : (p.n:ℝ) < (p.R/p.γ)^2) (kh : (p.R/p.γ)^2 < 1/sqrt p.ε) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    exp (n/2^99)/2 ≤ (optimal p:ℝ) ∧
      (optimal p:ℝ) ≤ exp ((2*n+4)*(9*log 2+log n+log c+log (1+L))) := by
  intro c n L
  obtain ⟨lo,hi⟩ := table hp
  simp only [OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget,
    ite_eq_right fine.not_ge, ite_eq_right hn.not_ge, ite_eq_right nk.not_ge, ite_eq_left kh] at lo hi
  have l1 : 1 ≤ L := (precision hp.2.2.1 hp.1 fine).1
  have nc : 0 < n := by dsimp only [n]; exact_mod_cast p.n.pos
  have cp : 0 < c := by have h : 64 ≤ c := hp.2.1; linarith
  rw [← log_size nc cp (by linarith)]
  exact ⟨floor_bound _ lo, (Nat.cast_le.mpr hi).trans (Nat.floor_le (exp_pos _).le)⟩

lemma linear_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (h : 1/sqrt p.ε ≤ (p.R/p.γ)^2 ∨
      2^91*log (1/sqrt p.ε) ≤ (p.n:ℝ) ∧
      max (2^91*log (1/sqrt p.ε)) ((log (1/sqrt p.ε))^3) ≤ (p.R/p.γ)^2) :
    let c := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    let A := if H ≤ c then 2^720 else exp (2^44)
    c*H/A ≤ (optimal p:ℝ) ∧ (optimal p:ℝ) ≤ 2145*c*H := by
  intro c H A
  obtain ⟨lo,hi⟩ := fine_bounds hp fine
  have bound : ⌊c*H/A⌋₊+1 ≤ optimal p := by
    by_cases big : 1/sqrt p.ε ≤ (p.R/p.γ)^2
    · simpa only [A, H, c, ite_eq_left big] using lo
    obtain ⟨hn, hc⟩ := h.resolve_left big
    obtain ⟨gate, cube⟩ := max_le_iff.mp hc
    simpa only [A, H, c, ite_eq_right big, ite_eq_left (le_min gate hn), ite_eq_right cube.not_gt] using lo
  have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hc : 64 ≤ c := hp.2.1
  have h1 := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ c) (n1.trans fine.le)
  have ce := Nat.ceil_lt_add_one (show 0 ≤ 2144*c*H by nlinarith only [h1])
  exact ⟨floor_bound _ bound, by nlinarith only [ce,h1,Nat.cast_le (α:=ℝ).mpr hi]⟩

end LongTails.Proofs.LogisticTargetLoss
