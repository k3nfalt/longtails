import LongTails.Proofs.LogisticTargetComplexity
import LongTails.Proofs.SeparableLogisticDimension
import LongTails.Theorems.LogisticTargetLoss
import LongTails.Theorems.LogisticTargetLossLowerBound
import LongTails.Theorems.LogisticTargetLossRefined
import LongTails.Theorems.LogisticTargetLossRefinedLowerBound

open Real OracleTemplate
open LongTails.Proofs.SeparableLogisticSquare

namespace LongTails.Proofs.LogisticTargetLoss

lemma table {p : Params} (hp : spec.valid p) :
    let q : LongTails.Setups.SeparableLogisticLossGD.Params := ⟨p.n, p.n, p.ε, p.γ, p.R⟩
    OracleTemplate.LogisticTargetLossLowerBound.budget q (0 : Fin 1) ≤ optimal p ∧
      optimal p ≤ OracleTemplate.LogisticTargetLoss.budget q (0 : Fin 1) :=
  bracket
    (SeparableLogisticDimension.square_lower OracleTemplate.LogisticTargetLossLowerBound.result)
    (SeparableLogisticDimension.square_upper OracleTemplate.LogisticTargetLoss.result) hp

lemma refined_table {p : Params} (hp : spec.valid p) :
    let q : LongTails.Setups.SeparableLogisticLossGD.Params := ⟨p.n, p.n, p.ε, p.γ, p.R⟩
    OracleTemplate.LogisticTargetLossRefinedLowerBound.budget q (0 : Fin 1) ≤ optimal p ∧
      optimal p ≤ OracleTemplate.LogisticTargetLossRefined.budget q (0 : Fin 1) :=
  bracket
    (SeparableLogisticDimension.square_lower
      OracleTemplate.LogisticTargetLossRefinedLowerBound.result)
    (SeparableLogisticDimension.square_upper OracleTemplate.LogisticTargetLossRefined.result) hp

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
  obtain ⟨lo,hi⟩ := refined_table hp
  simp only [OracleTemplate.LogisticTargetLossRefinedLowerBound.budget, OracleTemplate.LogisticTargetLossRefined.budget,
    ite_eq_left coarse] at lo hi
  have he := hp.2.2.1
  have eu := hp.2.2.2.1
  have nn : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have cp : 0 ≤ c := sq_nonneg _
  have dp : 0 ≤ Δ := sub_nonneg.mpr eu.le
  have m1 : 1 ≤ M := le_min nn ((le_div_iff₀ he).mpr (by
    linarith only [(logs he eu).1,eu,log_two_lt_d9]))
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

open LongTails.Proofs.LogisticTargetMisses
open LongTails.Proofs.SeparableLogisticExecution

lemma fixed_step_upper {p : Params} (hp : spec.valid p) :
    let H := 1/sqrt p.ε
    let h := max (p.n:ℝ) H
    optimal p ≤ ⌈2144*(p.R/p.γ)^2*h⌉₊ := by
  intro H h
  have ⟨_, _, ep, _, gp, gr⟩ := hp
  have rp := gp.trans_le gr
  have hn : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hh : (p.n:ℝ) ≤ h := le_max_left _ _
  have hpos : 0 < h := lt_of_lt_of_le zero_lt_one (hn.trans hh)
  apply Nat.sInf_le (s := {K | sufficient p K})
  exact ⟨h/p.R^2, by positivity, fun I =>
    LongTails.Proofs.LogisticTargetDistance.descent I gp ep hn hh (le_max_right _ _)⟩

lemma fine_exponential_upper {p : Params} (hp : spec.valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) (small : (p.R/p.γ)^2 < 1/sqrt p.ε) :
    let L := log (1/sqrt p.ε)
    optimal p ≤ ⌈2144*exp (2*L)⌉₊ := by
  intro L
  have hH : 0 < 1/sqrt p.ε := lt_of_le_of_lt (Nat.cast_nonneg _) fine
  have eq : exp (2*L) = (1/sqrt p.ε)^2 := by
    rw [two_mul, exp_add, sq, exp_log hH]
  rw [eq]
  have hit := fixed_step_upper hp
  simp only [max_eq_right fine.le] at hit
  apply hit.trans (Nat.ceil_mono _)
  rw [sq (1/sqrt p.ε), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small.le (by norm_num : (0:ℝ) ≤ 2144)) hH.le

lemma fine_counts {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε) :
    let c := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    optimal p ≤ min ⌈2144*c*H⌉₊ (min (rankCount p) (sampleCount p)) := by
  intro c H
  obtain ⟨I⟩ := instance_exists hp
  have hit (η : ℝ) (N : ℕ) (all : ∀ J : Instance p, 0 < η ∧
      loss J.val ((stoppedStep J.val η)^[N] 0) ≤ p.ε) : optimal p ≤ N := by
    apply Nat.sInf_le (s := {K | sufficient p K})
    exact ⟨η, (all I).1, fun J => (stopped_iff J η N).mp (all J).2⟩
  exact le_min (by simpa only [max_eq_right fine.le] using fixed_step_upper hp)
    (le_min (hit (rankStep p) _ (fun J => (fine_hits hp fine J).2.1))
      (hit (sampleRate p) _ (fun J => (fine_hits hp fine J).2.2)))

lemma combined_lower {p : Params} (hp : spec.valid p) :
    let q : LongTails.Setups.SeparableLogisticLossGD.Params := ⟨p.n, p.n, p.ε, p.γ, p.R⟩
    max (LogisticTargetLossLowerBound.budget q (0 : Fin 1))
      (LogisticTargetLossRefinedLowerBound.budget q (0 : Fin 1)) ≤ optimal p :=
  max_le (table hp).1 (refined_table hp).1

lemma middle_constants {p : Params} (hp : spec.valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) (hn : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.n:ℝ))
    (gate : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.R/p.γ)^2)
    (band : (p.R/p.γ)^2 < min ((log (1/sqrt p.ε))^3) (1/sqrt p.ε)) :
    let L := log (1/sqrt p.ε)
    exp (L/2) ≤ (optimal p : ℝ) ∧ (optimal p : ℝ) ≤ exp (2*L) := by
  intro L
  obtain ⟨lo,hi⟩ := refined_table hp
  simp only [OracleTemplate.LogisticTargetLossRefinedLowerBound.budget, OracleTemplate.LogisticTargetLossRefined.budget,
    ite_eq_right fine.not_ge, ite_eq_left hn, ite_eq_right gate.not_gt, ite_eq_left band] at lo hi
  refine ⟨(Nat.lt_floor_add_one _).le.trans (by exact_mod_cast lo), (Nat.cast_le.mpr hi).trans ?_⟩
  exact Nat.floor_le (exp_pos _).le

private lemma floor_bound (x : ℝ) {k : ℕ} (h : ⌊x⌋₊+1 ≤ k) : x ≤ (k:ℝ) :=
  (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast h)

lemma rank_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (kn : (p.R/p.γ)^2 ≤ (p.n:ℝ)) (kg : (p.R/p.γ)^2 < (2:ℝ)^91*log (1/sqrt p.ε)) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    exp (c/2^99)/2 ≤ (optimal p:ℝ) ∧ (optimal p:ℝ) ≤ 5*n*c + (4+8*L/c)^(c+1) := by
  intro c n L
  have nc : 0 < n := by dsimp only [n]; exact_mod_cast p.n.pos
  have cp : 0 < c := by have h : 64 ≤ c := hp.2.1; linarith
  have l1 : 1 ≤ L := (precision hp.2.2.1 hp.1 fine).1
  have bounds : ⌊exp (c/2^99)/2⌋₊ + 1 ≤ optimal p ∧
      optimal p ≤ min ⌊5*n*c + (4+8*L/c)^(c+1)⌋₊
        ⌊5*n*c + c^2*(3+22*c*(L+log c)/(n-2))^((p.n : ℕ)-2)⌋₊ := by
    have h := refined_table hp
    by_cases hn : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.n:ℝ)
    · simp only [OracleTemplate.LogisticTargetLossRefinedLowerBound.budget, OracleTemplate.LogisticTargetLossRefined.budget,
        ite_eq_right fine.not_ge, ite_eq_left hn, ite_eq_left kg] at h
      exact ⟨(Nat.succ_le_succ (le_max_left _ _)).trans h.1,h.2⟩
    · simp only [OracleTemplate.LogisticTargetLossRefinedLowerBound.budget, OracleTemplate.LogisticTargetLossRefined.budget,
        ite_eq_right fine.not_ge, ite_eq_right hn, ite_eq_left kn] at h
      exact ⟨(Nat.succ_le_succ (le_max_left _ _)).trans h.1,h.2⟩
  exact ⟨floor_bound _ bounds.1, (Nat.cast_le.mpr (bounds.2.trans (min_le_left _ _))).trans
    (Nat.floor_le (by positivity))⟩

lemma sample_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hn : (p.n:ℝ) < (2:ℝ)^91*log (1/sqrt p.ε)) (nk : (p.n:ℝ) < (p.R/p.γ)^2) (kh : (p.R/p.γ)^2 < 1/sqrt p.ε) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    exp (n/2^99)/2 ≤ (optimal p:ℝ) ∧
      (optimal p:ℝ) ≤ 5*n*c + c^2*(3+22*c*(L+log c)/(n-2))^((p.n : ℕ)-2) := by
  intro c n L
  obtain ⟨lo,hi⟩ := refined_table hp
  simp only [OracleTemplate.LogisticTargetLossRefinedLowerBound.budget, OracleTemplate.LogisticTargetLossRefined.budget,
    ite_eq_right fine.not_ge, ite_eq_right hn.not_ge, ite_eq_right nk.not_ge, ite_eq_left kh] at lo hi
  have l1 : 1 ≤ L := (precision hp.2.2.1 hp.1 fine).1
  have nc : 0 < n := by dsimp only [n]; exact_mod_cast p.n.pos
  have cp : 0 < c := by have h : 64 ≤ c := hp.2.1; linarith
  have lc : 0 ≤ log c := log_nonneg (by have h : 64 ≤ c := hp.2.1; linarith)
  have n2 : 0 < n-2 := by
    have h : (5:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hp.1
    linarith
  exact ⟨floor_bound _ ((Nat.succ_le_succ ((le_max_left _ _).trans (le_max_left _ _))).trans lo),
    (Nat.cast_le.mpr (hi.trans (min_le_left _ _))).trans (Nat.floor_le (by positivity))⟩

lemma linear_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (h : 1/sqrt p.ε ≤ (p.R/p.γ)^2 ∨
      2^91*log (1/sqrt p.ε) ≤ (p.n:ℝ) ∧
      max (2^91*log (1/sqrt p.ε)) ((log (1/sqrt p.ε))^3) ≤ (p.R/p.γ)^2) :
    let c := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    let A := if H ≤ c then 2^720 else 2^18000*exp (3*2^42)
    c*H/A ≤ (optimal p:ℝ) ∧ (optimal p:ℝ) ≤ 2145*c*H := by
  intro c H A
  let G := 2^91*log H
  let B := min ((log H)^3) H
  have bounds : ⌊c*H/A⌋₊+1 ≤ optimal p ∧ optimal p ≤ ⌈2144*c*H⌉₊ := by
    have z := refined_table hp
    by_cases big : H ≤ c
    · have outside : ¬ c < B := not_lt.mpr ((min_le_right ..).trans big)
      by_cases hn : G ≤ (p.n:ℝ)
      · have hk : ¬ c < G := not_lt.mpr (hn.trans (fine.le.trans big))
        dsimp only [G, B, H, c] at hn hk big outside
        simpa only [A, H, c, OracleTemplate.LogisticTargetLossRefinedLowerBound.budget, OracleTemplate.LogisticTargetLossRefined.budget, ite_eq_right fine.not_ge, ite_eq_left hn,
          ite_eq_right hk, ite_eq_right outside, ite_eq_right big.not_gt, ite_eq_left big] using z
      · have hk : ¬ c ≤ (p.n:ℝ) := (fine.trans_le big).not_ge
        dsimp only [G, H, c] at hn hk big
        simpa only [A, H, c, OracleTemplate.LogisticTargetLossRefinedLowerBound.budget, OracleTemplate.LogisticTargetLossRefined.budget, ite_eq_right fine.not_ge, ite_eq_right hn,
          ite_eq_right hk, ite_eq_right big.not_gt, ite_eq_left big] using z
    · obtain ⟨hn, hc⟩ := h.resolve_left big
      have outside : ¬ c < B := not_lt.mpr ((min_le_left ..).trans ((le_max_right ..).trans hc))
      have hk : ¬ c < G := not_lt.mpr ((le_max_left ..).trans hc)
      dsimp only [G, B, H, c] at hk outside big
      simpa only [A, H, c, OracleTemplate.LogisticTargetLossRefinedLowerBound.budget, OracleTemplate.LogisticTargetLossRefined.budget, ite_eq_right fine.not_ge, ite_eq_left hn,
        ite_eq_right hk, ite_eq_right outside, ite_eq_left (lt_of_not_ge big), ite_eq_right big] using z
  have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hc : 64 ≤ c := hp.2.1
  have h1 := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ c) (n1.trans fine.le)
  have ce := Nat.ceil_lt_add_one (show 0 ≤ 2144*c*H by nlinarith only [h1])
  exact ⟨floor_bound _ bounds.1, by nlinarith only [ce,h1,Nat.cast_le (α:=ℝ).mpr bounds.2]⟩

end LongTails.Proofs.LogisticTargetLoss
