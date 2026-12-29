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
  obtain ⟨lo,hi⟩ := table hp
  simp only [OracleTemplate.LogisticTargetLossLowerBound.budget, OracleTemplate.LogisticTargetLoss.budget,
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
  exact ⟨h/p.R^2, 0, by positivity, fun I =>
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
    exact ⟨η, 0, (all I).1, fun J => (stopped_iff J η N 0).mp (all J).2⟩
  exact le_min (by simpa only [max_eq_right fine.le] using fixed_step_upper hp)
    (le_min (hit (rankStep p) _ (fun J => (fine_hits hp fine J).2.1))
      (hit (sampleRate p) _ (fun J => (fine_hits hp fine J).2.2)))

lemma combined_lower {p : Params} (hp : spec.valid p) :
    let q : LongTails.Setups.SeparableLogisticLossGD.Params := ⟨p.n, p.n, p.ε, p.γ, p.R⟩
    max (LogisticTargetLossLowerBound.budget q (0 : Fin 1))
      (LogisticTargetLossRefinedLowerBound.budget q (0 : Fin 1)) ≤ optimal p :=
  max_le (table hp).1 (refined_table hp).1

private lemma attains {p : Params} (hp : spec.valid p) : sufficient p (optimal p) := by
  let H := 1/sqrt p.ε
  let h := max (p.n:ℝ) H
  have ⟨_,_,ep,_,gp,gr⟩ := hp
  have rp := gp.trans_le gr
  have hn : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hpos : 0 < h := zero_lt_one.trans_le (hn.trans (le_max_left ..))
  have nonempty : ∃ k, sufficient p k :=
    ⟨_, h/p.R^2, 0, by positivity, fun I =>
      LongTails.Proofs.LogisticTargetDistance.descent I gp ep hn (le_max_left ..) (le_max_right ..)⟩
  exact Nat.sInf_mem (s:={k | sufficient p k}) nonempty

private lemma log_ceil {x y : ℝ} (xp : 0 < x) (large : 1 ≤ y) (hit : x ≤ ⌈y⌉₊) :
    log x ≤ log 2+log y := by
  have yp := zero_lt_one.trans_le large
  rw [← log_mul (by norm_num) yp.ne']
  exact log_le_log xp (by linarith only [hit,large,Nat.ceil_lt_add_one yp.le])

lemma logarithmic_scale {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε) :
    let n := (p.n:ℝ)
    let κ := (p.R/p.γ)^2
    let L := log (1/sqrt p.ε)
    let A := κ*log (2+L/κ)
    let B := min L (n*log (2+(κ+L)/n))
    let R := log (n*κ)+min A B
    R/2500 ≤ log (optimal p) ∧ log (optimal p) ≤ 32*R := by
  intro n κ L A B R
  let H := 1/sqrt p.ε
  obtain ⟨η,w₀,hη,hit⟩ := attains hp
  have ⟨two,lower⟩ := logarithmic_misses hp fine hη (t:=optimal p) (by
    rintro ⟨I,fail⟩
    obtain ⟨J,hJ⟩ := SeparableLogisticDimension.rotate I w₀ hp.2.2.2.2.1
    rw [← hJ] at fail
    exact fail.not_ge ((stopped_iff J _ _ w₀).mpr (hit J)))
  refine ⟨by linarith only [lower],?_⟩
  have tp : (0:ℝ) < optimal p := by linarith
  have ep := hp.2.2.1
  have hn : 5 ≤ n := by unfold n; exact_mod_cast hp.1
  have hc : 64 ≤ κ := hp.2.1
  have hl : 1 ≤ L := (precision ep hp.1 fine).1
  have kp : 0 < κ := by linarith
  have np : 0 < n := by linarith
  have lp : 0 < L := by linarith
  have nn : 0 ≤ log n := log_nonneg (by linarith)
  have kh : log 2 ≤ log κ := log_le_log (by norm_num) (by linarith)
  have ap : 0 ≤ A := mul_nonneg kp.le (log_nonneg (by linarith only [div_pos lp kp]))
  have bp : 0 ≤ B := le_min lp.le
    (mul_nonneg np.le (log_nonneg (by linarith only [div_pos (add_pos kp lp) np])))
  have counts := fine_counts hp fine
  unfold R
  rw [log_mul np.ne' kp.ne']
  by_cases high : κ < H
  · rcases le_total A B with h | h
    · rw [min_eq_left h]
      have short := counts.trans ((min_le_right ..).trans (min_le_left ..))
      have cap := (Nat.cast_le (α:=ℝ) |>.mpr short).trans ((LogisticTargetMisses.rank_count ep hp.1 fine hc).trans
        (rank_rate hn hc hl).1)
      have a := (log_le_iff_le_exp tp).mpr cap
      linarith only [a,ap,nn,kh,log_two_gt_d9]
    rw [min_eq_right h]
    obtain ⟨I⟩ := instance_exists hp
    have best : optimal p ≤ min (sampleCount p) (min (visitCount p) ⌈2144*κ*H⌉₊) := by
      apply Nat.sInf_le (s := {K | sufficient p K})
      exact ⟨bestStep p,0,(best_hit hp fine I le_rfl).1,fun J =>
        (stopped_iff J _ _ 0).mp (best_hit hp fine J le_rfl).2⟩
    have vis := (best.trans (min_le_right ..)).trans (visits_rate hp fine high)
    have hlog := log_ceil tp (one_le_exp (show 0 ≤ 32*B by positivity)) (Nat.cast_le.mpr vis)
    rw [log_exp] at hlog
    linarith only [hlog,nn,kh,log_two_gt_d9]
  have hh : 0 < H := by unfold H; positivity
  have bound : 1 ≤ 2144*κ*H := by nlinarith only [np,hn,hc,fine]
  have a := log_ceil tp bound (Nat.cast_le.mpr (counts.trans (min_le_left ..)))
  rw [log_mul (by positivity) hh.ne',log_mul (by norm_num) kp.ne'] at a
  have c := log_le_log (by norm_num : (0:ℝ) < 2144) (by norm_num : (2144:ℝ) ≤ 2^12)
  rw [log_pow] at c
  push_cast at c
  linarith only [a,c,log_le_log hh (le_of_not_gt high),nn,kh,log_two_gt_d9,le_min ap bp]

private lemma last_miss {p : Params} (hp : spec.valid p) {x : ℝ}
    (miss : ∀ η : ℝ, 0 < η → ∀ t : ℕ, t ≤ ⌊x⌋₊ →
      ∃ I : Hard p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0)) :
    x ≤ (optimal p:ℝ) := by
  obtain ⟨η,w₀,hη,hit⟩ := attains hp
  by_contra! small
  obtain ⟨I,fail⟩ := miss η hη _ (Nat.le_floor small.le)
  obtain ⟨J,hJ⟩ := SeparableLogisticDimension.rotate I w₀ hp.2.2.2.2.1
  rw [← hJ] at fail
  exact fail.not_ge ((stopped_iff J η _ w₀).mpr (hit J))

lemma middle_constants {p : Params} (hp : spec.valid p)
    (fine : (p.n:ℝ) < 1/sqrt p.ε) (hn : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.n:ℝ))
    (gate : (2:ℝ)^91*log (1/sqrt p.ε) ≤ (p.R/p.γ)^2)
    (band : (p.R/p.γ)^2 < min ((log (1/sqrt p.ε))^3) (1/sqrt p.ε)) :
    let L := log (1/sqrt p.ε)
    exp (L/2) ≤ (optimal p : ℝ) ∧ (optimal p : ℝ) ≤ exp (2*L) := by
  intro L
  have cube := (lt_min_iff.mp band).1
  have hit := ((fine_counts hp fine).trans (min_le_left ..)).trans (LogisticTargetMisses.middle_count hp fine gate cube)
  exact ⟨last_miss hp (fun _ => middle_scale hp fine hn gate cube),
    (Nat.cast_le.mpr hit).trans (Nat.floor_le (exp_pos _).le)⟩

lemma rank_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (kn : (p.R/p.γ)^2 ≤ (p.n:ℝ)) (kg : (p.R/p.γ)^2 < (2:ℝ)^91*log (1/sqrt p.ε)) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    exp (c/2^99)/2 ≤ (optimal p:ℝ) ∧ (optimal p:ℝ) ≤ 5*n*c + (4+8*L/c)^(c+1) := by
  intro c n L
  have hit := ((fine_counts hp fine).trans (min_le_right ..)).trans (min_le_left ..)
  exact ⟨last_miss hp (fun _ => LogisticWord.proportional_scale hp fine kn le_rfl kg.le),
    (Nat.cast_le.mpr hit).trans (LogisticTargetMisses.rank_count hp.2.2.1 hp.1 fine hp.2.1)⟩

lemma sample_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (hn : (p.n:ℝ) < (2:ℝ)^91*log (1/sqrt p.ε)) (nk : (p.n:ℝ) < (p.R/p.γ)^2) (_kh : (p.R/p.γ)^2 < 1/sqrt p.ε) :
    let c := (p.R/p.γ)^2
    let n : ℝ := p.n
    let L := log (1/sqrt p.ε)
    exp (n/2^99)/2 ≤ (optimal p:ℝ) ∧
      (optimal p:ℝ) ≤ 5*n*c + c^2*(3+22*c*(L+log c)/(n-2))^((p.n : ℕ)-2) := by
  intro c n L
  have hit := ((fine_counts hp fine).trans (min_le_right ..)).trans (min_le_right ..)
  exact ⟨last_miss hp (fun _ => LogisticWord.proportional_scale hp fine le_rfl nk.le hn.le),
    (Nat.cast_le.mpr hit).trans (LogisticTargetMisses.sample_count hp.2.2.1 hp.1 fine hp.2.1)⟩

lemma linear_constants {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    (h : 1/sqrt p.ε ≤ (p.R/p.γ)^2 ∨
      2^91*log (1/sqrt p.ε) ≤ (p.n:ℝ) ∧
      max (2^91*log (1/sqrt p.ε)) ((log (1/sqrt p.ε))^3) ≤ (p.R/p.γ)^2) :
    let c := (p.R/p.γ)^2
    let H := 1/sqrt p.ε
    let A := if H ≤ c then 2^720 else 2^18000*exp (3*2^42)
    c*H/A ≤ (optimal p:ℝ) ∧ (optimal p:ℝ) ≤ 2145*c*H := by
  intro c H A
  have lower : c*H/A ≤ (optimal p:ℝ) := by
    unfold A
    split
    · rename_i big
      exact last_miss hp (fun _ => large_scale hp fine big)
    · rename_i small
      obtain ⟨hn,hk⟩ := h.resolve_left small
      exact last_miss hp (fun _ => cubic_hard hp fine hn hk (lt_of_not_ge small))
  have upper := (fine_counts hp fine).trans (min_le_left ..)
  have n1 : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hc : 64 ≤ c := hp.2.1
  have h1 := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ c) (n1.trans fine.le)
  have ce := Nat.ceil_lt_add_one (show 0 ≤ 2144*c*H by nlinarith only [h1])
  exact ⟨lower, by nlinarith only [ce,h1,Nat.cast_le (α:=ℝ).mpr upper]⟩

end LongTails.Proofs.LogisticTargetLoss
