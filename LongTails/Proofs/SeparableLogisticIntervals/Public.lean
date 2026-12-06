import LongTails.Proofs.SeparableLogisticIntervals.Execution
import LongTails.Proofs.SeparableLogisticFirstFaceSeparator

namespace LongTails.Theorems.SeparableLogisticIntervals

def binom (n k : ℕ) : ℕ := n.choose k

end LongTails.Theorems.SeparableLogisticIntervals

namespace LongTails.Proofs.SeparableLogisticIntervals

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticIntervalChoice
open SeparableLogisticExecution
open scoped RealInnerProductSpace

lemma price_one_of_instance {p:Params}(D:Instance p)(gp:0<p.γ):1≤(p.R/p.γ)^2:=by
  obtain ⟨u,un,sep⟩:=SeparableLogisticFirstFaceSeparator.exact_margin D gp
  have sq:1≤p.R/p.γ:=(one_le_div gp).mpr (calc
    p.γ≤⟪u,signed D.val 0⟫:=sep 0
    _≤‖signed D.val 0‖:=by simpa only [un,one_mul] using real_inner_le_norm u (signed D.val 0)
    _≤p.R:=(SeparableLogisticComparator.norm_signed_le D.val 0).trans_eq D.property.2)
  exact one_le_pow₀ sq

lemma level_le {m M A:ℝ}(mp:0<m)(mm:m≤M)(upper:M/m≤A):
    level m M≤⌈Real.log A/Real.log 2⌉₊:=by
  have bound:= (band mp mm).1
  have pw:(2:ℝ)^level m M≤A:=((le_div_iff₀ mp).mpr (by simpa only [unit,mul_comm] using bound)).trans upper
  have log:=Real.log_le_log (by positivity) pw
  rw [Real.log_pow] at log
  exact_mod_cast ((le_div_iff₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).mpr log).trans (Nat.le_ceil _)

lemma cap_suffices {p:Params}(D:Instance p)(gp:0<p.γ)(ep:0<p.ε):
    limit p.n (p.γ/(2*p.R)) (min (1/2) ((p.n:ℝ)*p.ε/2))≤cap p:=by
  let n:ℕ:=p.n
  let c:=(p.R/p.γ)^2
  let g:=p.γ/(2*p.R)
  let m:=min (1/2) ((n:ℝ)*p.ε/2)
  let U:=2*(n:ℝ)/g^2
  have cc:1≤c:=price_one_of_instance D gp
  have np:1≤(n:ℝ):=by exact_mod_cast p.n.pos
  have rp:0<p.R:= (SeparableLogisticNormalization.rows_scaled D gp).1
  have mp:0<m:=lt_min (by norm_num) (by positivity)
  have unitg:1/g^2=4*c:=by dsimp [g,c];field_simp;ring
  have Ueq:U=8*(n:ℝ)*c:=by dsimp only [U];linear_combination 2*(n:ℝ)*unitg
  have overhead:2*U=16*(n:ℝ)*c:=by rw [Ueq];ring
  have mU:m≤U:=by
    rw [Ueq];nlinarith only [show m≤1/2 from min_le_left ..,
      mul_le_mul_of_nonneg_left cc (show 0≤(n:ℝ) by positivity),np]
  have cost:U/m≤16*c*max (n:ℝ) (1/p.ε):=by
    rw [Ueq];apply (div_le_iff₀ mp).mpr
    rcases le_total (1/2:ℝ) ((n:ℝ)*p.ε/2) with h|h
    · rw [show m=1/2 from min_eq_left h]
      nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (n:ℝ) (1/p.ε)) (zero_le_one.trans cc)]
    · rw [show m=(n:ℝ)*p.ε/2 from min_eq_right h]
      have h1:= (div_le_iff₀ ep).mp (le_max_right (n:ℝ) (1/p.ε))
      nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg n) (zero_le_one.trans cc))]
  have prices:64*⌈10/g^2⌉₊≤⌈2700*c⌉₊:=by
    have id:10/g^2=40*c:=by linear_combination 10*unitg
    rw [id]
    have high:=Nat.ceil_lt_add_one (show 0≤40*c by linarith only [cc])
    exact_mod_cast (show (64:ℝ)*(⌈40*c⌉₊:ℝ)≤2700*c by linarith only [high,cc]).trans (Nat.le_ceil _)
  change ⌈2*U⌉₊+(n+level m U).choose n*(n+64*⌈10/g^2⌉₊).choose n+1≤_
  dsimp only [cap]
  change _≤⌈16*(n:ℝ)*c⌉₊+(n+_).choose n*(n+⌈2700*c⌉₊).choose n+1
  rw [overhead]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (Nat.choose_le_choose n (Nat.add_le_add_left (level_le mp mU cost) n))
    (Nat.choose_le_choose n (Nat.add_le_add_left prices n))

lemma previous_le (p:Params):previous p≤LongTails.Algorithms.SeparableLogisticThreeRowRate.oldCount p ∧
    (4≤(p.n:ℕ) → previous p≤LongTails.Algorithms.SeparableLogisticThreeRowRate.proposed p):=by
  unfold previous
  split
  next yes=>exact ⟨yes.2.le,fun _=>le_rfl⟩
  next no=>exact ⟨le_rfl,fun n=>le_of_not_gt (fun h=>no ⟨n,h⟩)⟩

end LongTails.Proofs.SeparableLogisticIntervals
