import LongTails.Theorems.SeparableLogisticLossGDLowerBound
import LongTails.Proofs.SeparableLogisticSeededStart.Budget
import LongTails.Proofs.SeparableLogisticRepeatedRank.FiniteUpper

open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper
namespace LongTails.Proofs.SeparableLogisticSeededStart

lemma stripRatio (p:Params) (n5:5 ≤ (p.n:ℕ))(ep:0 < p.ε):
    let n:ℕ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/((n:ℝ)*p.ε))/12
    let h:=⌈1024*(n:ℝ)/(c-n)⌉₊
    let r:=n-3*h
    let d:=r-1
    let P:=(d:ℝ)*log (100*(r:ℝ)*((r:ℝ)-1))
    (n:ℝ)+256 ≤ c → 2 ≤ r → 2^40*c*(8192*c*P)^(n-2) ≤ S →
    (1+(OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))/(1+(strip n c p.ε:ℝ)) ≤ S^(3*h):=by
  intro n c S h r d P nc rr warm
  let A:=100*(r:ℝ)*((r:ℝ)-1)
  let Q:=(1/((n:ℝ)*p.ε))^(1/12:ℝ)
  let z:=log (Q/(1024*c))/(2*P)
  let m:=⌊z⌋₊-1
  let y:=S/(8*P)
  let G:=8192*c*P
  have np:0 < (n:ℝ):=by exact_mod_cast p.n.pos
  have rr':(2:ℝ) ≤ r:=by exact_mod_cast rr
  have dp:0 < d:=by dsimp [d];omega
  have dd:(1:ℝ) ≤ d:=by exact_mod_cast dp
  have cp:0 < c:=by linarith only [nc,np]
  have c1:1 ≤ c:=by linarith only [nc,np]
  have cn:0 < c-n:=by linarith only [nc]
  have hp:0 < h:=Nat.ceil_pos.mpr (div_pos (by positivity) cn)
  have N:n=r+3*h:=by dsimp [r] at rr ⊢;omega
  have deg:n-2=d+(3*h-1):=by dsimp only [d];omega
  have Ap:100 ≤ A:=by dsimp only [A];nlinarith only [rr',mul_le_mul_of_nonneg_left rr' (show 0 ≤ (r:ℝ)-1 by linarith only [rr'])]
  have la:1 ≤ log A:=(le_log_iff_exp_le (by linarith only [Ap])).mpr (by linarith only [Ap,exp_one_lt_d9])
  have P1:1 ≤ P:=one_le_mul_of_one_le_of_one_le dd la
  have Pp:0 < P:=by linarith only [P1]
  have G1:1 ≤ G:=by dsimp only [G];nlinarith only [one_le_mul_of_one_le_of_one_le c1 P1]
  have Gp: G ≤ G^(n-2):=by simpa only [pow_one] using (pow_le_pow_right₀ G1 (show 1 ≤ n-2 by omega))
  have uf:1 ≤ 2^40*c:=by nlinarith only [c1]
  have sg:G ≤ S:=Gp.trans ((le_mul_of_one_le_left (pow_nonneg (by linarith only [G1]) _) uf).trans warm)
  have big:2^40*c ≤ S:=(le_mul_of_one_le_right (by positivity) (one_le_pow₀ G1)).trans warm
  have s64:64 ≤ S:=by nlinarith only [big,c1]
  have lS:2*log (1024*c) ≤ S:=by nlinarith only [big,Real.log_le_sub_one_of_pos (show 0 < 1024*c by positivity),cp.le]
  have lc:log c ≤ S:=by nlinarith only [big,Real.log_le_sub_one_of_pos cp,cp.le]
  have sP:16*P ≤ S:=by dsimp only [G] at sg;nlinarith only [sg,mul_le_mul_of_nonneg_right c1 Pp.le,Pp.le]
  have y2:2 ≤ y:=(le_div_iff₀ (by positivity)).mpr (by linarith only [sP])
  have yp:0 ≤ y:=by linarith only [y2]
  have yS:y ≤ S:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left P1 (show 0 ≤ S by linarith only [s64]),s64])
  have lq:log Q=S:=by dsimp only [Q,S];rw [log_rpow (by positivity)];ring
  have Qp:0 < Q:=by dsimp [Q];positivity
  have z2:2*y ≤ z:=by
    dsimp only [y,z];rw [log_div Qp.ne' (by positivity),lq]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = S/2 := by field_simp;ring
      _ ≤ _ := by linarith only [lS]
  have fl:⌊z⌋₊ ≤ m+1:=by dsimp [m];omega
  have fl':(⌊z⌋₊:ℝ) ≤ (m:ℝ)+1:=by exact_mod_cast fl
  have ym:y ≤ m:=by linarith only [z2,fl',Nat.lt_floor_add_one z,y2]
  have lower:strip n c p.ε=m^d:=by
    dsimp only [strip];rw [ite_eq_left (show (n:ℝ)+256 ≤ c ∧ 2 ≤ r from ⟨nc,rr⟩)]
    dsimp only [z,P,m,d,Q];congr 4;ring
  have yd:y^d ≤ (strip n c p.ε:ℝ):=by rw [lower,Nat.cast_pow];exact pow_le_pow_left₀ yp ym _
  have ys:y^(n-2) ≤ (strip n c p.ε:ℝ)*S^(3*h-1):=by
    rw [deg,pow_add];exact mul_le_mul yd (pow_le_pow_left₀ yp yS _) (pow_nonneg yp _) (Nat.cast_nonneg _)
  have upper:=finitePrice p n5 ep (by linarith only [nc]:(n:ℝ) ≤ c) s64 lc
  change _ ≤ 2^40*c*(1024*c*S)^(n-2) at upper
  have base:1024*c*S=G*y:=by dsimp only [G,y];field_simp;ring
  rw [base,mul_pow,←mul_assoc] at upper
  have upper':(OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1):ℝ) ≤ S*((strip n c p.ε:ℝ)*S^(3*h-1)):=upper.trans (mul_le_mul warm ys (pow_nonneg yp _) (by linarith only [s64]))
  have eq: S*S^(3*h-1)=S^(3*h):=by rw [←pow_succ'];congr 1;omega
  have sc:1 ≤ S^(3*h):=one_le_pow₀ (by linarith only [s64])
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ S^(3*h)+S*((strip n c p.ε:ℝ)*S^(3*h-1)) := add_le_add sc upper'
    _ = S^(3*h)*(1+(strip n c p.ε:ℝ)) := by linear_combination (strip n c p.ε:ℝ)*eq

set_option maxRecDepth 8192 in
lemma publicFloor (p:Params) (cp:0 < (p.R/p.γ)^2)(ep:0 < p.ε):
    strip p.n ((p.R/p.γ)^2) p.ε ≤ OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  unfold OracleTemplate.SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  exact (shown (by exact_mod_cast p.n.pos) cp ep).symm.le

lemma queryRatio (p:Params) (n5:5 ≤ (p.n:ℕ))(ep:0 < p.ε):
    let n:ℕ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/((n:ℝ)*p.ε))/12
    let h:=⌈1024*(n:ℝ)/(c-n)⌉₊
    let r:=n-3*h
    let d:=r-1
    let P:=(d:ℝ)*log (100*(r:ℝ)*((r:ℝ)-1))
    (n:ℝ)+256 ≤ c → 2 ≤ r → 2^40*c*(8192*c*P)^(n-2) ≤ S →
    (1+(OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))/(1+(OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)) ≤ S^(3*h):=by
  intro n c S h r d P nc hr warm
  have cp:0 < c:=by linarith only [nc,Nat.cast_nonneg (α:=ℝ) n]
  have floor:=(publicFloor p cp ep)
  apply le_trans _ (stripRatio p n5 ep nc hr warm)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact add_le_add_right (Nat.cast_le.mpr floor) 1

end LongTails.Proofs.SeparableLogisticSeededStart
