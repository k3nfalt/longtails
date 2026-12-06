import LongTails.Proofs.SeparableLogisticRepeatedRank.CapacityBounds
import LongTails.Proofs.SeparableLogisticRepeatedRank.Comparison

open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticDimer
namespace LongTails.Proofs.SeparableLogisticRepeatedRank

set_option exponentiation.threshold 100 in
lemma proportionalRatio (p:Params){v:ℝ}(v1:1≤v)(he:0<p.ε)(hr:0<p.R)(hg:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    64≤c → 16*v^2+16≤c → c+c/v≤n → (2^18*log c)^c≤S →
    (1+U)/(1+D)≤(2^18041+1)*S^(8*v^2+5):=by
  intro n c S D U cm reserve excess deep
  have cn:c≤n:=by linarith only [excess,div_nonneg (show 0≤c by linarith only [cm]) (zero_le_one.trans v1)]
  apply ratioFromSparse p (ν:=8*v^2+5) (by nlinarith only [sq_nonneg v]) he hr hg prec cm cn deep
  intro cs sparse
  have cp:0<c:=by linarith only [cm]
  have np:0<n:=by linarith only [cm,cn]
  have d0:0≤D:=Nat.cast_nonneg _
  have lc:1≤log c:=by apply (le_log_iff_exp_le cp).mpr;linarith only [cm,exp_one_lt_d9]
  let r:=⌊c-8*v^2-2⌋₊
  let d:=r-1
  have h:=sampleFloor p he hr hg prec v1 reserve excess cs sparse
  obtain ⟨r2,_,back,rc,_,_,_⟩:=proportional (p.n:ℕ) v1 reserve excess
  have rr:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have dr:(d:ℝ)=(r:ℝ)-1:=by dsimp only [d];rw [Nat.cast_sub (by omega)];norm_num
  have gap:c≤(d:ℝ)+(8*v^2+4):=by linarith only [back,dr]
  let L:=log (1/(2*n*p.ε))/100-log (1024*c^2)
  have val:=precisionLog (ε:=p.ε) np cp he
  have low:((⌊L/(4*c*log c)⌋₊-1:ℕ)^d:ℝ)≤D:=by
    change (⌊L/(4*(r:ℝ)*log c)⌋₊-1)^d≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) at h
    have den:4*(r:ℝ)*log c≤4*c*log c:=mul_le_mul_of_nonneg_right (by linarith only [rc]) (by linarith only [lc])
    have m:=(priceMono (L:=L) (by positivity:0<4*(r:ℝ)*log c) den)
    have hh:=(Nat.pow_le_pow_left m d).trans h
    dsimp only [D];exact_mod_cast hh
  have packed:=(variableRatio gap (by nlinarith only [sq_nonneg v]:0≤8*v^2+4) cm d0 deep val low).2
  rw [show 8*v^2+4+1=8*v^2+5 by ring] at packed
  exact packed

end LongTails.Proofs.SeparableLogisticRepeatedRank
