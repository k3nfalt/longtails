import LongTails.Proofs.SeparableLogisticAdjacentPairs.Plan
import LongTails.Theorems.SeparableLogisticLossGDLowerBound

open Real LongTails.Setups.SeparableLogisticLossGD
namespace LongTails.Proofs.SeparableLogisticAdjacentPairs

lemma publicOffer (p:Params):offer p.n ((p.R/p.γ)^2) ((p.n:ℝ)*p.ε)≤
    OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  unfold OracleTemplate.SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  iterate 6 apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  simp only [offer,Tariff.rankAt,Tariff.credit,Nat.floor_div_natCast,Nat.floor_natCast,le_refl]

lemma logBudget (p:Params) (ep:0<p.ε) :
    let c:=(p.R/p.γ)^2
    let b:=⌊c/(p.n:ℝ)⌋₊
    let h:=⌈2*(p.n:ℝ)/sqrt c⌉₊
    let r:=((p.n:ℕ)-h)/2-1
    let H:=log (1/((p.n:ℝ)*p.ε))
    64≤b → (p.n:ℝ)*p.ε≤1 →
      min (r*log b) (H/2-16*H/log b-16*log (2*(p.n:ℝ)*c)-log b) ≤
      log (1+(OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)):=by
  intro c b h r H bb prec
  let n:ℕ:=p.n
  let E:=(p.n:ℝ)*p.ε
  let d:=Tariff.rankAt r n b c E
  let B:=OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
  have n1:1≤(n:ℝ):=by exact_mod_cast p.n.pos
  have np:0<(n:ℝ):=by linarith only [n1]
  have br:64≤(b:ℝ):=by exact_mod_cast bb
  have c0:0≤c:=sq_nonneg _
  have bcn:(b:ℝ)*n≤c:=(le_div_iff₀ np).mp (Nat.floor_le (div_nonneg c0 np.le))
  have bc:(b:ℝ)≤c:=(le_mul_of_one_le_right (Nat.cast_nonneg _) n1).trans bcn
  have x:1≤2*(n:ℝ)*c:=by nlinarith only [mul_le_mul_of_nonneg_right n1 c0,bc,br]
  have hi:0≤H:=log_nonneg ((le_div_iff₀ (mul_pos np ep)).mpr (by simpa using prec))
  have rv:=Tariff.revenue (r:=r) (by omega:1<b) x hi
  apply le_trans rv
  change (d:ℝ)*log (b:ℝ)≤log (1+(B:ℝ))
  by_cases pos:0<d
  · have hz:=publicOffer p
    change (if 64≤b ∧ 0<d then b^d else 0)≤B at hz
    rw [ite_eq_left ⟨bb,pos⟩] at hz
    have val:(b:ℝ)^d≤(B:ℝ):=by exact_mod_cast hz
    rw [←log_pow]
    exact log_le_log (pow_pos (by linarith only [br]) _) (by linarith only [val])
  · have dz:d=0:=by omega
    rw [dz,Nat.cast_zero,zero_mul]
    exact log_nonneg (by linarith only [Nat.cast_nonneg B (α:=ℝ)])
end LongTails.Proofs.SeparableLogisticAdjacentPairs
