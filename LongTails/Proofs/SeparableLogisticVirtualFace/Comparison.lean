import LongTails.Proofs.SeparableLogisticFiniteFace.Regimes
open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Algorithms.SeparableLogisticVirtualFace
namespace LongTails.Proofs.SeparableLogisticVirtualFace

lemma budget_le (p:Params)(hn:5≤(p.n:ℕ)):
    SeparableLogisticLossGD.budget p (0:Fin 1)≤cap p:=by
  classical
  apply (SeparableLogisticFiniteFace.offered p).trans
  unfold LongTails.Algorithms.SeparableLogisticFiniteFace.available
  have h:LongTails.Algorithms.SeparableLogisticFiniteFace.intervalBound p≤cap p:=by
    rw [LongTails.Algorithms.SeparableLogisticFiniteFace.intervalBound,ite_eq_left hn]
    exact min_le_left ..
  split
  · exact (min_le_right ..).trans h
  · exact h

lemma diagonalDegree (n:ℝ)(large:10000≤n):
    n-Real.sqrt n/8 ≤ (rank n n:ℝ) ∧ (rank n n:ℝ) ≤ n-Real.sqrt n/16 := by
  let h:=Real.sqrt n
  let v:=Real.sqrt (25+108*(n-4))
  have n0:0≤n:=by linarith only [large]
  have hs:h^2=n:=Real.sq_sqrt n0
  have hp:0≤h:=Real.sqrt_nonneg _
  have vs:v^2=25+108*(n-4):=Real.sq_sqrt (by linarith only [large])
  have vp:0≤v:=Real.sqrt_nonneg _
  have h100:100≤h:=by
    apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ)≠0) hp
    nlinarith only [hs,large]
  have lo:10*h≤v:=by
    apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ)≠0) vp
    nlinarith only [hs,vs,large]
  have hi:v≤11*h:=by
    apply le_of_pow_le_pow_left₀ (by decide:(2:ℕ)≠0) (by positivity);nlinarith only [hs,vs,n0]
  have form:root n n=n+1+(5-v)/108:=by
    dsimp only [root,v];rw [sub_self];norm_num
  have hn:h≤n:=by nlinarith only [h100,hs,sq_nonneg (h-1)]
  have pos:0≤root n n:=by rw [form];linarith only [large,hi,hn]
  have l:=Nat.lt_floor_add_one (root n n)
  have u:=Nat.floor_le pos
  dsimp only [rank];push_cast
  rw [form] at l u ⊢
  constructor <;> linarith only [lo,hi,h100,l,u]

end LongTails.Proofs.SeparableLogisticVirtualFace
