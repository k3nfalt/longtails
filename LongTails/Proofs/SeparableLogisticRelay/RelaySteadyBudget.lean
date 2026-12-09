import LongTails.Proofs.SeparableLogisticRelay.RelayWork
namespace LogisticUniformRelay
open Real Set
lemma steady {U V Y Z T β:ℝ} (tp:0≤T) (b:β∈Icc (0:ℝ) (1/100)) (start:U∈Icc (T/100) (32*T))
    (gain:V-U∈Icc (β*T/10) (8*β*T)) (launch:Y-Real.log V∈Icc (-β) (2*β))
    (drop:Z-Y∈Icc (-(29/10)*β) (-(26/10)*β)) (pos:0<V):
    Real.exp Z∈Icc (T/100) (32*T):=by
  let x:=Real.log V-Z
  have dx:x∈Icc ((6/10)*β) (4*β):=by dsimp only [x];exact ⟨by linarith only [launch.2,drop.2],by linarith only [launch.1,drop.1,b.1]⟩
  have rewrite:Real.exp Z=V*Real.exp (-x):=by
    rw [←Real.exp_log pos,←Real.exp_add];congr 1;dsimp only [x];ring
  have eq1:=Real.add_one_le_exp (-x)
  have low:1-4*β≤Real.exp (-x):=by linarith only [eq1,dx.2]
  have loV:T/100+β*T/10≤V:=by linarith only [start.1,gain.1]
  have mul:=mul_le_mul loV low (by linarith only [b.2]:0≤1-4*β) pos.le
  rw [rewrite];refine ⟨?_,?_⟩
  · nlinarith only [mul,mul_nonneg (mul_nonneg b.1 tp) (show 0≤6-40*β by linarith only [b.2])]
  · rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have u:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (show 0≤32*T by positivity)
    nlinarith only [u,mul_le_mul_of_nonneg_right dx.1 tp, start.2,gain.2,mul_nonneg b.1 tp]
end LogisticUniformRelay
