import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TemperatureCover
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentRows

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticObtuse

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentFirings

lemma hard {p : Params} {r m : ℕ} (hn : r+m=p.n.val) (rank : 3≤r)
    {g κ C L δ : ℝ} (hg : 0<g) (hk : 0<κ)
    (geo : g^2*((r:ℝ)+((m:ℝ)+r)^2/((m:ℝ)^2-r)+κ)≤1) (m2 : 2≤(m:ℝ)) (many : 2*(r:ℝ)≤(m:ℝ)^2)
    (hγ : p.R*g=p.γ) (rp : 0<p.R) (ep : 0<p.ε) (zero : p.ε<Real.log 2)
    (prec : -Real.log p.ε=L) (prec1 : 1≤L) (ex : C=(p.R/p.γ)^2) (c128 : 128≤C)
    (nc : 4096≤(p.n:ℝ)*C) (dp : 0<δ) (clock K T : ℕ)
    (edge : Real.exp (-(K:ℝ))≤κ*g^2/16)
    (count : (K+12)^(r-2)*T≤(clock+(r-2)).choose (r-2))
    (paid : 4*δ≤Real.exp (-(clock:ℝ))*(κ*g^2/16/(r:ℝ))^(r-2)*((min κ 1)*g^2/64))
    (scale : (κ*g^2/16/(r:ℝ))*δ=32*(p.n:ℝ)^2*p.ε*((T:ℝ)+4)^2*L)
    (tiny : (p.n:ℝ)^2*p.ε*((T:ℝ)+4)*C≤1)
    (risk : 16*(6+Real.log ((T:ℝ)+1))≤((p.n:ℝ)-1)*C) (η:ℝ) (step:0<η):
    ∃ I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let a := κ*g^2/16
  let f := a/r
  let σ := load r f a
  let q := Real.exp (-1)
  let D := (min κ 1)*g^2/64
  let : NeZero r := ⟨by omega⟩
  have rr : 3≤(r:ℝ):=by exact_mod_cast rank
  have rpos : 0<(r:ℝ) := by linarith only [rr]
  have g2 := sq_pos_of_pos hg
  have apos : 0<a := by dsimp only [a];positivity
  have fpos : 0<f := div_pos apos rpos
  have low : f*r=a := div_mul_cancel₀ _ rpos.ne'
  have frac : 0≤1-1/(r:ℝ) := sub_nonneg.mpr ((div_le_one rpos).mpr (by linarith only [rr]))
  have σ0 : 0≤σ := add_nonneg (mul_nonneg (by linarith only [rr]) fpos.le) (mul_nonneg (mul_nonneg (by norm_num) frac) apos.le)
  have σsmall : σ≤κ*g^2/4 := by
    have h := mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity : 0≤1/(r:ℝ))) apos.le
    dsimp only [σ,load]
    nlinarith only [low,h,fpos,apos,show 16*a=κ*g^2 by dsimp only [a];ring]
  obtain ⟨cap,gap,room⟩ := fit (r:=(r:ℝ)) (m:=(m:ℝ)) rpos (by linarith only [m2]) many hg hk σ0 σsmall geo
  have σ1 : σ≤1/4:=by linarith only [σsmall,cap]
  have f1 : f≤1 := by
    nlinarith only [low,rr,cap,mul_nonneg (sub_nonneg.mpr rr) fpos.le,show 16*a=κ*g^2 by dsimp only [a];ring]
  have qpos := (Real.exp_pos (-1))
  have qhalf : q≤1/2 := by
    dsimp only [q];rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)])
  have xp (k : ℕ) : q^k=Real.exp (-(k:ℝ)) := by rw [show -(k:ℝ)=(k:ℝ)*(-1) by ring,Real.exp_nat_mul]
  obtain ⟨head,realize⟩ := history (r:=r) rank fpos.le apos.le qpos.le qhalf f1
    ((xp K).trans_le edge) (by linarith only [σ1] : σ≤1)
  let θ := q^clock*f^(r-2)
  have θn : 0≤θ := mul_nonneg (pow_nonneg qpos.le _) (pow_nonneg fpos.le _)
  have θ1 : θ≤1 := by
    have top : q^clock≤1 := pow_le_one₀ qpos.le (by linarith only [qhalf])
    simpa only [one_mul] using mul_le_mul top (pow_le_one₀ (n:=r-2) fpos.le f1) (pow_nonneg fpos.le _) zero_le_one
  have feasible : ∀v:Fin r→ℝ,(∀j,0≤v j) → ∃l,l.length=T ∧ pivots (points f a) (θ^1*v head) l v := by
    intro v hv
    obtain ⟨l,insured,admissible⟩ := realize clock v hv
    have denom : 0<(K+12)^(r-2) := by positivity
    have len : T≤l.length := Nat.le_of_mul_le_mul_left (count.trans insured) denom
    exact ⟨l.take T,by simp [List.length_take,len],pivots_take _ (by simpa only [pow_one] using admissible)⟩
  have bill : 4*δ≤θ^1*D := by simpa only [θ,pow_one,xp] using paid
  have Dp : 0<D := by dsimp only [D];positivity
  have dg : D≤g^2/64 := by
    dsimp only [D]; nlinarith only [min_le_right κ (1:ℝ), mul_le_mul_of_nonneg_right (min_le_right κ (1:ℝ)) g2.le]
  have rg : (r:ℝ)*g^2≤1 := by linarith only [gap,σ0]
  have g1 : g^2≤1 := by nlinarith only [rg,mul_le_mul_of_nonneg_right rr g2.le]
  have d1 : D≤1/64 := by linarith only [g1,dg]
  have dδ : 4*δ≤D := by rw [pow_one] at bill;exact bill.trans (by simpa using mul_le_mul_of_nonneg_right θ1 Dp.le)
  have fδ : f*δ≤δ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right f1 dp.le
  have cost : f*δ/4+6*D≤(m:ℝ)*g^2/2 := by
    nlinarith only [fδ,dδ,dg,mul_le_mul_of_nonneg_right m2 g2.le]
  have dcard : δ*((r:ℝ)+2)≤8 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show δ≤g^2/64 by linarith only [dδ,dg,dp]) rpos.le,rg,d1,dδ]
  apply CliqueHot.full hn (by omega) (by exact_mod_cast (by linarith only [m2] : 1≤(m:ℝ)))
    head (system (by omega) fpos.le apos.le (by linarith only [σ1] : σ≤1)) θn θ1 hg
    (by linarith only [σ0] : 1-σ≤1) gap room (by linarith only [d1,σ1]) d1 Dp cost fpos f1 dp dcard
    hγ rp ep zero prec prec1 ex c128 nc 1 T feasible bill scale tiny risk η step

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentFirings
