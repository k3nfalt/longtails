import LongTails.Proofs.SeparableLogisticPairedClock.Rows
import LongTails.Proofs.SeparableLogisticPairedClock.Temperature

namespace LongTails.Proofs.SeparableLogisticPairedClock.Geometry
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticObtuse
noncomputable section

lemma paired {p:Params} {r N:ℕ} (hn:r+N=(p.n:ℕ)) (hr:2≤r) (hN:1≤N)
    (mate:Fin r→Fin r) (twice:Function.Involutive mate) (apart:∀i,mate i≠i) (key:Fin r)
    {g c Q q:ℝ} (hg:0<g) (price:c*g^2=1) (c64:64≤c) (space:3*(r:ℝ)-1≤c)
    (helpers:1+(1+2*(r:ℝ)/(N:ℝ))^2≤c)
    (hγ:p.R*g=p.γ) (rp:0<p.R) (ep:0<p.ε) (eu:p.ε<Real.log 2)
    (qp:1024≤Q) (cap:c≤Q) (risk:(p.n:ℝ)*p.ε*Q^12≤1)
    {b t:ℕ} (size:(t:ℝ)+4≤Q)
    (walk:∀v:Fin r→ℝ,(∀j,0≤v j)→∃l:List (Fin r),l.length=t ∧
      pivots (points mate c) (q^b*(1/c)^(r-1)*v key) l v)
    (paid:4/Q^2≤q^b*(1/c)^(r-1)/(64*c)) (B:ℝ) (bp:0<B) :
    ∃I:Instance p,∀j≤t,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  classical
  let D:=1/(64*c)
  let v:Fin r→ℝ:=fun i=>if i=key then D/2 else 0
  have rank:2≤(r:ℝ):=by exact_mod_cast hr
  have np:1≤(N:ℝ):=by exact_mod_cast hN
  have cp:0<c:=by linarith only [c64]
  have Q0:0<Q:=by linarith only [qp]
  have Q1:1≤Q:=by linarith only [qp]
  have dust:1/Q^2≤1:=(div_le_one (by positivity)).mpr (one_le_pow₀ Q1)
  obtain ⟨s1,gap,fit,sD,D1,Dp,room⟩:=geometry rank np price space helpers dust
  have vn:∀j,0≤v j:=by intro j;dsimp [v,D];split <;> positivity
  obtain ⟨l,length,piv⟩:=walk v vn
  have reach:2*(1/Q^2)≤q^b*(1/c)^(r-1)*v key:=by
    simp only [v,ite_eq_left rfl,D]
    convert mul_le_mul_of_nonneg_right paid (by norm_num : 0≤(1/2:ℝ)) using 1 <;> ring
  rw [←length] at size ⊢
  have gg:g^2≤1/64:=by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [price,mul_le_mul_of_nonneg_right c64 (sq_nonneg g)]
  have afford:1≤(1/c)*Q:=by rw [one_div,inv_mul_eq_div,one_le_div cp];exact cap
  have card:(r:ℝ)+2≤8*Q^2:=by
    have rr:(r:ℝ)+2≤c:=by linarith only [space,rank]
    have q:=mul_le_mul_of_nonneg_right Q1 Q0.le
    nlinarith only [rr,cap,q,sq_nonneg Q]
  have initial:4≤1/(64*c)*(8*Q^2):=by
    field_simp
    have k:=mul_le_mul_of_nonneg_right qp Q0.le
    nlinarith only [k,cap,Q0]
  exact allStep hn hr hN (system mate twice apart rank space) key l (pivots_mono _ reach _ _ piv)
    hg gg s1 gap fit sD D1 Dp hγ rp ep eu qp afford ((div_le_one cp).mpr (by linarith only [c64]))
    size risk card initial room B bp

end
end LongTails.Proofs.SeparableLogisticPairedClock.Geometry
