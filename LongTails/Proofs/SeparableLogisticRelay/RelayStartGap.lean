import LongTails.Proofs.SeparableLogisticRelay.RelayPrefix
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmBand
namespace LogisticUniformCollision.RelayLip
open Replay LogisticUniformRelay Set
lemma initial_scores {f g:Frame} {w v:State} {B D ρ:ℝ} (b:0<B) (dp:0≤D) (rp:0≤ρ)
    (A:Warm.Corridor B f w) (Z:Warm.Corridor B g v) (vr:|v.X g B|≤8)
    (E:|w.E-v.E|≤D) (H:|w.h-v.h|≤D) (a:|f.a-g.a|≤ρ) (bb:|f.b-g.b|≤ρ) (kk:|f.K-g.K|≤ρ):
    let U:=|w.X f B-v.X g B|/B
    |w.lam-v.lam|≤2*D+2*U+2*ρ ∧
    |Warm.W w f-Warm.W v g|≤11*D+ρ ∧
    ∀i,|scores f w i-scores g v i|≤13*D+3*U+4*ρ :=by
  intro U
  have u0:0≤U:=div_nonneg (abs_nonneg _) b.le
  have f0:0<f.a:=by linarith only [A.angle1.1]
  have g0:0<g.a:=by linarith only [Z.angle1.1]
  have vraw:|v.X g B/B|≤1/10^6:=by rw [abs_div,abs_of_pos b,div_le_iff₀ b];nlinarith only [vr,Z.large]
  have rawEq (t:State) (p:Frame):p.a*t.lam=t.E+t.X p B/B:=by dsimp only [State.X,State.second];field_simp [b.ne'];ring
  have vs:|v.lam|≤1:=by
    rw [abs_le];constructor
    · apply (mul_le_mul_iff_right₀ g0).mp;rw [rawEq];nlinarith only [(abs_le.mp vraw).1,Z.energy.1,Z.angle1.1]
    · apply (mul_le_mul_iff_right₀ g0).mp;rw [rawEq];nlinarith only [(abs_le.mp vraw).2,Z.energy.2,Z.angle1.1]
  have vg:|v.E|≤3/100:=abs_le.mpr ⟨by linarith only [Z.energy.1],by linarith only [Z.energy.2]⟩
  have dw:=diff_add E (show |w.X f B/B-v.X g B/B|≤U by rw [diff_div b])
  have dl:f.a*(w.lam-v.lam)=(w.E+w.X f B/B-(v.E+v.X g B/B))-(f.a-g.a)*v.lam:=by rw [←rawEq,←rawEq];ring
  have extra:|(f.a-g.a)*v.lam|≤ρ:=by rw [abs_mul];simpa only [mul_one] using mul_le_mul a vs (abs_nonneg _) rp
  have ma:f.a*|w.lam-v.lam|≤D+U+ρ:=by
    rw [←abs_of_pos f0,←abs_mul,dl];exact (abs_sub _ _).trans (add_le_add dw extra)
  have l:|w.lam-v.lam|≤2*D+2*U+2*ρ:=by nlinarith only [ma,mul_le_mul_of_nonneg_right A.angle1.1 (abs_nonneg (w.lam-v.lam)),u0,dp,rp]
  have ffrac:f.b/f.a∈Icc (0:ℝ) 1:=⟨div_nonneg (by linarith only [A.angle2.1]) f0.le,(div_le_iff₀ f0).mpr (by linarith only [A.angle2.2,A.angle1.1])⟩
  have gfrac:g.b/g.a∈Icc (0:ℝ) 1:=⟨div_nonneg (by linarith only [Z.angle2.1]) g0.le,(div_le_iff₀ g0).mpr (by linarith only [Z.angle2.2,Z.angle1.1])⟩
  have feq:f.a*(f.b/f.a-g.b/g.a)=(f.b-g.b)-(f.a-g.a)*(g.b/g.a):=by field_simp [f0.ne',g0.ne'];ring
  have frac:|f.b/f.a-g.b/g.a|≤3*ρ:=by
    have mul:|(f.a-g.a)*(g.b/g.a)|≤ρ:=by rw [abs_mul,abs_of_nonneg gfrac.1];simpa only [mul_one] using mul_le_mul a gfrac.2 gfrac.1 rp
    have bound:= (abs_sub (f.b-g.b) ((f.a-g.a)*(g.b/g.a))).trans (add_le_add bb mul)
    rw [←feq,abs_mul,abs_of_pos f0] at bound
    nlinarith only [bound,mul_le_mul_of_nonneg_right A.angle1.1 (abs_nonneg (f.b/f.a-g.b/g.a)),rp]
  have F:|f.K+f.b/f.a|≤10:=by rw [abs_of_nonneg (add_nonneg A.coeff.kk.1 ffrac.1)];linarith only [A.coeff.kk.2,ffrac.2]
  have dF:=diff_add kk frac
  have W:=diff_sub H (product_change F vg dF E)
  have sw:|Warm.W w f-Warm.W v g|≤11*D+ρ:=by dsimp only [Warm.W];nlinarith only [W,rp]
  refine ⟨l,sw,?_⟩
  intro i;fin_cases i
  · change |(w.lam+w.E)-(v.lam+v.E)|≤_;linarith only [diff_add l E,dp,u0,rp]
  · have xx:|w.second f-v.second g|=U:=by
      dsimp only [U,State.X];rw [show -(B*w.second f)- -(B*v.second g)= -(B*(w.second f-v.second g)) by ring,abs_neg,abs_mul,abs_of_pos b];field_simp
    change |w.second f-v.second g|≤_;linarith only [xx,dp,u0,rp]
  · have Bf:|f.b|≤1:=by rw [abs_of_nonneg (by linarith only [A.angle2.1])];linarith only [A.angle2.2]
    have Kf:|f.K|≤9:=by rw [abs_of_nonneg A.coeff.kk.1];exact A.coeff.kk.2
    have z:=diff_sub (diff_sub H (product_change Bf vs bb l)) (product_change Kf vg kk E)
    change |(w.h-f.b*w.lam-f.K*w.E)-(v.h-g.b*v.lam-g.K*v.E)|≤_
    nlinarith only [z,dp,u0,rp]
end LogisticUniformCollision.RelayLip
