import LongTails.Proofs.SeparableLogisticRelay.AdjustableFour
import LongTails.Proofs.SeparableLogisticRelay.AdjustableOdds
import LongTails.Proofs.SeparableLogisticRelay.AdjustableCold
import LongTails.Proofs.SeparableLogisticRelay.RelayLaunchPivot
namespace LogisticUniformCollision.Adjustable
open Replay Real Set _root_.LogisticUniformCollision.Balanced
lemma selected_cold {B e:ℝ} {f:Frame} {w:State} (a:0≤f.a) (up:10≤U f w B) (ce:1≤e*U f w B)
    (act:18/100≤weights B f w 1):weights B f w 0≤e:=by
  obtain ⟨x,y⟩:=pair f w B
  let V:=U f w B
  have vp:0<V:=exp_pos _
  have small {z:ℝ} (zz:0≤z):R V z≤1/V:=by
    apply one_div_le_one_div_of_le vp
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_exp_iff.mpr zz) vp.le]
  have sgn:0≤u f w B:=by
    by_contra! neg
    have hot:=small (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr a) neg.le)
    change weights B f w 1=R V (-(f.a)*(u f w B)) at y
    rw [←y] at hot
    linarith only [hot,act,one_div_le_one_div_of_le (show (0:ℝ)<10 by norm_num) up]
  exact x.le.trans ((small sgn).trans ((div_le_iff₀ vp).mpr ce))
lemma kick {B r ν κ:ℝ} {f:Frame} {w:State} (Bpos:0<B) (delta:0<f.δ) (coef:f.k-5/4=κ) (_pos:0<κ)
    (noise:64*ν≤κ) (rr:4≤(B*f.δ)*κ) (dlim:f.δ*(1+r)≤1)
    (before:|u f w B|≤r) (after:|u f (orbit B f w 4) B|≤1)
    (out:AdjustableReset.Return B f w ν):
    let d:=(B*f.δ)*κ;let jump:=y f (orbit B f w 4) B-y f w B;
    -2*d≤jump ∧ jump≤ -d/2:=by
  intro d jump
  have raw:=out.energy
  rw [coef] at raw
  let p:=orbit B f w 4
  have sc:|B*((p.E+f.δ*p.lam)-(w.E+f.δ*w.lam)+κ*f.δ)|≤(B*f.δ)*(16*ν):=by
    rw [abs_mul,abs_of_pos Bpos];calc B*|_|≤B*(16*ν*f.δ):=mul_le_mul_of_nonneg_left raw Bpos.le
                                   _= _:=by ring
  have swing:|f.δ*(B*p.lam-B*w.lam)|≤1:=by
    rw [abs_mul,abs_of_pos delta]
    exact (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add after before)) delta.le).trans dlim
  have pay:(B*f.δ)*(16*ν)≤d/4:=by
    dsimp only [d];nlinarith only [mul_le_mul_of_nonneg_left noise (mul_nonneg Bpos.le delta.le)]
  change -2*d≤B*p.E-B*w.E ∧ B*p.E-B*w.E≤ -d/2
  dsimp only [d] at *
  constructor <;> nlinarith only [(abs_le.mp sc).1,(abs_le.mp sc).2,(abs_le.mp swing).1,(abs_le.mp swing).2,pay,rr]
end LogisticUniformCollision.Adjustable
