import LongTails.Proofs.SeparableLogisticRelay.RelayAngles
namespace LogisticUniformCollision.RelayLip
open Replay Warm Set LogisticUniformRelay
lemma read_slow {f g:Frame} {w p:State} {B U ρ:ℝ} (A:Corridor B f w) (Z:Corridor B g p)
    (shape:Close f g ρ) (z:|p.X g B|≤8) (gap:∀i,|scores f w i-scores g p i|≤U):
    |w.E-p.E|+|w.h-p.h|≤40*U+20*ρ:=by
  have b:0<B:=by linarith only [A.large]
  have up:0≤U:=(abs_nonneg _).trans (gap 0)
  obtain ⟨ag,bg,_,_⟩:=same_geometry shape
  have rp:0≤ρ:=(abs_nonneg _).trans ag
  have a0:0<f.a:=by linarith only [A.angle1.1]
  have g0:0<g.a:=by linarith only [Z.angle1.1]
  have E:|p.E|≤1:=abs_le.mpr ⟨by linarith only [Z.energy.1],by linarith only [Z.energy.2]⟩
  have lam:|p.lam|≤1:=by
    have raw:g.a*p.lam=p.E+p.X g B/B:=by dsimp only [State.X,State.second];field_simp [b.ne'];ring
    have mag:|p.X g B/B|≤1/100:=by rw [abs_div,abs_of_pos b,div_le_iff₀ b];nlinarith only [z,A.large]
    rw [abs_le];constructor
    · apply (mul_le_mul_iff_right₀ g0).mp;rw [raw];nlinarith only [Z.energy.1,Z.angle1.1,(abs_le.mp mag).1]
    · apply (mul_le_mul_iff_right₀ g0).mp;rw [raw];nlinarith only [Z.energy.2,Z.angle1.1,(abs_le.mp mag).2]
  have ai:|(f.a-g.a)*p.lam|≤ρ:=by rw [abs_mul];simpa using mul_le_mul ag lam (abs_nonneg _) rp
  have r:=diff_sub (gap 0) (gap 1)
  have eq:(1+f.a)*(w.lam-p.lam)=((scores f w 0-scores f w 1)-(scores g p 0-scores g p 1))-(f.a-g.a)*p.lam:=by change _=((w.lam+w.E-(-f.a*w.lam+w.E))-(p.lam+p.E-(-g.a*p.lam+p.E)))-_;ring
  have lin:|w.lam-p.lam|≤2*U+ρ:=by
    have h:=(abs_sub ((scores f w 0-scores f w 1)-(scores g p 0-scores g p 1)) ((f.a-g.a)*p.lam)).trans (add_le_add r ai)
    rw [←eq,abs_mul,abs_of_pos (by linarith only [a0]:0<1+f.a)] at h
    nlinarith only [h,mul_nonneg a0.le (abs_nonneg (w.lam-p.lam))]
  have e:|w.E-p.E|≤3*U+ρ:=by
    have u:=diff_sub (gap 0) lin
    change |((w.lam+w.E)-w.lam)-((p.lam+p.E)-p.lam)|≤_ at u
    rw [add_sub_cancel_left,add_sub_cancel_left] at u;linarith only [u]
  have ab:|f.b|≤1:=by apply abs_le.mpr;constructor <;> linarith only [A.angle2.1,A.angle2.2]
  have kk:|f.K|≤9:=by rw [abs_of_nonneg A.coeff.kk.1];exact A.coeff.kk.2
  have m:=diff_add (diff_add (gap 2) (product_change ab lam bg lin)) (product_change kk E shape.k e)
  change |((w.h-f.b*w.lam-f.K*w.E)+f.b*w.lam+f.K*w.E)-((p.h-g.b*p.lam-g.K*p.E)+g.b*p.lam+g.K*p.E)|≤_ at m
  ring_nf at m
  linarith only [m,e,up,rp]
end LogisticUniformCollision.RelayLip
