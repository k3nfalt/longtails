import LongTails.Proofs.SeparableLogisticRelay.RelayFrameDiff
import LongTails.Proofs.SeparableLogisticRelay.RelayStartGap
namespace LogisticUniformCollision.RelayLip
open Replay Warm Set
structure Close (f g:Frame) (ρ:ℝ):Prop where
  matrix:∀i j,|gram f i j-gram g i j|≤ρ
  k:|f.K-g.K|≤ρ
lemma same_geometry {f g:Frame} {ρ:ℝ} (h:Close f g ρ):
    |f.a-g.a|≤ρ ∧ |f.b-g.b|≤ρ ∧ |f.d-g.d|≤ρ ∧ |f.z-g.z|≤ρ:=by
  have a:=h.matrix 0 1;have b:=h.matrix 0 2
  change |-f.a- -g.a|≤ρ at a;change |-f.b- -g.b|≤ρ at b
  rw [neg_sub_neg,abs_sub_comm] at a b
  exact ⟨a,b,h.matrix 1 2,h.matrix 2 2⟩
lemma angle_ratio {B ρ:ℝ} {f g:Frame} {w v:State} (h:Close f g ρ) (F:Corridor B f w) (G:Corridor B g v):
    |f.b/f.a|≤1 ∧ |f.b/f.a-g.b/g.a|≤3*ρ:=by
  obtain ⟨aa,bb,_,_⟩:=same_geometry h
  have rp:0≤ρ:=(abs_nonneg _).trans aa
  have f0:0<f.a:=by linarith only [F.angle1.1]
  have g0:0<g.a:=by linarith only [G.angle1.1]
  have ff:f.b/f.a∈Icc (0:ℝ) 1:=⟨div_nonneg (by linarith only [F.angle2.1]) f0.le,(div_le_iff₀ f0).mpr (by linarith only [F.angle2.2,F.angle1.1])⟩
  have gf:g.b/g.a∈Icc (0:ℝ) 1:=⟨div_nonneg (by linarith only [G.angle2.1]) g0.le,(div_le_iff₀ g0).mpr (by linarith only [G.angle2.2,G.angle1.1])⟩
  have hh:f.a*(f.b/f.a-g.b/g.a)=(f.b-g.b)-(f.a-g.a)*(g.b/g.a):=by field_simp [f0.ne',g0.ne'];ring
  have pa:|(f.a-g.a)*(g.b/g.a)|≤ρ:=by rw [abs_mul,abs_of_nonneg gf.1];simpa only [mul_one] using mul_le_mul aa gf.2 gf.1 rp
  have pp:=(abs_sub (f.b-g.b) ((f.a-g.a)*(g.b/g.a))).trans (add_le_add bb pa)
  rw [←hh,abs_mul,abs_of_pos f0] at pp
  rw [abs_of_nonneg ff.1]
  exact ⟨ff.2,by nlinarith only [pp,mul_le_mul_of_nonneg_right F.angle1.1 (abs_nonneg (f.b/f.a-g.b/g.a)),rp]⟩
lemma unit_gram {B:ℝ} {f:Frame} {w:State} (F:Corridor B f w):∀i j,|gram f i j|≤1:=by
  intro i j
  fin_cases i <;> fin_cases j <;> (first
    | change |(1:ℝ)|≤1
    | change |-f.a|≤1
    | change |-f.b|≤1
    | change |f.d|≤1
    | change |f.z|≤1)
  all_goals try simp only [abs_neg]
  all_goals apply abs_le.mpr
  all_goals constructor <;> linarith only [F.angle1.1,F.angle1.2,F.angle2.1,F.angle2.2,F.connection.1,F.connection.2,F.radius.1,F.radius.2]
lemma parametric {N c e v:ℝ} (n:10^27≤N) (cp:10^24*N≤c) (ep:|e|≤Param.μ) (vp:|v|≤Param.μ):
    Close (Param.frame N c e) (Param.frame N c v) (100*|e-v|/N):=by
  have h:=Param.shape_secant n cp ep vp
  refine ⟨h.2.2.2,?_⟩
  have ne:0<N:=by linarith only [n]
  rw [show (Param.frame N c e).K=(Param.frame N c v).K from rfl]
  rw [sub_self,abs_zero];positivity
end LogisticUniformCollision.RelayLip
