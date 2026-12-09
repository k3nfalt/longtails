import LongTails.Proofs.SeparableLogisticRelay.RelayAngles
namespace LogisticUniformCollision.Param
open Replay Warm RelayLip Set
lemma frame_budget {N c e:ℝ} (n:10^27≤N) (cp:10^24*N≤c) (ep:|e|≤μ):
    let f:=frame N c e
    f.s≤f.δ/100 ∧ 1/c≤f.s ∧ f.δ≤1/10^9:=by
  intro f
  obtain ⟨fd,fu,fl,z,_,fs,_,q,_,_⟩:=main n cp ep
  have np:0<N:=by linarith only [n]
  have pos:0<c:=by linarith only [cp,n]
  have denom:0<c-2/f.δ:=by
    apply sub_pos.mpr;rw [div_lt_iff₀ fd]
    nlinarith only [mul_le_mul_of_nonneg_right cp fd.le,fl]
  have inv:1≤(1+f.θ+8)^2:=by nlinarith only [z.1,sq_nonneg f.θ]
  have s:1/c≤f.s:=by
    change 1/c≤(1+f.θ+8)^2/(c-2/f.δ);rw [div_le_div_iff₀ pos denom]
    have p:=div_nonneg (by norm_num : (0:ℝ)≤2) fd.le
    nlinarith only [mul_le_mul_of_nonneg_right inv pos.le,p]
  refine ⟨?_,s,fu.trans ((div_le_div_iff₀ np (by norm_num:(0:ℝ)<10^9)).mpr (by linarith only [n]))⟩
  apply (mul_le_mul_iff_right₀ np).mp
  dsimp only [μ] at q
  nlinarith only [q,fl,fs]
lemma centers {N c e v B:ℝ} (n:10^27≤N) (cp:10^24*N≤c) (ep:|e|≤μ) (vp:|v|≤μ) (w p:State):
    let f:=frame N c e;let g:=frame N c v
    Corridor B f w→Corridor B g p→|p.X g B|≤8→|w.E-p.E|+|w.h-p.h|≤f.δ/100000→
    |W w f-W p g|≤f.δ/4:=by
  intro f g A Z raw H
  let ρ:=100*|e-v|/N
  have np:0<N:=by linarith only [n]
  have b:0<B:=by linarith only [A.large]
  have rp:0≤ρ:=by dsimp only [ρ];positivity
  have geo:RelayLip.Close f g ρ:=parametric n cp ep vp
  obtain ⟨aa,bb,_,_⟩:=same_geometry geo
  have d:=main n cp ep
  have du:|e-v|≤2*μ:=(abs_sub _ _).trans (by linarith only [ep,vp])
  have ρu:ρ≤f.δ/10^6:=by
    rw [show ρ=100*|e-v|/N from rfl,div_le_iff₀ np];dsimp only [μ] at du
    nlinarith only [du,d.2.2.1]
  have pos:0≤f.δ:=d.1.le
  have q:=initial_scores b (by positivity : 0≤f.δ/100000) rp A Z raw
    (by linarith only [H,abs_nonneg (w.h-p.h)]) (by linarith only [H,abs_nonneg (w.E-p.E)]) aa bb geo.k
  nlinarith only [q.2.1,ρu,d.1]
end LogisticUniformCollision.Param
