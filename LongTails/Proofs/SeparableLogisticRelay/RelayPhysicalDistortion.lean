import LongTails.Proofs.SeparableLogisticRelay.RelayCaptured
import LongTails.Proofs.SeparableLogisticRelay.RelaySlowDifference
import LongTails.Proofs.SeparableLogisticRelay.RelayCost
import LongTails.Proofs.SeparableLogisticRelay.RelayDistortion
namespace LogisticUniformCollision.Param
open Replay Warm Set LogisticUniformRelay RelayLip
lemma step_distortion {N c e v B:ℝ} (n:10^27≤N) (cp:10^24*N≤c) (ep:|e|≤μ) (vp:|v|≤μ) {w p:State} :
    let f:=frame N c e;let g:=frame N c v;let d:=|w.E-p.E|+|w.h-p.h|
    let q:=orbit B f w 3;let r':=orbit B g p 3
    let u:=|w.X f B-p.X g B|;let z:=|q.X f B-r'.X g B|
    let D:=|q.E-r'.E|+|q.h-r'.h|;let τ:=|e-v|
    Corridor B f w→Corridor B g p→|w.X f B|≤8→|p.X g B|≤8→|q.X f B|≤8→|r'.X g B|≤8→
    ((Warm.r B f w 0 1∈Icc (55/100:ℝ) (86/100) ∧ Warm.r B g p 0 1∈Icc (55/100:ℝ) (86/100)) ∨
      (Warm.r B f w 0 1∈Icc (14/100:ℝ) (37/100) ∧ Warm.r B g p 0 1∈Icc (14/100:ℝ) (37/100))) →
    u≤12000*(d+τ)+(12000/B)*z ∧ D≤(1+12000*f.δ)*d+(12000*f.δ/B)*z+12000*f.δ*τ:=by
  intro f g d q r' u z D τ A Z r0 r1 o0 o1 mode
  let ρ:=100*τ/N
  have np:0<N:=by linarith only [n]
  have rp:0≤ρ:=by dsimp only [ρ,τ];positivity
  have b:0<B:=by linarith only [A.large]
  have E:|w.E-p.E|≤d:=le_add_of_nonneg_right (abs_nonneg _)
  have H:|w.h-p.h|≤d:=le_add_of_nonneg_left (abs_nonneg _)
  have close:RelayLip.Close f g ρ:=parametric n cp ep vp
  have cc:=captured A Z close E H r0 r1 o0 o1 mode
  let F:=Warm.r B f w;let G:=Warm.r B g p
  let t:=|F 0 1-G 0 1|;let y:=|F 1 2-G 1 2|
  have temp:F 0 1∈Icc (1/8:ℝ) (7/8) ∧ G 0 1∈Icc (1/8:ℝ) (7/8):=by
    rcases mode with ⟨a,b⟩|⟨a,b⟩ <;> exact ⟨⟨by linarith only [a.1],by linarith only [a.2]⟩,⟨by linarith only [b.1],by linarith only [b.2]⟩⟩
  have sd:=shape_secant n cp ep vp
  obtain ⟨ag,bg,_,_⟩:=same_geometry close
  have dp:0≤d:=by dsimp only [d];positivity
  have initial:∀i,|scores f w i-scores g p i|≤13*d+3*(u/B)+4*ρ:=(initial_scores b dp rp A Z r1 E H ag bg close.k).2.2
  have gh:=ghost_sum b rp (unit_gram A) close.matrix initial (sensitive_near A r0 temp.1) (sensitive_near Z r1 temp.2)
  change dormant F G≤(13*d+3*(u/B)+4*ρ+9*ρ+t+y)/1000000 at gh
  obtain ⟨δ0,_,mass,_,_,s0,sd',_,_,_⟩:=main n cp ep
  change 0<f.δ at δ0;change 1/200≤N*f.δ at mass
  have sc:=slow_change (w:=w) (v:=p) (B:=B) A.pitch Z.pitch δ0.le ⟨s0.le,sd'⟩
  have slow:D≤d+f.δ*(t+5*y+5*dormant F G)+18*|f.δ-g.δ|:=by linarith only [sc,sd.2.2.1]
  exact one_cost (by linarith only [n]) A.large δ0.le mass dp (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) rp le_rfl sd.1 cc.1 cc.2 (by linarith only [gh]) slow
end LogisticUniformCollision.Param
