import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmClimb
import LongTails.Proofs.SeparableLogisticRelay.AdjustableLanding
import LongTails.Proofs.SeparableLogisticRelay.AdjustableReplay
import LongTails.Proofs.SeparableLogisticRelay.AdjustableSplice
namespace LogisticUniformCollision.HighBox
open Real Set Replay Adjustable LongTails.Proofs.SeparableLogisticMixedRows
noncomputable def tapped (B t:ℝ) (f:Frame) (p:State):=p.add f (weights B f p 0) (weights B f p 1) t
lemma actual_tap (B:ℝ) (f:Frame) (p:State):tapped B (weights B f p 2) f p=realStep B f p:=rfl
lemma tap_guard {f:Frame} {M t e B ε:ℝ} (p:State) (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10))
    (dp:0<f.δ) (du:f.δ≤1/1000) (sp:0≤f.s) (mp:0≤M) (bp:0≤B)
    (tp:t∈Icc (1/8:ℝ) (1/4)) (tap0:|M*drift f-f.b/8|≤f.δ)
    (_ep:0≤e) (near:same f e p (mix M f.k f.s f.δ)) (ee:e≤1/1000)
    (G:∀i j,|gram (Param.lift f) i j|≤1) (freeze:exp (-(B/1000))≤ε):
    let w:=mix M f.k f.s f.δ;let p':=tapped B t f p;let q:=w.add f 0 1 t
    same f (e+2*ε) p' q ∧ p.second f≤0 ∧ (e+2*ε≤1/1000 → p'.first≤0):=by
  intro w p' q
  have r:=junction θ kr dp.le du mp sp tp tap0
  obtain ⟨a,b,_,x,_,_⟩:=r
  have v:=near 0;change |p.first-w.first|≤e at v
  have wv:=near 1;change |p.second f-w.second f|≤e at wv
  change _≤w.first at a;change w.second f≤_ at b;change q.first≤_ at x
  have h1:1/1000≤p.first:=by linarith only [a,(abs_le.mp v).1,ee]
  have h2:p.second f≤ -(1/1000):=by linarith only [b,(abs_le.mp wv).2,ee]
  let r0:=weights B f p 0;let r1:=weights B f p 1
  have A:|r0-0|≤ε:=by
    change |sigmoid (-(B*p.first))-0|≤_;have z:=binary (m:=(1/1000:ℝ)) bp (Or.inl ⟨rfl,h1⟩)
    convert z.trans (by convert freeze using 2; ring) using 1
  have C:|r1-1|≤ε:=by
    change |sigmoid (-(B*p.second f))-1|≤_;have z:=binary (m:=(1/1000:ℝ)) bp (Or.inr ⟨rfl,h2⟩)
    convert z.trans (by convert freeze using 2; ring) using 1
  have close:same f (e+2*ε) p' q:=by
    intro i;change |margin (p.add f r0 r1 t) f i-margin (w.add f 0 1 t) f i|≤_
    rw [IntegerSeed.replay,IntegerSeed.replay];simp only [Fin.sum_univ_three]
    let g j:=gram (Param.lift f) j i
    change |margin p f i+(r0*g 0+r1*g 1+t*g 2)-(margin w f i+(0*g 0+1*g 1+t*g 2))|≤_
    rw [show margin p f i+(r0*g 0+r1*g 1+t*g 2)-(margin w f i+(0*g 0+1*g 1+t*g 2))=(margin p f i-margin w f i)+((r0-0)*g 0+(r1-1)*g 1) by ring]
    have m0:|(r0-0)*g 0|≤ε:=by rw [abs_mul];simpa using mul_le_mul A (G 0 i) (abs_nonneg _) ((abs_nonneg _).trans A)
    have m1:|(r1-1)*g 1|≤ε:=by rw [abs_mul];simpa using mul_le_mul C (G 1 i) (abs_nonneg _) ((abs_nonneg _).trans C)
    exact (abs_add_le ..).trans (by linarith only [near i,abs_add_le ((r0-0)*g 0) ((r1-1)*g 1),m0,m1])
  refine ⟨close,by linarith only [h2],?_⟩
  intro small;have pp:=close 0;change |p'.first-q.first|≤e+2*ε at pp;linarith only [small,x,(abs_le.mp pp).2]
end LogisticUniformCollision.HighBox
