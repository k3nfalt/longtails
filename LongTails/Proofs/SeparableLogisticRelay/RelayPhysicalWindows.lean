import LongTails.Proofs.SeparableLogisticRelay.RelayPhysicalDistortion
namespace LogisticUniformCollision.Param
open Replay Warm Set LogisticUniformRelay
lemma windows {N c e v B:ℝ} (n:10^27≤N) (cp:10^24*N≤c) (ep:|e|≤μ) (vp:|v|≤μ) (T:ℕ)
    (program:ℕ→Bool) (left right:ℕ→State):
    let f:=frame N c e;let g:=frame N c v
    let d:=fun i=>|(left i).E-(right i).E|+|(left i).h-(right i).h|
    let u:=fun i=>|(left i).X f B-(right i).X g B|
    10^8≤B→(∀i<T,left (i+1)=orbit B f (left i) 3 ∧ right (i+1)=orbit B g (right i) 3)→
    (∀i<T,Corridor B f (left i) ∧ Corridor B g (right i))→
    (∀i≤T,|(left i).X f B|≤8 ∧ |(right i).X g B|≤8)→
    (∀i<T,let l:ℝ:=if program i then 55/100 else 14/100
          let h:ℝ:=if program i then 86/100 else 37/100
          Warm.r B f (left i) 0 1∈Icc l h ∧ Warm.r B g (right i) 0 1∈Icc l h)→
    d T≤(1+4*(12000*f.δ))^T*(d 0+|e-v|)+4*(12000*f.δ/B)*u T:=by
  intro f g d u b steps geom raw mode
  have main':=main n cp ep
  have np:0<N:=by linarith only [n]
  have dd:0≤f.δ:=main'.1.le
  have cap:12000*f.δ≤1/4:=by
    have l:f.δ≤1/N:=main'.2.1
    have g:1/N≤1/48000:=by rw [div_le_div_iff₀ np (by norm_num : (0:ℝ)<48000)];linarith only [n]
    linarith only [l,g]
  have inc (i:ℕ) (lt:i<T):u i≤12000*(d i+|e-v|)+(12000/B)*u (i+1) ∧
      d (i+1)≤(1+12000*f.δ)*d i+(12000*f.δ/B)*u (i+1)+12000*f.δ*|e-v|:=by
    obtain ⟨ls,rs⟩:=steps i lt
    have z:=raw (i+1) (by omega)
    rw [ls,rs] at z
    have sel:=(mode i lt)
    have h:=step_distortion n cp ep vp (geom i lt).1 (geom i lt).2 (raw i lt.le).1 (raw i lt.le).2 z.1 z.2 (by
      cases h:program i with
      | true=>left;simpa only [h,ite_true] using sel
      | false=>right;simpa only [h,Bool.false_eq_true,ite_false] using sel)
    dsimp only [d,u];rw [ls,rs];exact h
  exact distortion (K:=12000) (by norm_num) (by linarith only [b]) dd cap (abs_nonneg _) d u
    (fun i=>add_nonneg (abs_nonneg _) (abs_nonneg _)) (fun _=>abs_nonneg _) T (fun i hi=>(inc i hi).2) (fun i hi=>(inc i hi).1)
end LogisticUniformCollision.Param
