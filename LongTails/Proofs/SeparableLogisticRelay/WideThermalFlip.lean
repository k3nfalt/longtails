import LongTails.Proofs.SeparableLogisticRelay.WideThermalState

namespace LogisticUniformCollision.Balanced.Wide

open Replay Param Real Set

lemma endpoints {B s:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (pitch:f.k=4)
    (dp:0≤f.δ) (du:f.δ≤1/100) (theta:f.θ∈Icc (0:ℝ) 1) (ht:1/8≤w.h)
    (base:0≤y f w B) (en:y f w B≤2*log B) (edge:width B (y f w B)≤s) (hi:s≤10*log B):
    let v:=realStep B f w
    (u f w B= -s → 3*s+width B (y f v B)≤u f v B) ∧
    (u f w B=s → u f v B≤ -(3*s+width B (y f v B))):=by
  intro v
  let Y:=y f w B
  have bp:0<B:=by linarith only [b]
  have s16:16≤s:=by change 16+2*excess B Y≤s at edge;linarith only [edge,(show 0≤excess B Y from le_max_left ..)]
  have sp:0≤s:=by linarith only [s16]
  have room:1000*s≤B:=by linarith only [hi,log_room b,log_nonneg (show 1≤B by linarith only [b])]
  have small:9*s/10≤f.a*s:=by nlinarith only [mul_le_mul_of_nonneg_right C.aa.1 sp,sp]
  have ht0:9*s/10≤s:=by linarith only [sp]
  have z:=Reset.probabilities B f w 1
  have q:=Reset.probabilities B f w 0
  have r:=Reset.probabilities B f w 2
  obtain ⟨eq,en'⟩:=dynamics (B:=B) (w:=w) pitch
  have tick:y f v B≤Y+(B*f.δ)*weights B f w 1:=by
    have k:=mul_nonneg (mul_nonneg bp.le dp) r.1
    change y f v B=Y+(B*f.δ)*_ at en';nlinarith only [en',k]
  have at_edge (raw:u f w B≤s):=
    flip bp s16 dp du edge theta.1 theta.2 r.1 (normalized_cold C b ht
      (by apply (mul_le_mul_iff_right₀ bp).mp;dsimp only [u] at raw;nlinarith only [raw,room])
      (by apply (mul_le_mul_iff_right₀ bp).mp;dsimp only [y] at en;nlinarith only [en,log_room b,log_nonneg (show 1≤B by linarith only [b])]))
      q.1 z.1 tick (X:=u f v B)
  constructor
  · intro raw
    obtain ⟨gain,bal⟩:=gate bp base edge room small ht0
    have p:=pair f w B
    rw [raw,neg_mul_neg] at p
    apply (at_edge (raw.le.trans (by linarith only [sp]))).2
    · rwa [raw] at eq
    · rw [p.1,p.2];exact bal
    · rw [p.1];exact gain
  · intro raw
    obtain ⟨gain,bal⟩:=gate bp base edge room ht0 small
    have p:=pair f w B
    rw [raw,neg_mul] at p
    apply (at_edge raw.le).1
    · rwa [raw] at eq
    · rw [p.1,p.2];exact bal
    · rw [p.2];exact gain

end LogisticUniformCollision.Balanced.Wide
