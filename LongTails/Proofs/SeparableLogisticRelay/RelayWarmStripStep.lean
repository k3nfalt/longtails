import LongTails.Proofs.SeparableLogisticRelay.RelayIgnitionOrbit
namespace LogisticUniformCollision.Balanced
open Replay Real Set LogisticUniformRelay
lemma normalized_cold {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:10^50≤B) (height:1/8≤w.h)
    (lam:w.lam≤1/1000) (energy:w.E≤1/1000):B*weights B f w 2≤1:=by
  have bp:0<B:=by linarith only [b]
  have sc:1/1000≤w.third f:=by
    dsimp only [State.third]
    nlinarith only [mul_le_mul_of_nonneg_left energy C.kk.1,mul_le_mul_of_nonneg_left lam (by linarith only [C.bb.1]:0≤f.b),C.kk.2,C.bb.2,height]
  have z:=cold bp.le sc
  have l:Real.log B≤B/1000:=by
    have w:=Real.log_le_sub_one_of_pos (div_pos bp (by norm_num:(0:ℝ)<10^5))
    rw [Real.log_div bp.ne' (by norm_num),Real.log_pow] at w
    linarith only [w,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10),b]
  have q:=Real.exp_le_exp.mpr l
  rw [Real.exp_log bp] at q
  rw [neg_div] at z
  change weights B f w 2≤Real.exp (-(B/1000)) at z
  rw [Real.exp_neg] at z
  have high:=mul_le_mul_of_nonneg_right q (inv_nonneg.mpr (Real.exp_pos (B/1000)).le)
  rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at high
  exact (mul_le_mul_of_nonneg_left z bp.le).trans high
lemma geometric_cold {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:10^50≤B) (height:1/8≤w.h)
    (raw:|u f w B|≤B/1000) (cap:U f w B≤B):B*weights B f w 2≤1:=by
  have bp:0<B:=by linarith only [b]
  have e:y f w B≤Real.log B:=by have h:=Real.log_le_log (by exact Real.exp_pos _) cap;simpa only [U,Real.log_exp] using h
  have l:Real.log B≤B/1000:=by
    have w:=Real.log_le_sub_one_of_pos (div_pos bp (by norm_num:(0:ℝ)<10^5))
    rw [Real.log_div bp.ne' (by norm_num),Real.log_pow] at w
    linarith only [w,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10),b]
  apply normalized_cold C b height
  · apply (mul_le_mul_iff_right₀ bp).mp;dsimp only [u] at raw;nlinarith only [(abs_le.mp raw).2]
  · apply (mul_le_mul_iff_right₀ bp).mp;dsimp only [y] at e;nlinarith only [e,l]
lemma moving_step {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:10^50≤B) (height:1/8≤w.h) (raw:|u f w B|≤1)
    (base:1≤U f w B) (cap:100*U f w B≤B) (bd:B*f.δ∈Icc (0:ℝ) (1/100)) (pitch:f.k=4):
    U f (realStep B f w) B-U f w B∈Icc (B*f.δ/10) (8*(B*f.δ)) ∧ B*weights B f w 2≤1:=by
  let A:=U f w B
  let q:=weights B f w 1;let r:=weights B f w 2
  have bp:0<B:=by linarith only [b]
  have Rp:=Reset.probabilities B f w 2
  have rc:=geometric_cold C b height (raw.trans (by linarith only [b])) (by linarith only [cap,base])
  have rr:r≤1/(100*A):=by
    have hu:r≤1/B:=(le_div_iff₀ bp).mpr (by change r*B≤1;rwa [mul_comm])
    exact hu.trans (one_div_le_one_div_of_le (by dsimp only [A];positivity [show 0<U f w B from Real.exp_pos _]) cap)
  have am:|f.a|≤1:=abs_le.mpr ⟨by linarith only [C.aa.1],C.aa.2⟩
  have z:|-f.a*u f w B|≤1:=by rw [abs_mul,abs_neg];exact (mul_le_mul am raw (abs_nonneg _) zero_le_one).trans (by norm_num)
  have e:=odds A (-f.a*u f w B) (Real.exp_pos _).le (abs_le.mp z)
  have qr:q∈Icc (1/(5*A)) (4/A):=by simpa only [q,(pair f w B).2,R,A] using reciprocal base e
  obtain ⟨lo,hi⟩:=increment base bd qr Rp.1 rr
  have eq:U f (realStep B f w) B=A*Real.exp ((B*f.δ)*(q-4*r)):=by
    dsimp only [A,U,y,realStep,State.add,q,r];rw [pitch,←Real.exp_add];congr 1;ring
  rw [eq];exact ⟨⟨lo,hi⟩,rc⟩
end LogisticUniformCollision.Balanced
