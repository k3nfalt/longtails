import LongTails.Proofs.SeparableLogisticRelay.ThermalIgnitionStep

namespace LogisticUniformCollision.Balanced

open Replay Real Set

lemma ignition_window {B β:ℝ} {f:Frame} {w:State} (big:10^50≤B) (C:Coeff f)
    (pitch:f.k=4) (axial:0≤f.s) (height:1/8≤w.h) (bd:1≤β) (βeq:B*f.δ=β)
    (_floor:100≤B*U f w B) (base:U f w B≤1) (K:ℕ)
    (cap:100*(8*β*exp β+8*β*(K:ℝ))≤B) (i:ℕ) (il:i≤K)
    (history:∀ j < i,|u f (orbit B f w j) B|≤1) :
    let v:=orbit B f w i;let A:=U f w B;let Z:=U f v B
    A≤Z ∧ Z≤8*β*exp β+8*β*(i:ℝ) ∧
      y f w B+A+β*(i:ℝ)/8≤y f v B+Z ∧ v.h≤w.h+((i:ℝ)/B)*f.s :=by
  intro v A Z
  let p:=orbit B f w
  have bp:0<B:=by linarith only [big]
  have bet:0≤β:=by linarith only [bd]
  have ex:1≤exp β:=one_le_exp bet
  have high:1≤8*β*exp β:=by nlinarith only [mul_le_mul_of_nonneg_left ex bet,bd]
  induction i with
  | zero => simpa [v,Z,A,orbit] using (show U f w B≤8*β*exp β from base.trans high)
  | succ i ih =>
    have stay:i≤K:=by omega
    obtain ⟨lo,up,pot,height'⟩:=ih stay (fun j lt=>history j (by omega))
    change A≤U f (p i) B at lo
    change U f (p i) B≤8*β*exp β+8*β*(i:ℝ) at up
    change y f w B+A+β*(i:ℝ)/8≤y f (p i) B+U f (p i) B at pot
    change (p i).h≤w.h+((i:ℝ)/B)*f.s at height'
    have idx:(i:ℝ)≤K:=by exact_mod_cast stay
    have limit:100*U f (p i) B≤B:=by nlinarith only [up,cap,mul_le_mul_of_nonneg_left idx bet]
    have h':1/8≤(p i).h:=height.trans (Replay.height f B w i axial).1
    obtain ⟨mon,vel,ceil,smoke,_⟩:=ignition_step big C pitch h' (history i (by omega)) (βeq ▸ bd) limit
    have step:p (i+1)=realStep B f (p i):=at_step B f w i
    rw [←step] at mon vel ceil
    rw [βeq] at vel ceil
    change A≤U f (p (i+1)) B ∧ U f (p (i+1)) B≤8*β*exp β+8*β*((i+1:ℕ):ℝ) ∧
      y f w B+A+β*((i+1:ℕ):ℝ)/8≤y f (p (i+1)) B+U f (p (i+1)) B ∧
      (p (i+1)).h≤w.h+(((i+1:ℕ):ℝ)/B)*f.s
    rw [Nat.cast_succ]
    have last:(p (i+1)).h=(p i).h+f.s*weights B f (p i) 2:=by rw [step];rfl
    have r:weights B f (p i) 2≤1/B:=(le_div_iff₀ bp).mpr (by nlinarith only [smoke])
    refine ⟨lo.trans mon,ceil.trans (max_le ?_ ?_),by linarith only [pot,vel],?_⟩
    · nlinarith only [bet,mul_nonneg bet (Nat.cast_nonneg i (α:=ℝ))]
    · nlinarith only [up]
    · simp only [div_eq_mul_inv,one_mul] at r height' ⊢
      nlinarith only [height',last,mul_le_mul_of_nonneg_left r axial]

end LogisticUniformCollision.Balanced
