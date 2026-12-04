import LongTails.Proofs.SeparableLogisticRelay.RelayWarmStripStep
import LongTails.Proofs.SeparableLogisticRelay.RelayFiniteStrip
namespace LogisticUniformCollision.Balanced
open Replay Set LogisticUniformRelay
lemma moving {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (geom:Coeff f) (pitch:f.k=4) (axial:0≤f.s)
    (base:1≤U f w B) (height:1/8≤w.h) (β:B*f.δ∈Icc (0:ℝ) (1/100)) (K:ℕ)
    (limit:100*(U f w B+(8*(B*f.δ))*K)≤B):
    let p:=orbit B f w
    ∀i≤K,(∀ j < i,|u f (p j) B|≤1)→
       U f w B+(B*f.δ/10)*i≤U f (p i) B ∧ U f (p i) B≤U f w B+8*(B*f.δ)*i ∧
       (p i).h≤w.h+((i:ℝ)/B)*f.s:=by
  intro p i le hist
  have bp:0<B:=by linarith only [b]
  induction i with
  | zero=>simp [p,orbit]
  | succ i ih=>
    have il:i<K:=by omega
    obtain ⟨old0,old1,hs⟩:=ih il.le (fun j hj=>hist j (by omega))
    have bu:1≤U f (p i) B:=by nlinarith only [base,old0,mul_nonneg β.1 (Nat.cast_nonneg (α:=ℝ) i)]
    have top:100*U f (p i) B≤B:=by
      have ic:(i:ℝ)≤K:=by exact_mod_cast il.le
      nlinarith only [old1,limit,mul_le_mul_of_nonneg_left ic β.1]
    have H:=height.trans (Replay.height f B w i axial).1
    have eq:p (i+1)=realStep B f (p i):=at_step B f w i
    obtain ⟨gain,cold⟩:=moving_step geom b H (hist i (by omega)) bu top β pitch
    rw [←eq] at gain
    have heat:(p (i+1)).h=(p i).h+f.s*weights B f (p i) 2:=(Reset.raw_step B f w i).2.2
    have quiet:weights B f (p i) 2≤1/B:=(le_div_iff₀ bp).mpr (by rwa [mul_comm])
    have add:=mul_le_mul_of_nonneg_left quiet axial
    rw [Nat.cast_succ];refine ⟨by nlinarith only [gain.1,old0],by nlinarith only [gain.2,old1],?_⟩
    rw [heat];simp only [div_eq_mul_inv,one_mul] at hs add ⊢;nlinarith only [hs,add]
end LogisticUniformCollision.Balanced
