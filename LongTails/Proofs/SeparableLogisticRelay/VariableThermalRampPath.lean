import LongTails.Proofs.SeparableLogisticRelay.VariableThermalState
import LongTails.Proofs.SeparableLogisticRelay.WideThermalRampPrice
namespace LogisticUniformCollision.Balanced.Wide.Variable
open Replay Real Set
lemma ramp_path {B D:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (k:f.k∈Icc (0:ℝ) 4)
    (dp:0≤f.δ) (du:f.δ≤1/100) (sp:0≤f.s) (θ:0≤f.θ)
    (ht:100*log B≤B*w.h) (band:1000*D≤log B) (heat:1000≤D)
    (price:(rampTime B:ℝ)*(100*f.δ*log B)≤1) (size:exp 100≤log B)
    (lo:log B-100≤y f w B) (hi:y f w B≤log B+D/100) (i:ℕ) (lim:i≤rampTime B)
    (raw:∀ j ≤ i,|u f (orbit B f w j) B|≤width B (y f (orbit B f w j) B)+j):
    let p:=orbit B f w
    y f w B≤y f (p i) B ∧ y f (p i) B≤y f w B+i*(100*f.δ*log B) ∧ (p i).h≤w.h+((i:ℝ)/B)*f.s:=by
  intro p
  have bp:0<B:=by linarith only [b]
  let J:=rampTime B
  have lg:100≤log B:=by linarith only [band,heat]
  obtain ⟨_,cap,_,_⟩:=ramp_price (δ:=0) (β:=0) bp le_rfl (mul_zero B) (by linarith only [lg]) lg
  have g:0≤100*f.δ*log B:=mul_nonneg (mul_nonneg (by norm_num) dp) (by linarith only [lg])
  induction i with
  | zero=>change _≤y f w B ∧ y f w B≤_ ∧ w.h≤_;simp
  | succ i ih=>
    have ij:i≤J:=by change i+1≤J at lim;omega
    have ic:(i:ℝ)≤(J:ℝ):=by exact_mod_cast ij
    obtain ⟨base,en,h⟩:=ih ij (fun j le=>raw j (by omega))
    have e:y f (p i) B≤log B+D/100+1:=by nlinarith only [en,mul_le_mul_of_nonneg_right ic g,price,hi]
    have cur:=raw i (by omega)
    have tail:=raw (i+1) le_rfl
    have ex:excess B (y f (p i) B)≤log B/100:=by
      apply max_le <;> linarith only [band,heat,e]
    have rad:width B (y f (p i) B)+(i:ℝ)≤10*log B:=by
      dsimp only [width];linarith only [ex,cap,ic,lg]
    have eq:p (i+1)=realStep B f (p i):=at_step B f w i
    have H:=ht.trans (mul_le_mul_of_nonneg_left (Replay.height f B w i sp).1 bp.le)
    have high:y f (p i) B≤2*log B:=by linarith only [e,heat,band]
    have pos:=positive_step C k b H (cur.trans rad) high (mul_nonneg bp.le dp)
    have rs:=Reset.probabilities B f (p i) 2
    have zs:=Reset.probabilities B f (p i) 1
    have move:=(dynamics B f (p i)).1
    have energy:y f (p (i+1)) B≤y f (p i) B+(B*f.δ)*weights B f (p i) 1:=by
      rw [eq];exact upper bp.le dp k.1
    have m:=near_floor (x:=u f (p i) B) bp (by linarith only [C.aa.1]:0≤f.a) (lo.trans base)
    change B*R (U f (p i) B) _≤_ ∨ B*R (U f (p i) B) _≤_ at m
    rw [←(pair f (p i) B).1,←(pair f (p i) B).2] at m
    change |u f (p (i+1)) B|≤width B (y f (p (i+1)) B)+((i+1:ℕ):ℝ) at tail
    rw [Nat.cast_succ,←add_assoc] at tail
    rw [←eq] at move pos
    have step:=ramp_increment bp dp du lg size ex (ic.trans cap) rs.1 θ zs.1 m cur tail move energy
    have r:=quiet C b H ((abs_le.mp (cur.trans rad)).2) high
    have g1:1≤B:=by linarith only [b]
    have cold:weights B f (p i) 2≤1/B:=r.trans (one_div_le_one_div_of_le bp (by
      simpa only [pow_one] using (pow_le_pow_right₀ g1 (show 1≤32 by decide))))
    have grow:(p (i+1)).h=(p i).h+f.s*weights B f (p i) 2:=(Reset.raw_step B f w i).2.2
    refine ⟨base.trans pos,?_,?_⟩
    · rw [Nat.cast_succ];nlinarith only [step,en]
    · rw [grow,Nat.cast_succ,add_div,add_mul];nlinarith only [h,mul_le_mul_of_nonneg_left cold sp]

end LogisticUniformCollision.Balanced.Wide.Variable
