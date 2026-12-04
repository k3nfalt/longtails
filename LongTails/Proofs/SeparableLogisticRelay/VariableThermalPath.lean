import LongTails.Proofs.SeparableLogisticRelay.VariableThermalState
import LongTails.Proofs.SeparableLogisticRelay.WideThermalDuration

namespace LogisticUniformCollision.Balanced.Wide.Variable

open Replay Param Real Set

lemma controlled {B D:ℝ} {f:Frame} {w:State} (big:10^50≤B) (C:Coeff f) (k:f.k∈Icc (0:ℝ) 4)
    (dp:0≤f.δ) (du:f.δ≤1/100) (θ:0≤f.θ) (sp:0≤f.s) (heat:1000≤D) (band:1000*D≤log B)
    (budget:(B*f.δ)*exp 16≤exp (log B-exp 16)) (active:B*f.δ≤U f w B)
    (start:y f w B≤log B) (height:100*log B≤B*w.h) (K i:ℕ) (ik:i≤K) (pow:(1+50*f.δ)^K≤D/100)
    (raw:∀ j ≤ i,|u f (orbit B f w j) B|≤width B (y f (orbit B f w j) B)):
    let p:=orbit B f w
    1+excess B (y f (p i) B)≤(1+50*f.δ)^i ∧ (∀ j ≤ i,y f (p j) B≤y f (p i) B) ∧
      (p i).h≤w.h+((i:ℝ)/B)*f.s:=by
  intro p
  have bp:0<B:=by linarith only [big]
  induction i with
  | zero=>
    change 1+excess B (y f w B)≤_ ∧ _ ∧ w.h≤_
    rw [show excess B (y f w B)=0 from max_eq_left (by linarith only [start])]
    simp only [add_zero,pow_zero,le_refl,Nat.cast_zero,zero_div,zero_mul,and_true,true_and]
    intro j le;have z:j=0:=by omega
    rw [z]
  | succ i ih=>
    obtain ⟨old,order,cost⟩:=ih (by omega) (fun j l=>raw j (by omega))
    let a:=p i;let b:=p (i+1)
    have eq:b=realStep B f a:=at_step B f w i
    have h:100*log B≤B*a.h:=height.trans (mul_le_mul_of_nonneg_left (Replay.height f B w i sp).1 bp.le)
    have chain:(1+50*f.δ)^i≤D/100:=(pow_le_pow_right₀ (by linarith only [dp]:1≤1+50*f.δ) (by omega : i≤K)).trans pow
    have d:1+excess B (y f a B)≤D/100:=old.trans chain
    have upper:y f a B≤2*log B:=by linarith only [d,(show y f a B-log B≤excess B (y f a B) from le_max_right ..),band,heat]
    have current:|u f a B|≤width B (y f a B):=raw i (by omega)
    have tiny:|u f a B|≤10*log B:=by change _≤16+2*excess B (y f a B) at current;linarith only [d,current,band,heat]
    have inc:y f a B≤y f b B:=eq ▸ positive_step C k big h tiny upper (mul_nonneg bp.le dp)
    have init:y f w B≤y f a B:=order 0 (Nat.zero_le _)
    have odds:B*f.δ≤U f a B:=active.trans (exp_le_exp.mpr init)
    have post:|u f (realStep B f a) B|≤width B (y f (realStep B f a) B):=eq ▸ raw (i+1) le_rfl
    have rate:=slow big C k dp du θ odds budget current post
    have off:=quiet C big h (abs_le.mp tiny).2 upper
    have b1:1≤B:=by linarith only [big]
    have r:weights B f a 2≤1/B:=off.trans (one_div_le_one_div_of_le bp (by
      simpa only [pow_one] using pow_le_pow_right₀ b1 (show 1≤32 by decide)))
    have grow:b.h=a.h+f.s*weights B f a 2:=(Reset.raw_step B f w i).2.2
    change 1+excess B (y f b B)≤_ ∧ _ ∧ b.h≤_
    refine ⟨?_,?_,?_⟩
    · rw [eq,pow_succ,mul_comm ((1+50*f.δ)^i)]
      exact rate.trans (mul_le_mul_of_nonneg_left old (by linarith only [dp]))
    · intro j le;rcases lt_or_eq_of_le le with lt|rfl
      · exact (order j (by omega)).trans inc
      · exact le_rfl
    · rw [grow,Nat.cast_succ,add_div,add_mul];change a.h≤_ at cost
      nlinarith only [cost,mul_le_mul_of_nonneg_left r sp]

end LogisticUniformCollision.Balanced.Wide.Variable
