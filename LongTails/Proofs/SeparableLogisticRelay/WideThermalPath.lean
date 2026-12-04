import LongTails.Proofs.SeparableLogisticRelay.WideThermalStep

namespace LogisticUniformCollision.Balanced.Wide

open Replay Param Real Set

lemma growth_path {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (k:f.k=4)
    (dp:0≤f.δ) (du:f.δ≤1/100) (θ:0≤f.θ) (band:1000*(B*f.δ)≤log B)
    (start:y f w B≤log B) (i:ℕ) (raw:∀ j ≤ i,|u f (orbit B f w j) B|≤width B (y f (orbit B f w j) B)):
    1+excess B (y f (orbit B f w i) B)≤(1+50*f.δ)^i:=by
  induction i with
  | zero=>change 1+max 0 (y f w B-log B)≤_;rw [max_eq_left (by linarith only [start]),add_zero,pow_zero]
  | succ i ih=>
    let p:=orbit B f w
    have one:=raw i (by omega);have two:=raw (i+1) le_rfl
    have eq:p (i+1)=realStep B f (p i):=at_step B f w i
    change |u f (p (i+1)) B|≤width B (y f (p (i+1)) B) at two
    rw [eq] at two
    have up:=slow b C k dp du θ band one two
    change 1+excess B (y f (p (i+1)) B)≤_
    rw [eq,pow_succ,mul_comm ((1+50*f.δ)^i)]
    exact up.trans (mul_le_mul_of_nonneg_left (ih (fun j l=>raw j (by omega))) (by linarith only [dp]))

lemma prefix_path {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (C:Coeff f) (k:f.k=4)
    (dp:0≤f.δ) (du:f.δ≤1/100) (θ:0≤f.θ) (sp:0≤f.s) (band:1000*(B*f.δ)≤log B) (heat:1000≤B*f.δ)
    (start:y f w B≤log B) (height:1/8≤w.h) (K i:ℕ) (ik:i≤K)
    (pow:(1+50*f.δ)^K≤(B*f.δ)/100)
    (raw:∀ j ≤ i,|u f (orbit B f w j) B|≤width B (y f (orbit B f w j) B)):
    let p:=orbit B f w
    y f (p i) B≤log B+(B*f.δ)/100 ∧
    (∀ j ≤ i,y f (p j) B≤y f (p i) B) ∧ (p i).h≤w.h+((i:ℝ)/B)*f.s:=by
  intro p
  have bp:0<B:=by linarith only [b]
  have w0 (j:ℕ):1≤(1+50*f.δ)^j:=one_le_pow₀ (by linarith only [dp])
  have g (j:ℕ) (l:j ≤ i):1+excess B (y f (p j) B)≤(B*f.δ)/100:=
    (growth_path b C k dp du θ band start j (fun t lt=>raw t (lt.trans l))).trans
    ((pow_le_pow_right₀ (by linarith only [dp]:1≤1+50*f.δ) (l.trans ik)).trans pow)
  have ub (j:ℕ) (l:j ≤ i):y f (p j) B≤log B+(B*f.δ)/100:=by
    have d:y f (p j) B-log B≤excess B (y f (p j) B):=le_max_right ..
    linarith only [d,g j l]
  have bounds (j:ℕ) (l:j ≤ i):|u f (p j) B|≤10*log B:=by
    have a:=raw j l
    change _≤16+2*excess B (y f (p j) B) at a
    linarith only [a,g j l,heat,band]
  have H (j:ℕ):1/8≤(p j).h:=height.trans (Replay.height f B w j sp).1
  have mono (j:ℕ) (l:j < i):y f (p j) B≤y f (p (j+1)) B:=by
    rw [show p (j+1)=realStep B f (p j) from at_step B f w j]
    exact positive_step C k b (H j) (bounds j l.le) (by linarith only [ub j l.le,band,heat]) (by linarith only [heat])
  have all (j:ℕ) (l:j ≤ i): (∀ t ≤ j,y f (p t) B≤y f (p j) B) ∧ (p j).h≤w.h+((j:ℝ)/B)*f.s:=by
    induction j with
    | zero=>constructor
            · intro t lt;have z:t=0:=by omega
              rw [z]
            · change w.h≤w.h+((0:ℕ):ℝ)/B*f.s;simp
    | succ j ih=>
      obtain ⟨order,h⟩:=ih (by omega)
      have lt:j < i:=by omega
      have rc:=quiet C b (H j) ((abs_le.mp (bounds j lt.le)).2) (by linarith only [ub j lt.le,band,heat])
      have g1:1≤B:=by linarith only [b]
      have r:weights B f (p j) 2≤1/B:=rc.trans (one_div_le_one_div_of_le bp (by
        simpa only [pow_one] using pow_le_pow_right₀ g1 (show 1≤32 by decide)))
      constructor
      · intro t tl;rcases lt_or_eq_of_le tl with strict|rfl
        · exact (order t (by omega)).trans (mono j lt)
        · exact le_rfl
      · have grow:(p (j+1)).h=(p j).h+f.s*weights B f (p j) 2:=(Reset.raw_step B f w j).2.2
        rw [grow,Nat.cast_succ,add_div,add_mul]
        nlinarith only [h,mul_le_mul_of_nonneg_left r sp]
  obtain ⟨order,h⟩:=all i le_rfl;exact ⟨ub i le_rfl,order,h⟩

end LogisticUniformCollision.Balanced.Wide
