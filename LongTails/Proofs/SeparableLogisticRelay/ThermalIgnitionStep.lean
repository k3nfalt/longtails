import LongTails.Proofs.SeparableLogisticRelay.MovingThermal

namespace LogisticUniformCollision.Balanced

open Replay Real Set

lemma ignition_step {B:ℝ} {f:Frame} {w:State} (big:10^50≤B) (C:Coeff f)
    (pitch:f.k=4) (height:1/8≤w.h) (raw:|u f w B|≤1) (bd:1≤B*f.δ)
    (cap:100*U f w B≤B) :
    let A:=U f w B;let v:=realStep B f w;let β:=B*f.δ
    A≤U f v B ∧ β/8≤(y f v B+U f v B)-(y f w B+A) ∧
      U f v B≤max (8*β*exp β) (A+8*β) ∧ B*weights B f w 2≤1 ∧
      1/(1+4*A)≤weights B f w 1 :=by
  intro A v β
  let q:=weights B f w 1;let r:=weights B f w 2
  have bp:0<B:=by linarith only [big]
  have ap:0<A:=exp_pos _
  have bet:0≤β:=by change 1≤β at bd;linarith only [bd]
  have rc:=geometric_cold C big height (raw.trans (by linarith only [big])) (by change 100*A≤B at cap;linarith only [cap,ap])
  have rq:r≤1/B:=(le_div_iff₀ bp).mpr (by change B*r≤1 at rc;nlinarith only [rc])
  have rp:0≤r:=(Reset.probabilities B f w 2).1
  have qt:q≤1:=(Reset.probabilities B f w 1).2
  have z:|-f.a*u f w B|≤1:=by
    rw [abs_mul,abs_neg];apply (mul_le_mul (show |f.a|≤1 by rw [abs_le];constructor <;> linarith only [C.aa.1,C.aa.2]) raw (abs_nonneg _) zero_le_one).trans;norm_num
  let t:=exp (-f.a*u f w B)
  have ex:=odds A (-f.a*u f w B) ap.le (abs_le.mp z)
  have tp:0<t:=exp_pos _
  have frac:q=1/(1+A*t):=(pair f w B).2
  have den:0<1+A*t:=by positivity
  have qlo:1/(1+4*A)≤q:=by
    rw [frac];apply one_div_le_one_div_of_le den
    nlinarith only [mul_le_mul_of_nonneg_left ex.2 ap.le]
  have prod:(1/4:ℝ)≤(1+A)*q:=by rw [frac,mul_one_div,le_div_iff₀ den];nlinarith only [mul_le_mul_of_nonneg_left ex.2 ap.le]
  have rat:(1+A)*r≤1/50:=by
    have up:(1+A)*(1/B)≤1/50:=by rw [mul_one_div,div_le_iff₀ bp];change 100*A≤B at cap;linarith only [cap,big]
    exact (mul_le_mul_of_nonneg_left rq (by linarith only [ap])).trans up
  have live:1/8≤(1+A)*(q-4*r):=by nlinarith only [prod,rat]
  have inc:0≤q-4*r:=by
    by_contra! no
    have bad:=mul_neg_of_pos_of_neg (show 0<1+A by linarith only [ap]) no
    linarith only [bad,live]
  let d:=β*(q-4*r)
  have dl:0≤d:=mul_nonneg bet inc
  have du:d≤β:=by dsimp only [d];nlinarith only [mul_le_mul_of_nonneg_left qt bet,mul_nonneg bet rp]
  have ye:y f v B=y f w B+d:=by dsimp only [v,y,realStep,State.add,d,β,q,r];rw [pitch];ring
  have ue:U f v B=A*exp d:=by change exp (y f v B)=exp (y f w B)*exp d;rw [ye,exp_add]
  have floor:A*(1+d)≤U f v B:=by rw [ue];apply mul_le_mul_of_nonneg_left _ ap.le;linarith only [add_one_le_exp d]
  refine ⟨by nlinarith only [floor,mul_nonneg ap.le dl],?_,?_,rc,qlo⟩
  · rw [ye];dsimp only [d] at floor ⊢
    nlinarith only [floor,mul_le_mul_of_nonneg_left live bet]
  · by_cases low:A≤8*β
    · rw [ue];apply le_trans _ (le_max_left ..)
      exact mul_le_mul low (exp_le_exp.mpr du) (exp_pos _).le (by positivity)
    · have one:1≤A:=by change 1≤β at bd;linarith only [lt_of_not_ge low,bd]
      obtain ⟨vel,_⟩:=hot_step C big height raw one cap bet (le_of_not_ge low) pitch
      apply le_trans _ (le_max_right ..)
      have high : U f v B-A≤8*β:=vel.2
      linarith only [high]

end LogisticUniformCollision.Balanced
