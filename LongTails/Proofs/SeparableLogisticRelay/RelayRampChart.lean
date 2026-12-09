import LongTails.Proofs.SeparableLogisticRelay.RelayRampTube
import LongTails.Proofs.SeparableLogisticRelay.RelayMovingChart
namespace LogisticUniformCollision.Balanced
open Replay Param Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma launch {B A:ℝ} (large:10^50≤B) (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w)
    (O:ℝ→Prop) (init:span (fun x=>(u (f x) (w x) B+1)/2) O)
    (J:ℕ) (geom:∀x,O x→Coeff (f x)) (θ:∀x,O x→(f x).θ∈Icc (0:ℝ) 1)
    (pitch:∀x,O x→(f x).k=4) (axial:∀x,O x→0≤(f x).s)
    (base:∀x,O x→2*A≤U (f x) (w x) B) (H:∀x,O x→1/8≤(w x).h)
    (β:∀x,O x→B*(f x).δ∈Icc (0:ℝ) (1/100)) (min:1≤A)
    (limit:∀x,O x→2*U (f x) (w x) B≤B/100) (size:(2:ℝ)^J≤B/1000)
    (resource:(J:ℝ)/A+3*(2:ℝ)^J/B≤1/100) (short:(J:ℝ)/B≤1/100):
    let p:=fun x i=>orbit B (f x) (w x) i
    span (fun x=>(u (f x) (p x J) B+(2:ℝ)^J)/(2*(2:ℝ)^J)) (fun x=>
      O x ∧ (∀ i < J,|u (f x) (p x i) B|≤(2:ℝ)^i ∧ U (f x) (p x i) B≤2*U (f x) (w x) B) ∧
      A≤U (f x) (p x J) B ∧ U (f x) (p x J) B≤2*U (f x) (w x) B ∧ (p x J).h≤(w x).h+(f x).s/100 ∧
      y (f x) (p x J) B-y (f x) (w x) B∈Icc (-(B*(f x).δ)) (2*(B*(f x).δ))):=by
  intro p
  let X:=fun i x=>u (f x) (p x i) B
  have ci (i:ℕ):Continuous (X i):=continuous_const.mul (iter f CF B w CW i).1
  have bp:0<B:=by linarith only [large]
  have ap:0<A:=by linarith only [min]
  have details (x:ℝ) (o:O x) (i:ℕ) (il:i≤J) (hist:∀ j < i,|X j x|≤(2:ℝ)^j):=
    ramp_tube large (geom x o) (θ x o).1 (pitch x o) (H x o) (axial x o) (base x o) ap (limit x o) (β x o) J size resource short i il hist
  have flip (i:ℕ) (il:i<J) (x:ℝ) (o:O x) (hist:∀ j < i,|X j x|≤(2:ℝ)^j):
      (X i x= -((2:ℝ)^i)→(2:ℝ)^(i+1)≤X (i+1) x) ∧ (X i x=(2:ℝ)^i→X (i+1) x≤ -((2:ℝ)^(i+1))):=by
    obtain ⟨_,lo,upper,_⟩:=details x o i il.le hist
    have h:(1/8:ℝ)≤(p x i).h:=(H x o).trans (Replay.height (f x) _ _ _ (axial x o)).1
    have r:(2:ℝ)^i≤B/1000:=(pow_le_pow_right₀ (by norm_num) il.le).trans size
    have cap:U (f x) (p x i) B≤B/100:=upper.trans (limit x o)
    have edge (raw:|X i x|≤(2:ℝ)^i):=
      ramp (geom x o) (θ x o) (one_le_pow₀ (by norm_num:(1:ℝ)≤2)) (min.trans lo)
        (by linarith only [cap]:100*U (f x) (p x i) B≤B) (by linarith only [r,large]:100*(2:ℝ)^i≤B)
        (geometric_cold (geom x o) large h (raw.trans r) (cap.trans (by linarith only [large])))
    have eq:p x (i+1)=realStep B (f x) (p x i):=at_step B (f x) (w x) i
    constructor
    · intro hx;change (2:ℝ)^(i+1)≤u (f x) (p x (i+1)) B;rw [eq,pow_succ,mul_comm]
      exact (edge (by rw [hx,abs_neg,abs_of_nonneg (by positivity)])).2 hx
    · intro hx;change u (f x) (p x (i+1)) B≤ -((2:ℝ)^(i+1));rw [eq,pow_succ,mul_comm]
      simpa only [neg_mul] using (edge (by rw [hx,abs_of_nonneg (by positivity)])).1 hx
  have initial:span (fun x=>(X 0 x+(2:ℝ)^0)/(2*(2:ℝ)^0)) O:=by simpa [p,X,orbit] using init
  obtain ⟨a,b,ab,ed,all⟩:=finite_strip X ci (fun i=>(2:ℝ)^i) (fun _=>by positivity) initial flip
  refine ⟨a,b,ab,ed,?_⟩
  intro x hx;obtain ⟨⟨o,hist⟩,raw⟩:=all x hx
  obtain ⟨E,lo,hi,h⟩:=details x o J le_rfl hist
  exact ⟨⟨o,fun i il=>⟨hist i il,(details x o i il.le (fun j jh=>hist j (by omega))).2.2.1⟩,lo,hi,h,E⟩,raw⟩
end LogisticUniformCollision.Balanced
