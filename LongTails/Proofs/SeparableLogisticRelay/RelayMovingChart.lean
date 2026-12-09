import LongTails.Proofs.SeparableLogisticRelay.RelayMovingWindow
import LongTails.Proofs.SeparableLogisticRelay.CollisionContinuous
namespace LogisticUniformCollision.Balanced
open Replay Param Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma extend {B:ℝ} (large:10^50≤B) (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w)
    (O:ℝ→Prop) (init:span (fun x=>(u (f x) (w x) B+1)/2) O)
    (K:ℕ) (geom:∀x,O x→Coeff (f x)) (θ:∀x,O x→(f x).θ∈Icc (0:ℝ) 1)
    (pitch:∀x,O x→(f x).k=4) (axial:∀x,O x→0≤(f x).s)
    (base:∀x,O x→1≤U (f x) (w x) B) (H:∀x,O x→1/8≤(w x).h)
    (β:∀x,O x→B*(f x).δ∈Icc (0:ℝ) (1/100))
    (cap:∀x,O x→100*(U (f x) (w x) B+8*(B*(f x).δ)*K)≤B):
    let p:=fun x i=>orbit B (f x) (w x) i
    span (fun x=>(u (f x) (p x K) B+1)/2) (fun x=>
      O x ∧ (∀ i < K,|u (f x) (p x i) B|≤1 ∧ U (f x) (p x i) B≤U (f x) (w x) B+8*(B*(f x).δ)*i) ∧
      U (f x) (w x) B+((B*(f x).δ)/10)*K≤U (f x) (p x K) B ∧
      U (f x) (p x K) B≤U (f x) (w x) B+8*(B*(f x).δ)*K ∧ (p x K).h≤(w x).h+((K:ℝ)/B)*(f x).s):=by
  intro p
  let X:=fun i x=>u (f x) (p x i) B
  have ci (i:ℕ):Continuous (X i):=continuous_const.mul (iter f CF B w CW i).1
  have bp:0<B:=by linarith only [large]
  have details (x:ℝ) (o:O x) (i:ℕ) (il:i≤K) (hist:∀ j < i,|X j x|≤1):=
    moving large (geom x o) (pitch x o) (axial x o) (base x o) (H x o) (β x o) K (cap x o) i il hist
  have flip (i:ℕ) (il:i<K) (x:ℝ) (o:O x) (hist:∀ j < i,|X j x|≤1): (X i x= -1→1≤X (i+1) x) ∧ (X i x=1→X (i+1) x≤ -1):=by
    obtain ⟨lo,hi,_⟩:=details x o i il.le hist
    change U (f x) (w x) B+((B*(f x).δ)/10)*i≤U (f x) (p x i) B at lo
    change U (f x) (p x i) B≤U (f x) (w x) B+8*(B*(f x).δ)*i at hi
    have ic:(i:ℝ)≤K:=by exact_mod_cast il.le
    have b0:1≤U (f x) (p x i) B:=by nlinarith only [lo,base x o,mul_nonneg (β x o).1 (Nat.cast_nonneg (α:=ℝ) i)]
    have b1:100≤B*U (f x) (p x i) B:=by nlinarith only [large,mul_le_mul_of_nonneg_left b0 bp.le]
    have b2:100*U (f x) (p x i) B≤B:=by nlinarith only [hi,cap x o,mul_le_mul_of_nonneg_left ic (β x o).1]
    have h:(1/8:ℝ)≤(p x i).h:=(H x o).trans (Replay.height (f x) _ _ _ (axial x o)).1
    have step (raw:|X i x|≤1):=
      transverse (geom x o) (θ x o) (by linarith only [large]:100≤B) b1 b2
        (geometric_cold (geom x o) large h (raw.trans (by linarith only [large])) (by linarith only [b0,b2]))
    have eq:p x (i+1)=realStep B (f x) (p x i):=at_step B (f x) (w x) i
    constructor
    · intro hx;change 1≤u (f x) (p x (i+1)) B;rw [eq];exact (step (by rw [hx];norm_num)).2 hx
    · intro hx;change u (f x) (p x (i+1)) B≤ -1;rw [eq];exact (step (by rw [hx];norm_num)).1 hx
  have initial:span (fun x=>(X 0 x+1)/(2*1)) O:=by simpa [p,X,orbit] using init
  obtain ⟨a,b,ab,ed,all⟩:=finite_strip X ci (fun _=>1) (fun _=>by norm_num) initial flip
  refine ⟨a,b,ab,by simpa only [X,mul_one] using ed,?_⟩
  intro x hx;obtain ⟨⟨o,hist⟩,raw⟩:=all x hx
  obtain ⟨lo,hi,h⟩:=details x o K le_rfl hist
  refine ⟨⟨o,fun i il=>⟨hist i il,(details x o i il.le (fun j jh=>hist j (by omega))).2.1⟩,lo,hi,h⟩,?_⟩
  simpa only [X,mul_one] using raw
end LogisticUniformCollision.Balanced
