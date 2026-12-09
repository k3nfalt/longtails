import LongTails.Proofs.SeparableLogisticRelay.ThermalIgnitionWindow

namespace LogisticUniformCollision.Balanced

open Param Replay Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting

lemma ignite {B β T:ℝ} (big:10^50≤B) (bd:1≤β) (hot:1000*β≤log B) (K:ℕ)
    (lo:20*log B≤β*(K:ℝ)) (cap:8*β*exp β+8*β*(K:ℝ)≤T) (scale:100*T≤B)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (init:span (fun x=>(u (f x) (w x) B+1)/2) O) (geom:∀x,O x→Coeff (f x))
    (th:∀x,O x→(f x).θ∈Icc (0:ℝ) 1) (pitch:∀x,O x→(f x).k=4)
    (axis:∀x,O x→0≤(f x).s) (same:∀x,O x→B*(f x).δ=β)
    (H:∀x,O x→1/8≤(w x).h) (energy:∀x,O x→y (f x) (w x) B∈Icc (-(8/10)*log B) (-(6/10)*log B)) :
    let p:=fun x i=>orbit B (f x) (w x) i
    span (fun x=>(u (f x) (p x K) B+1)/2) (fun x=>O x ∧ U (f x) (p x K) B∈Icc (8*β) T ∧
      (p x K).h≤(w x).h+((K:ℝ)/B)*(f x).s ∧
      ∀ i < K,1/(1+4*T)≤weights B (f x) (p x i) 1) :=by
  intro p
  let X:=fun i x=>u (f x) (p x i) B
  have ci (i:ℕ):Continuous (X i):=continuous_const.mul (iter f CF B w CW i).1
  have bp:0<B:=by linarith only [big]
  have bet:0≤β:=by linarith only [bd]
  have logp:1000≤log B:=by linarith only [hot,bd]
  have resources:100*(8*β*exp β+8*β*(K:ℝ))≤B:=by linarith only [cap,scale]
  have start (x:ℝ) (o:O x):100≤B*U (f x) (w x) B ∧ U (f x) (w x) B≤1:=by
    have en:=energy x o
    refine ⟨?_,exp_le_one_iff.mpr (by linarith only [en.2,logp])⟩
    change 100≤B*exp (y (f x) (w x) B)
    rw [←exp_log bp,←exp_add,exp_log bp]
    have ex:=add_one_le_exp (log B+y (f x) (w x) B)
    linarith only [ex,en.1,logp]
  have details (x:ℝ) (o:O x) (i:ℕ) (il:i≤K) (hist:∀ j < i,|X j x|≤1):=
    ignition_window big (geom x o) (pitch x o) (axis x o) (H x o) bd (same x o)
      (start x o).1 (start x o).2 K resources i il hist
  have range (x:ℝ) (o:O x) (i:ℕ) (il:i≤K) (hist:∀ j < i,|X j x|≤1) :
      100≤B*U (f x) (p x i) B ∧ U (f x) (p x i) B≤T:=by
    obtain ⟨a,h,_,_⟩:=details x o i il hist
    have ic:(i:ℝ)≤K:=by exact_mod_cast il
    exact ⟨(start x o).1.trans (mul_le_mul_of_nonneg_left a bp.le),by nlinarith only [h,cap,mul_le_mul_of_nonneg_left ic bet]⟩
  have height' (x:ℝ) (o:O x) (i:ℕ):1/8≤(p x i).h:=(H x o).trans (Replay.height (f x) _ _ i (axis x o)).1
  have flip (i:ℕ) (il:i<K) (x:ℝ) (o:O x) (hist:∀ j < i,|X j x|≤1): (X i x= -1→1≤X (i+1) x) ∧ (X i x=1→X (i+1) x≤ -1):=by
    obtain ⟨b1,b2⟩:=range x o i il.le hist
    have po:0<U (f x) (p x i) B:=exp_pos _
    have step (raw:|X i x|≤1):=
      transverse (geom x o) (th x o) (by linarith only [big]:100≤B) b1 (by linarith only [b2,scale])
        (geometric_cold (geom x o) big (height' x o i) (raw.trans (by linarith only [big])) (by linarith only [b2,scale,po]))
    have eq:p x (i+1)=realStep B (f x) (p x i):=at_step B (f x) (w x) i
    constructor
    · intro hx;change 1≤u (f x) (p x (i+1)) B;rw [eq];exact (step (by rw [hx];norm_num)).2 hx
    · intro hx;change u (f x) (p x (i+1)) B≤ -1;rw [eq];exact (step (by rw [hx];norm_num)).1 hx
  have initial:span (fun x=>(X 0 x+1)/(2*1)) O:=by simpa [p,X,orbit] using init
  obtain ⟨a,b,ab,ed,all⟩:=finite_strip X ci (fun _=>1) (fun _=>by norm_num) initial flip
  refine ⟨a,b,ab,by simpa only [X,mul_one] using ed,?_⟩
  intro x hx;obtain ⟨⟨o,hist⟩,raw⟩:=all x hx
  have z:=details x o K le_rfl hist
  have hi:=(range x o K le_rfl hist).2
  have lower:8*β≤U (f x) (p x K) B:=by
    have exp:=add_one_le_exp (y (f x) (p x K) B)
    change _≤U (f x) (p x K) B at exp
    have v:=z.2.2.1
    have pos:0<U (f x) (w x) B:=exp_pos _
    nlinarith only [v,exp,lo,hot,(energy x o).1,pos,bd]
  refine ⟨⟨o,⟨lower,hi⟩,z.2.2.2,?_⟩,by simpa only [X,mul_one] using raw⟩
  intro i il
  have t:=(range x o i il.le (fun j ij=>hist j (by omega))).2
  have u0:0<U (f x) (p x i) B:=exp_pos _
  have val:=(ignition_step big (geom x o) (pitch x o) (height' x o i) (hist i il) (same x o ▸ bd) (by linarith only [t,scale])).2.2.2.2
  exact (one_div_le_one_div_of_le (by linarith only [u0]:0<1+4*U (f x) (p x i) B) (by linarith only [t])).trans val

end LogisticUniformCollision.Balanced
