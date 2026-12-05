import LongTails.Proofs.SeparableLogisticRelay.AdjustableCold
import LongTails.Proofs.SeparableLogisticRelay.RelayMovingChart

namespace LogisticUniformCollision.AdjustableWeak

open _root_.LogisticUniformCollision.Balanced Replay Param Set LogisticUniformRelay Real LongTails.Proofs.SeparableLogisticPlanarShooting

lemma hot_increment {U q r β:ℝ} (u:1≤U) (b:0≤β) (budget:8*β≤U) (qr:q∈Icc (1/(5*U)) (4/U))
    (rp:0≤r) (rc:r≤1/(100*U)) :
    U*Real.exp (β*(q-4*r))-U∈Icc (β/10) (8*β) :=by
  have up:0<U:=by linarith only [u]
  have low:1/5≤U*q:=by nlinarith only [(div_le_iff₀ (show 0<5*U by positivity)).mp qr.1]
  have high:U*q≤4:=by nlinarith only [(le_div_iff₀ up).mp qr.2]
  have tiny:U*r≤1/100:=by nlinarith only [(le_div_iff₀ (show 0<100*U by positivity)).mp rc]
  have gain:1/10≤U*(q-4*r):=by nlinarith only [low,tiny]
  have positive:0≤q-4*r:=by by_contra! bad;nlinarith only [gain,mul_neg_of_pos_of_neg up bad]
  have x:β*(q-4*r)≤1/2:=by
    apply (mul_le_mul_iff_left₀ up).mp
    have rr:=mul_nonneg (mul_nonneg b up.le) rp
    nlinarith only [mul_le_mul_of_nonneg_left high b,budget,rr]
  have step:=exp_upper (mul_nonneg b positive) x
  exact ⟨by nlinarith only [exp_lower (x:=β*(q-4*r)) up.le,mul_le_mul_of_nonneg_left gain b],
     by nlinarith only [mul_le_mul_of_nonneg_left step up.le,mul_le_mul_of_nonneg_left high b,
       mul_nonneg (mul_nonneg b up.le) rp]⟩

lemma hot_step {B:ℝ} {f:Frame} {w:State} (C:Coeff f) (b:10^50≤B) (height:1+10*log B≤B*w.h) (raw:|u f w B|≤1)
    (base:1≤U f w B) (cap:100*U f w B≤B) (bd:0≤B*f.δ) (size:8*(B*f.δ)≤U f w B) (pitch:f.k∈Icc (0:ℝ) 4):
    U f (realStep B f w) B-U f w B∈Icc (B*f.δ/10) (8*(B*f.δ)) ∧ B*weights B f w 2≤1:=by
  let A:=U f w B
  let q:=weights B f w 1;let r:=weights B f w 2
  have bp:0<B:=by linarith only [b]
  have Rp:=Reset.probabilities B f w 2
  have rc:=Adjustable.quiet C (by linarith only [b]) raw (by linarith only [cap,base]) height
  have rr:r≤1/(100*A):=by
    have hu:r≤1/B:=(le_div_iff₀ bp).mpr (by change r*B≤1;rwa [mul_comm])
    exact hu.trans (one_div_le_one_div_of_le (by dsimp only [A];positivity [show 0<U f w B from Real.exp_pos _]) cap)
  have am:|f.a|≤1:=abs_le.mpr ⟨by linarith only [C.aa.1],C.aa.2⟩
  have z:|-f.a*u f w B|≤1:=by rw [abs_mul,abs_neg];exact (mul_le_mul am raw (abs_nonneg _) zero_le_one).trans (by norm_num)
  have e:=odds A (-f.a*u f w B) (Real.exp_pos _).le (abs_le.mp z)
  have qr:q∈Icc (1/(5*A)) (4/A):=by simpa only [q,(pair f w B).2,R,A] using reciprocal base e
  have rp:0≤f.k*r/4:=by positivity [pitch.1,Rp.1]
  have down:f.k*r/4≤r:=by nlinarith only [mul_le_mul_of_nonneg_right pitch.2 Rp.1]
  obtain ⟨lo,hi⟩:=hot_increment base bd size qr rp (down.trans rr)
  rw [show 4*(f.k*r/4)=f.k*r by ring] at lo hi
  have eq:U f (realStep B f w) B=A*Real.exp ((B*f.δ)*(q-f.k*r)):=by
    dsimp only [A,U,y,realStep,State.add,q,r];rw [←Real.exp_add];congr 1;ring
  rw [eq];exact ⟨⟨lo,hi⟩,rc⟩

lemma hot_window {B:ℝ} {f:Frame} {w:State} (b:10^50≤B) (geom:Coeff f) (pitch:f.k∈Icc (0:ℝ) 4) (axial:0≤f.s)
    (base:1≤U f w B) (height:1+10*log B≤B*w.h) (β:0≤B*f.δ) (size:8*(B*f.δ)≤U f w B) (K:ℕ)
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
    have bu:1≤U f (p i) B:=by nlinarith only [base,old0,mul_nonneg β (Nat.cast_nonneg (α:=ℝ) i)]
    have top:100*U f (p i) B≤B:=by
      have ic:(i:ℝ)≤K:=by exact_mod_cast il.le
      nlinarith only [old1,limit,mul_le_mul_of_nonneg_left ic β]
    have H:=height.trans (mul_le_mul_of_nonneg_left (Replay.height f B w i axial).1 bp.le)
    have eq:p (i+1)=realStep B f (p i):=at_step B f w i
    obtain ⟨gain,cold⟩:=hot_step geom b H (hist i (by omega)) bu top β (by nlinarith only [size,old0,mul_nonneg β (Nat.cast_nonneg (α:=ℝ) i)]) pitch
    rw [←eq] at gain
    have heat:(p (i+1)).h=(p i).h+f.s*weights B f (p i) 2:=(Reset.raw_step B f w i).2.2
    have quiet:weights B f (p i) 2≤1/B:=(le_div_iff₀ bp).mpr (by rwa [mul_comm])
    have add:=mul_le_mul_of_nonneg_left quiet axial
    rw [Nat.cast_succ];refine ⟨by nlinarith only [gain.1,old0],by nlinarith only [gain.2,old1],?_⟩
    rw [heat];simp only [div_eq_mul_inv,one_mul] at hs add ⊢;nlinarith only [hs,add]

lemma hot_extend {B:ℝ} (large:10^50≤B) (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w)
    (O:ℝ→Prop) (init:span (fun x=>(u (f x) (w x) B+1)/2) O)
    (K:ℕ) (geom:∀x,O x→Coeff (f x)) (θ:∀x,O x→(f x).θ∈Icc (0:ℝ) 1)
    (pitch:∀x,O x→(f x).k∈Icc (0:ℝ) 4) (axial:∀x,O x→0≤(f x).s)
    (base:∀x,O x→1≤U (f x) (w x) B) (H:∀x,O x→1+10*log B≤B*(w x).h)
    (β:∀x,O x→0≤B*(f x).δ) (size:∀x,O x→8*(B*(f x).δ)≤U (f x) (w x) B)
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
    hot_window large (geom x o) (pitch x o) (axial x o) (base x o) (H x o) (β x o) (size x o) K (cap x o) i il hist
  have flip (i:ℕ) (il:i<K) (x:ℝ) (o:O x) (hist:∀ j < i,|X j x|≤1): (X i x= -1→1≤X (i+1) x) ∧ (X i x=1→X (i+1) x≤ -1):=by
    obtain ⟨lo,hi,_⟩:=details x o i il.le hist
    change U (f x) (w x) B+((B*(f x).δ)/10)*i≤U (f x) (p x i) B at lo
    change U (f x) (p x i) B≤U (f x) (w x) B+8*(B*(f x).δ)*i at hi
    have ic:(i:ℝ)≤K:=by exact_mod_cast il.le
    have b0:1≤U (f x) (p x i) B:=by nlinarith only [lo,base x o,mul_nonneg (β x o) (Nat.cast_nonneg (α:=ℝ) i)]
    have b1:100≤B*U (f x) (p x i) B:=by nlinarith only [large,mul_le_mul_of_nonneg_left b0 bp.le]
    have b2:100*U (f x) (p x i) B≤B:=by nlinarith only [hi,cap x o,mul_le_mul_of_nonneg_left ic (β x o)]
    have h:1+10*log B≤B*(p x i).h:=(H x o).trans (mul_le_mul_of_nonneg_left (Replay.height (f x) _ _ _ (axial x o)).1 bp.le)
    have step (raw:|X i x|≤1):=
      transverse (geom x o) (θ x o) (by linarith only [large]:100≤B) b1 b2
        (Adjustable.quiet (geom x o) (by linarith only [large]) raw (by linarith only [b0,b2]) h)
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

end LogisticUniformCollision.AdjustableWeak
