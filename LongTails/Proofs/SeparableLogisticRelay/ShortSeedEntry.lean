import LongTails.Proofs.SeparableLogisticRelay.ShortSeedGeometry
import LongTails.Proofs.SeparableLogisticRelay.ShortSeedBurn
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmPrepare

namespace LogisticUniformCollision.ShortSeed

open Param Replay Warm Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

lemma continuous (N c δ B:ℝ):ContinuousFrame (frame N c δ B):=by
  constructor <;> dsimp [frame,angle] <;> fun_prop

lemma entry {B c δ:ℝ} (J:ℕ) (n:10^8≤V J) (dp:0<δ) (thin:V J*δ≤1/10^8)
    (b:2048*V J≤B) (margin:10^8≤c*δ) (en:100≤B*(V J*δ))
    (cap:11*(3*(time J:ℝ)*exp (-(B*(1/(100*V J)))))≤1/(100*V J))
    (err:B*(3*(time J:ℝ)*exp (-(B*(1/(100*V J)))))≤1/8) :
    let f:=frame (V J) c δ B
    let w:=fun x=>run B (f x) J
    let O:=fun x=>|x|≤16
    (∀x,O x → LowReady B (f x) (w x) ∧ -(1/1000000:ℝ)≤(w x).E ∧ W (w x) (f x)∈Icc (0:ℝ) (1/100000)) ∧
    span (fun x=>((w x).X (f x) B+8)/16) O :=by
  intro f w O
  let N:=V J
  let e:=3*(time J:ℝ)*exp (-(B*(1/(100*V J))))
  have np:0<N:=by change 0<V J;linarith only [n]
  have bp:0<B:=by linarith only [n,b]
  have minimal:1000*V J*δ≤1:=by linarith only [thin]
  have dmax:δ≤1/1000000:=by nlinarith only [mul_le_mul_of_nonneg_right n dp.le,thin]
  have small:e≤1/10^8:=by
    by_contra! no
    change B*e≤1/8 at err
    nlinarith only [mul_lt_mul_of_pos_left no bp,b,n,err]
  have data (x:ℝ) (o:O x) : LowReady B (f x) (w x) ∧ -(1/1000000:ℝ)≤(w x).E ∧
      W (w x) (f x)∈Icc (0:ℝ) (1/100000) ∧ |(w x).X (f x) B-x|≤1 :=by
    obtain ⟨G,C,th,sp,_⟩:=geometry n dp minimal b o margin
    change LowGeometry (f x) at G
    change Coeff (f x) at C
    have s:(f x).s∈Icc 0 (f x).δ:=⟨sp.le,by linarith only [G.scale.2,dp.le,show (f x).δ=δ from rfl]⟩
    obtain ⟨xr,heat,ht,_⟩:=burn C J (by linarith only [n]) dp.le minimal b o rfl rfl s cap
    change |(w x).X (f x) B-x|≤2*B*e at xr
    change |(w x).E+3*δ*N|≤e at heat
    change |(w x).h-N*(f x).s|≤e at ht
    have enlo:-(1/1000000:ℝ)≤(w x).E:=by change N*δ≤1/10^8 at thin;nlinarith only [(abs_le.mp heat).1,small,thin]
    have deep:B*(w x).E≤ -100:=by
      have h:=mul_le_mul_of_nonneg_left (abs_le.mp heat).2 bp.le
      change 100≤B*(N*δ) at en;change B*e≤1/8 at err
      nlinarith only [err,en,h]
    have eneg:(w x).E≤0:=nonpos_of_mul_nonpos_right (by linarith only [deep]) bp
    have posh:=height (f x) B (State.start (f x)) (time J) sp.le
    have hh:0≤(w x).h:=(show 0≤(State.start (f x)).h by dsimp only [State.start];positivity).trans posh.1
    have ns:=mul_le_mul_of_nonneg_left G.scale.2 np.le
    change N*(f x).s≤N*(δ/10000) at ns
    have top:(w x).h≤1/10^7:=by change N*δ≤1/10^8 at thin;nlinarith only [ns,thin,(abs_le.mp ht).2,small]
    let K:=(f x).K+(f x).b/(f x).a
    have kp:0≤K:=by change 0≤(f x).K+(f x).b/(f x).a;linarith only [G.tilt.1]
    have ku:K≤10:=by change (f x).K+(f x).b/(f x).a≤10;linarith only [G.tilt.2]
    have stronger:-(5/10^8:ℝ)≤(w x).E:=by change N*δ≤1/10^8 at thin;nlinarith only [(abs_le.mp heat).1,small,thin]
    have ww:W (w x) (f x)∈Icc (0:ℝ) (1/100000):=by
      change (w x).h-K*(w x).E∈_
      constructor <;> nlinarith only [hh,top,mul_nonpos_of_nonneg_of_nonpos kp eneg,
        mul_le_mul_of_nonneg_left stronger kp,mul_le_mul_of_nonpos_right ku (by norm_num : -(5/10^8:ℝ)≤0)]
    refine ⟨⟨G,C,th,⟨dp.le,dmax⟩,hh,by linarith only [enlo],deep,by linarith only [ww.2]⟩,enlo,ww,?_⟩
    change B*e≤1/8 at err
    linarith only [xr,err]
  refine ⟨fun x o=>⟨(data x o).1,(data x o).2.1,(data x o).2.2.1⟩,?_⟩
  have F:ContinuousFrame f:=continuous N c δ B
  have origin:ContinuousState (fun x=>State.start (f x)):=by
    rcases F with ⟨d,t,k,s⟩;constructor <;> dsimp only [State.start] <;> fun_prop
  have cont:ContinuousState w:=iter f F B _ origin _
  have cx:Continuous (fun x=>((w x).X (f x) B+8)/16):=by
    rcases F with ⟨d,t,k,s⟩;rcases cont with ⟨l,E,h⟩;dsimp only [State.X,State.second,Frame.a];fun_prop
  apply make_span _ cx O (a:=-16) (b:=16) (by norm_num)
  · left
    have left:=(data (-16) (by change |(-16:ℝ)|≤16;norm_num)).2.2.2
    have right:=(data 16 (by change |(16:ℝ)|≤16;norm_num)).2.2.2
    constructor <;> linarith only [(abs_le.mp left).2,(abs_le.mp right).1]
  · intro x hx;exact abs_le.mpr hx

end LogisticUniformCollision.ShortSeed
