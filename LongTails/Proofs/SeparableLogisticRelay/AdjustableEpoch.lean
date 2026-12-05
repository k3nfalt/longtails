import LongTails.Proofs.SeparableLogisticRelay.AdjustableBand
import LongTails.Proofs.SeparableLogisticRelay.AdjustablePerform
namespace LogisticUniformCollision.AdjustableCycle
open LogisticUniformCollision.Balanced
open Param Replay Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting


structure ThermalEpoch (B D T:ℝ) (N:ℕ) (f:Frame) (w:State):Prop where
  live:∀ i < N, ∃a,1/(1+100*(D*T))≤weights B f (orbit B f w i) a
  range:U f (orbit B f w N) B∈Icc (8*(B*f.δ)) (14*T)
  lower:w.h≤(orbit B f w N).h
  height:(orbit B f w N).h≤w.h+3*f.s
structure Temp (B T ν:ℝ) (f:Frame):Prop where
  ax:f.θ=3/4
  pos:0<f.k-5/4
  tune:64*ν≤f.k-5/4
  noise:exp (-B/1000)≤ν
  floor:4≤(B*f.δ)*(f.k-5/4)
  low:2*log (100*(B*f.δ))≤(B*f.δ)*(f.k-5/4)
  high:2*((B*f.δ)*(f.k-5/4))≤log (T/160)
  dev:f.δ*(1+T)≤1
lemma thermal_finish {B D ν:ℝ} (b:10^50≤B) (j:ℕ) (big:80≤j) (d1:1≤D) (band:D*(j:ℝ)≤(2:ℝ)^j/10^10) (scaled:10^6*D*(2:ℝ)^j≤B)
    (gap:1≤ν*((2:ℝ)^j/300)) (vt:ν≤Reset.ε₀)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (input:span (fun x=>(u (f x) (w x) B+1)/2) O) (g:∀x,O x→Profile B D (f x))
    (temp:∀x,O x→Temp B ((2:ℝ)^j) ν (f x))
    (fresh:∀x,O x→Floor B ((2:ℝ)^j) (f x) (w x)):
    let N:ℕ:=2^j+j+4;let T:ℝ:=2^j
    span (fun x=>(u (f x) (orbit B (f x) (w x) N) B+1)/2) (fun x=>O x ∧ ThermalEpoch B D T N (f x) (w x)):=by
  intro N T
  let J:ℕ:=2^j
  let m:=fun x=>orbit B (f x) (w x) J;let v:=fun x=>orbit B (f x) (m x) j
  let t:=fun x=>orbit B (f x) (v x) 4
  let Q:=fun x=>O x ∧ WeakPart B D T J (f x) (w x) ∧ RampPart B D T j (f x) (m x)
  have pre:span (fun x=>(u (f x) (v x) B+T)/(2*T)) Q:=thermal_prep b j big d1 band scaled f w CF CW O input g fresh
  have cv:ContinuousState v:=iter f CF B m (iter f CF B w CW J) j
  obtain ⟨scale,_,_,lg,top,_,_⟩:=adjustable_resources j big d1 band scaled
  obtain ⟨Tp,_,_⟩:=powers j big
  change 10^22≤T at Tp
  obtain ⟨bp,A,ts,_,_,_,_⟩:=resources j big scale
  have rr (x:ℝ) (q:Q x) (raw:|u (f x) (v x) B|≤T) (site:weights B (f x) (v x) 1∈Icc (18/100:ℝ) (32/100)):AdjustableReset.Return B (f x) (v x) ν:=by
    have F:=g x q.1
    have hh:(v x).h≤3/10:=by
      have a:(v x).h≤(m x).h+(f x).s/100:=q.2.2.height.2
      have m':(m x).h≤(w x).h+(f x).s/100:=q.2.1.height.2
      linarith only [a,m',(fresh x q.1).h.2,F.s.2,F.δ.2]
    have preh:(w x).h≤(v x).h:=q.2.1.height.1.trans q.2.2.height.1
    have avail:T+10*log B≤B*(v x).h:=(fresh x q.1).h.1.trans (mul_le_mul_of_nonneg_left preh bp.le)
    have nonneg:0≤(v x).h:=nonneg_of_mul_nonneg_right (le_trans (by positivity [log_nonneg (show 1≤B by linarith only [b]),show 0≤T by linarith only [Tp]]) avail) bp
    have np:0≤ν:=(exp_pos _).le.trans (temp x q.1).noise
    exact perform_reset b F.c F.k (temp x q.1).ax F.δ F.s (temp x q.1).noise vt avail
      (gap.trans (mul_le_mul_of_nonneg_left q.2.2.range.1 np)) ⟨nonneg,hh⟩ raw ts (A.trans q.2.2.range.1) q.2.2.range.2 top lg site
  obtain ⟨a,d,ad,ends,z⟩:=select_adjustable_reset f v CF cv Q pre b (by linarith only [Tp]) ts lg (fun x q=>A.trans q.2.2.range.1)
    (fun x q=>q.2.2.range.2) (fun x q=>(g x q.1).c) (fun x q=>(g x q.1).phase) rr
  have concat (x:ℝ):orbit B (f x) (w x) N=t x:=by
    dsimp only [N,t,v,m,J];rw [orbit_add,orbit_add]
  refine ⟨a,d,ad,by simpa only [concat] using ends,?_⟩
  intro x hx
  obtain ⟨⟨⟨q,raw⟩,pivot,ret⟩,endraw⟩:=z x hx
  have F:=g x q.1
  let β:=B*(f x).δ;let k:=(f x).k-5/4
  have dp:0<(f x).δ:=pos_of_mul_pos_right (zero_lt_one.trans_le F.heat.1) bp.le
  have last:|u (f x) (t x) B|≤1:=by
    change 0≤(u (f x) (t x) B+1)/2 ∧ (u (f x) (t x) B+1)/2≤1 at endraw
    exact abs_le.mpr ⟨by linarith only [endraw.1],by linarith only [endraw.2]⟩
  have drop:=Adjustable.kick bp dp rfl (temp x q.1).pos (temp x q.1).tune (temp x q.1).floor (temp x q.1).dev raw last ret
  have Tpos:0<T:=by linarith only [Tp]
  have band':β*T/20≤U (f x) (v x) B ∧ U (f x) (v x) B≤32*β*T:=
    combine ⟨(exp_pos _).le,(fresh x q.1).odds.2⟩ F.heat.1 Tpos q.2.1.gain rfl rfl q.2.2.energy
  have check:=Adjustable.stable (zero_lt_one.trans_le F.heat.1) Tpos (temp x q.1).low (temp x q.1).high band' drop
  have eq:U (f x) (v x) B*exp (y (f x) (t x) B-y (f x) (v x) B)=U (f x) (t x) B:=by rw [U,←exp_add];congr 1;ring
  rw [eq] at check
  have final:U (f x) (t x) B∈Icc (8*β) (14*T):=check
  have h:(t x).h≤(w x).h+3*(f x).s:=by
    have a:(v x).h≤(m x).h+(f x).s/100:=q.2.2.height.2
    have m':(m x).h≤(w x).h+(f x).s/100:=q.2.1.height.2
    have t':(t x).h-(v x).h≤2*(f x).s:=ret.height.2
    linarith only [F.s.1,a,m',t']
  refine ⟨⟨q.1,⟨?_,concat x ▸ final,(Replay.height _ _ _ _ F.s.1).1,by rwa [concat]⟩⟩,by simpa only [concat] using endraw⟩
  intro i il
  by_cases weak:i<J
  · exact q.2.1.live i weak
  by_cases ramp:i<J+j
  · rw [show i=J+(i-J) by omega,orbit_add];exact q.2.2.live _ (by omega)
  · have r:i-(J+j)<4:=by change i<J+j+4 at il;omega
    have e:i=J+j+(i-(J+j)):=by omega
    rw [e,orbit_add,orbit_add]
    exact reset_live vt (by nlinarith only [Tp,mul_le_mul_of_nonneg_right d1 (by linarith only [Tp]:0≤T)] : 100≤D*T) ret pivot.1 _ r
end LogisticUniformCollision.AdjustableCycle
