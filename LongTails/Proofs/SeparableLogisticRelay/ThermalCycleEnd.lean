import LongTails.Proofs.SeparableLogisticRelay.ThermalOdds
import LongTails.Proofs.SeparableLogisticRelay.ThermalCycleStart
namespace LogisticUniformCollision.Balanced
open Param Replay Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
open LongTails.Proofs.SeparableLogisticRelayThermostat

structure ThermalEpoch (B D T:ℝ) (N:ℕ) (f:Frame) (w:State):Prop where
  live:∀ i < N, ∃a,1/(1+100*(D*T))≤weights B f (orbit B f w i) a
  range:U f (orbit B f w N) B∈Icc (8*(B*f.δ)) (14*T)
  lower:w.h≤(orbit B f w N).h
  height:(orbit B f w N).h≤w.h+2*f.s
lemma thermal_finish {B D:ℝ} (b:10^50≤B) (j:ℕ) (big:80≤j) (d1:1≤D) (band:8*D≤Real.log ((2:ℝ)^j)) (scaled:10^6*D*(2:ℝ)^j≤B)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (input:span (fun x=>(u (f x) (w x) B+1)/2) O) (g:∀x,O x→ThermalCore B D (f x))
    (fresh:∀x,O x→ThermalFloor B ((2:ℝ)^j) (f x) (w x)):
    let N:ℕ:=2^j+j+4;let T:ℝ:=2^j
    span (fun x=>(u (f x) (orbit B (f x) (w x) N) B+1)/2) (fun x=>O x ∧ ThermalEpoch B D T N (f x) (w x)):=by
  intro N T
  let J:ℕ:=2^j
  let m:=fun x=>orbit B (f x) (w x) J;let v:=fun x=>orbit B (f x) (m x) j
  let t:=fun x=>orbit B (f x) (v x) 4
  let Q:=fun x=>O x ∧ ThermalWeak B D T J (f x) (w x) ∧ ThermalRamp B D T j (f x) (m x)
  have pre:span (fun x=>(u (f x) (v x) B+T)/(2*T)) Q:=thermal_prep b j big d1 band scaled f w CF CW O input g fresh
  have cv:ContinuousState v:=iter f CF B m (iter f CF B w CW J) j
  obtain ⟨scale,_,_,lg,top,_,rt⟩:=thermal_resources j big d1 band scaled
  obtain ⟨Tp,_,_⟩:=powers j big
  change 10^22≤T at Tp
  obtain ⟨bp,A,ts,_,_,_,_⟩:=resources j big scale
  have rr (x:ℝ) (q:Q x) (raw:|u (f x) (v x) B|≤T) (site:weights B (f x) (v x) 1∈Icc (18/100:ℝ) (32/100)):Reset.Returning B (f x) (v x):=by
    have F:=g x q.1
    have hh:(v x).h≤3/10:=by
      have a:(v x).h≤(m x).h+(f x).s/100:=q.2.2.height.2
      have m':(m x).h≤(w x).h+(f x).s/100:=q.2.1.height.2
      linarith only [a,m',(fresh x q.1).h.2,F.s.2,F.δ.2]
    exact perform_reset b F.c F.k F.phase F.δ F.s F.noise ⟨q.2.2.height.1,hh⟩ raw ts
      (A.trans q.2.2.range.1) q.2.2.range.2 top lg site
  obtain ⟨a,d,ad,ends,z⟩:=select_reset f v CF cv Q pre b (by linarith only [Tp]) ts lg (fun x q=>A.trans q.2.2.range.1)
    (fun x q=>q.2.2.range.2) (fun x q=>(g x q.1).c) (fun x q=>(g x q.1).phase) rr
  have concat (x:ℝ):orbit B (f x) (w x) N=t x:=by
    dsimp only [N,t,v,m,J];rw [orbit_add,orbit_add]
  refine ⟨a,d,ad,by simpa only [concat] using ends,?_⟩
  intro x hx
  obtain ⟨⟨⟨q,raw⟩,pivot,ret⟩,endraw⟩:=z x hx
  have F:=g x q.1
  have energy:y (f x) (t x) B-y (f x) (v x) B∈Icc (-(29/10)*(B*(f x).δ)) (-(26/10)*(B*(f x).δ)):=by
    have e: (t x).E-(v x).E∈Icc (-(29/10)*(f x).δ) (-(26/10)*(f x).δ):=ret.energy
    dsimp only [y];exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left e.1 bp.le],by nlinarith only [mul_le_mul_of_nonneg_left e.2 bp.le]⟩
  have l:Real.log (U (f x) (m x) B)=y (f x) (m x) B:=Real.log_exp _
  have launch:y (f x) (v x) B-Real.log (U (f x) (m x) B)∈Icc (-(B*(f x).δ)) (2*(B*(f x).δ)):=l ▸ q.2.2.energy
  have final:=odds_invariant (by linarith only [F.heat.1]:0<B*(f x).δ) (Real.exp_pos _) (by linarith only [Tp]:0<T) rt
    (by linarith only [band,F.heat.2]) (fresh x q.1).odds q.2.1.gain
    (show Real.log (U (f x) (m x) B)-y (f x) (t x) B∈Icc (3*(B*(f x).δ)/5) (4*(B*(f x).δ))
      from ⟨by linarith only [launch.2,energy.2],by linarith only [launch.1,energy.1,F.heat.1]⟩)
  have h:(t x).h≤(w x).h+2*(f x).s:=by
    have a:(v x).h≤(m x).h+(f x).s/100:=q.2.2.height.2
    have m':(m x).h≤(w x).h+(f x).s/100:=q.2.1.height.2
    have t':(t x).h-(v x).h≤(101/100)*(f x).s:=ret.height.2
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
    exact reset_live (by nlinarith only [Tp,mul_le_mul_of_nonneg_right d1 (by linarith only [Tp]:0≤T)] : 100≤D*T) ret pivot.1 _ r
end LogisticUniformCollision.Balanced
