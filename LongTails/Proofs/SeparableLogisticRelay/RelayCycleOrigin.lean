import LongTails.Proofs.SeparableLogisticRelay.RelayIgnitionChart
import LongTails.Proofs.SeparableLogisticRelay.RelayCyclePrepare
namespace LogisticUniformCollision.Param.Route
open Replay _root_.LogisticUniformCollision.Balanced Warm Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma core {B c:ℝ} (b:10^50≤B) (cp:10^25*B≤c) (e:ℝ):Balanced.Core B (F B c e):=by
  let f:=F B c e
  have C:Control B η f:=(setup b cp (clamp e)).1
  have β:=(ignition_pitch b cp e e (by rw [sub_self,abs_zero];exact one_div_nonneg.mpr (by linarith only [b]))).1
  have no:=C.reserve
  have smoke:Real.exp (-B/1000)≤Reset.ε₀:=by dsimp only [η,μ,Reset.ε₀] at no ⊢;linarith only [no]
  exact ⟨C.coef,C.phase,C.order,⟨C.delta.1,by linarith only [C.delta.2]⟩,C.scale,β,smoke⟩
lemma thin_axis {B c:ℝ} (b:10^50≤B) (cp:10^25*B≤c) (e:ℝ):(F B c e).s≤200/c:=by
  let f:=F B c e
  have C:Control B η f:=(setup b cp (clamp e)).1
  have β:=(core b cp e).β.1
  have pos:0<c:=by linarith only [b,cp]
  have unit:0<f.δ:=by by_contra! negative;nlinarith only [β,mul_nonpos_of_nonneg_of_nonpos (by linarith only [b]:0≤B) negative]
  have strong:4≤c*f.δ:=by nlinarith only [β,mul_le_mul_of_nonneg_right cp unit.le]
  have cut:2/f.δ≤c/2:=by rw [div_le_iff₀ unit];linarith only [strong]
  have den:0<c-2/f.δ:=by linarith only [pos,cut]
  have t0:0≤1+f.θ+8:=by linarith only [C.phase.1]
  have top:1+f.θ+8≤10:=by linarith only [C.phase.2]
  change (1+f.θ+8)^2/(c-2/f.δ)≤200/c
  rw [div_le_div_iff₀ den pos]
  nlinarith only [mul_le_mul_of_nonneg_right (sq_le_sq₀ t0 (by norm_num) |>.mpr top) pos.le,cut]
lemma exp_cap:Real.exp 41≤(10^22:ℝ):=by
  have eq:Real.exp (41:ℝ)=(Real.exp 1)^41:=by simp
  rw [eq];exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 41).trans (by norm_num)
lemma warm_floor {B c:ℝ} (b:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (j:ℕ) (jp:80≤j)
    (scale:10^6*(2:ℝ)^j≤B):
    ∃(s:ℕ) (O:ℝ→Prop),
      let f:=F B c;let w:=fun e=>orbit B (f e) Physical.zero s;let T:ℝ:=2^j
      LongTails.Proofs.SeparableLogisticPlanarShooting.span (fun e=>(u (f e) (w e) B+1)/2) O ∧
      ∀e,O e→Balanced.Floor B T (f e) (w e) ∧ (w e).h≤22/100 ∧
        ∀ i < s,∃a,1/(1+100*T)≤weights B (f e) (orbit B (f e) Physical.zero i) a:=by
  obtain ⟨i,k,adr,S⟩:=lit b lg cp
  let f:=F B c
  let t:=1+time (rounds B+1)+3*i
  let w0:=fun e=>P B c e i
  let p:=fun e n=>orbit B (f e) (w0 e) n
  let w:=fun e=>p e k
  let J:ℕ:=2^j;let T:ℝ:=2^j;let N:=200*J
  let O:=fun e=>past B c i adr e ∧ (∀ z < k,|B*(p e z).lam|≤1 ∧ B*(p e z).E≤41) ∧
    B*(w e).E∈Icc (0:ℝ) 41 ∧ (w e).h∈Icc (15/100:ℝ) (21/100)
  have n: (N:ℝ)=200*T:=by dsimp only [N,J,T];push_cast;rfl
  have Tp:10^22≤T:=(powers j jp).1
  have nB:(N:ℝ)/B≤1/100:=(by simpa only [n] using (resources j jp scale).2.2.2.2.2.1)
  have bp:0<B:=by linarith only [b]
  have G (e:ℝ):Core B (f e):=core b cp e
  have phase (x:ℝ): (f x).θ∈Icc (0:ℝ) 1:=⟨by linarith only [(G x).phase.1],by linarith only [(G x).phase.2]⟩
  have all (x:ℝ) (o:O x):U (f x) (w x) B∈Icc (1:ℝ) T:=by
    refine ⟨Real.one_le_exp_iff.mpr o.2.2.1.1,(Real.exp_le_exp.mpr o.2.2.1.2).trans (exp_cap.trans Tp)⟩
  have β (x:ℝ):B*(f x).δ∈Icc (0:ℝ) (1/100):=⟨by linarith only [(G x).β.1],by linarith only [(G x).β.2]⟩
  have limit (x:ℝ) (o:O x):100*(U (f x) (w x) B+8*(B*(f x).δ)*N)≤B:=by
    rw [n];nlinarith only [(all x o).2,mul_le_mul_of_nonneg_right (G x).β.2 (show 0≤T by linarith only [Tp]),scale,Tp]
  obtain ⟨CF,cw⟩:=functions b cp
  have CW:ContinuousState w:=iter f CF B w0 (cw i) k
  obtain ⟨a,q,aq,ed,he⟩:=extend b f w CF CW O S N (fun x _=>(G x).c) (fun x _=>phase x)
    (fun x _=>(G x).k) (fun x _=>(G x).s.1) (fun x o=>(all x o).1)
    (fun x o=>by linarith only [o.2.2.2.1]) (fun x _=>β x) limit
  let Z:=fun x=>O x ∧ (∀ z < N,|u (f x) (orbit B (f x) (w x) z) B|≤1 ∧ U (f x) (orbit B (f x) (w x) z) B≤U (f x) (w x) B+8*(B*(f x).δ)*z) ∧
    U (f x) (w x) B+(B*(f x).δ/10)*N≤U (f x) (orbit B (f x) (w x) N) B ∧
    U (f x) (orbit B (f x) (w x) N) B≤U (f x) (w x) B+8*(B*(f x).δ)*N ∧
    (orbit B (f x) (w x) N).h≤(w x).h+((N:ℝ)/B)*(f x).s
  have start (x:ℝ):orbit B (f x) Physical.zero t=w0 x:=state_at i
  have mid (x:ℝ):orbit B (f x) Physical.zero (t+k)=w x:=by rw [orbit_add,start]
  have finish (x:ℝ):orbit B (f x) Physical.zero (t+k+N)=orbit B (f x) (w x) N:=by rw [orbit_add,mid]
  refine ⟨t+k+N,Z,?_,?_⟩
  · change LongTails.Proofs.SeparableLogisticPlanarShooting.span (fun e=>(u (f e) (orbit B (f e) Physical.zero (t+k+N)) B+1)/2) Z
    simp only [finish]
    exact ⟨a,q,aq,ed,he⟩
  intro x hx;obtain ⟨o,path,lo,hi,ht⟩:=hx
  change Floor B T (f x) (orbit B (f x) Physical.zero (t+k+N)) ∧ (orbit B (f x) Physical.zero (t+k+N)).h≤22/100 ∧ ∀ z < t+k+N,∃a,1/(1+100*T)≤weights B (f x) (orbit B (f x) Physical.zero z) a
  rw [finish]
  rw [n] at lo hi
  have h0:(orbit B (f x) (w x) N).h≤22/100:=by
    nlinarith only [ht,mul_le_mul_of_nonneg_right nB (G x).s.1,(G x).s.2,(G x).δ.2,o.2.2.2.2]
  have tp:0≤T:=by linarith only [Tp]
  refine ⟨⟨⟨by nlinarith only [lo,(all x o).1,mul_le_mul_of_nonneg_right (G x).β.1 tp],
      by nlinarith only [hi,(all x o).2,mul_le_mul_of_nonneg_right (G x).β.2 tp,Tp]⟩,
      ⟨by exact (show 1/8≤(w x).h by linarith only [o.2.2.2.1]).trans (Replay.height _ _ _ _ (G x).s.1).1,by linarith only [h0]⟩⟩,h0,?_⟩
  intro z zl
  by_cases early:z<t
  · obtain ⟨a,obs⟩:=past_live b cp o.1 z early
    have seq:weights B (f x) (orbit B (f x) Physical.zero z) a=Real.sigmoid (-(B*Replay.margin (orbit B (f x) Physical.zero z) (f x) a)):=by fin_cases a <;> rfl
    have sc:=mul_nonpos_of_nonneg_of_nonpos bp.le obs
    have sig:=Real.sigmoid_monotone (neg_nonneg.mpr sc)
    rw [Real.sigmoid_zero,←seq] at sig
    refine ⟨a,le_trans ?_ sig⟩;rw [div_le_iff₀ (by linarith only [Tp]:0<1+100*T)];nlinarith only [Tp]
  by_cases middle:z<t+k
  · rw [show z=t+(z-t) by omega,orbit_add,start]
    have y:=o.2.1 (z-t) (by omega)
    exact active_pair (by linarith only [(G x).c.aa.1]) _ ((Real.exp_le_exp.mpr y.2).trans (exp_cap.trans (by linarith only [Tp])))
  rw [show z=(t+k)+(z-(t+k)) by omega,orbit_add,mid]
  have bound:=(path (z-(t+k)) (by omega)).2
  have zN:((z-(t+k):ℕ):ℝ)≤N:=by exact_mod_cast (show z-(t+k)≤N by omega)
  apply active_pair (by linarith only [(G x).c.aa.1]) _
  have a:=(mul_le_mul_of_nonneg_left zN (β x).1)
  rw [n] at a
  nlinarith only [bound,a,(all x o).2,mul_le_mul_of_nonneg_right (G x).β.2 tp,Tp]
end LogisticUniformCollision.Param.Route
