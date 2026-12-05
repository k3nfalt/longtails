import LongTails.Proofs.SeparableLogisticRelay.AdjustableEntranceRisk
import LongTails.Proofs.SeparableLogisticRelay.AdjustableRepeat
import LongTails.Proofs.SeparableLogisticRelay.AdjustableThermalScales
namespace LogisticUniformCollision.Adjustable
open Param Replay Real Set _root_.LogisticUniformCollision.Balanced LongTails.Proofs.SeparableLogisticPlanarShooting
structure Numerics (H c B A κ:ℝ) (j loops:ℕ):Prop where
  ambient:100≤H
  large:10^8≤A
  room:10^6*A≤c
  stiff:2≤total (periods c A)*κ
  phase:κ∈Ioc (0:ℝ) (1/100)
  budget: c≤H^2
  temp :10^50≤B
  tempbox:B≤H^3
  burn:2000*log H≤B*(A/c)
  e:residue (B*(A/c))≤1/10
  index:80≤j
  angle:2*(B*(A/c))*(j:ℝ)≤(2:ℝ)^j/10^10
  leads:10^6*(2*(B*(A/c)))*(2:ℝ)^j≤B
  odds:(B*(A/c))^9≤14*(2:ℝ)^j
  clear:(2:ℝ)^j+10*log B≤B*(1/(20*A))
  size:200000*A≤c
  height:(loops:ℝ)*(50/c)≤2/100
  warm:4≤(B*(A/c))*κ/4
  lower:2*log (200*(B*(A/c)))≤(B*(A/c))*κ/4
  upper:8*((B*(A/c))*κ)≤log (((2:ℝ)^j)/160)
  deviation:(2*A/c)*(1+(2:ℝ)^j)≤1
  tiny:exp (-B/1000)≤κ/128
  available:1≤(κ/128)*(((2:ℝ)^j)/300)
lemma from_zero {H c B A κ:ℝ} {j loops:ℕ} (S:Numerics H c B A κ j loops):
    let β:=B*(A/c);let M:=total (periods c A);let k:=pitch M κ β;let m:=offset M κ β
    let f:=fun x=>axes c k (width c A x);let N:=length c A m
    ∃x,∀z<N+loops*(2^j+j+4),∃i,1/(1+100*((2*β)*(2:ℝ)^j))≤weights B (f x) (orbit B (f x) Physical.zero z) i:=by
  intro β M k m f N
  let T:ℝ:=2^j;let D:=2*β;let ν:=κ/128
  let w:=fun x=>orbit B (f x) Physical.zero N
  have cp:0<c:=by linarith only [S.room,S.large]
  have ap:0<A:=by linarith only [S.large]
  have bp:0<B:=by linarith only [S.temp]
  have tp:0<T:=by dsimp only [T];positivity
  have ln:1≤log H:=(le_log_iff_exp_le (by linarith only [S.ambient])).mpr (by linarith only [exp_one_lt_three,S.ambient])
  have hp:1000≤β:=by dsimp only [β];linarith only [S.burn,ln]
  have dp:1≤D:=by change 1≤2*β;linarith only [hp]
  obtain ⟨ms,ml,mu,mc⟩:=phase_size S.large S.room
  obtain ⟨kr,offset',md,match'⟩:=size ms S.stiff S.phase (by linarith only [hp]:1≤β) S.e
  have hA:A≤B:=by
    have ax:A/c≤1:= (div_le_iff₀ cp).mpr (by linarith only [S.room,ap])
    have βbig:10^6≤B:=by linarith only [S.temp]
    have ab:=S.clear
    have lg:0≤log B:=log_nonneg (by linarith only [S.temp])
    have tone:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
    have divL:1≤B/(20*A):=by rw [div_eq_mul_one_div];linarith only [ab,tone,lg]
    linarith only [(le_div_iff₀ (show 0<20*A by positivity)).mp divL,ap]
  have geo (x:ℝ):=interval S.large S.room x
  have rel (x:ℝ):B*(f x).δ∈Icc (β/2) (2*β):=reltemp S.large S.room bp.le
  have model (x:ℝ):=body kr (geo x).1 (geo x).2.1 (geo x).2.2.1
  have du (x:ℝ):(f x).δ≤1/100000:=(geo x).2.2.2.2.trans ((div_le_iff₀ cp).mpr (by linarith only [S.size]))
  have sp (x:ℝ):0≤(f x).s:=(show 0≤1/c by positivity).trans (model x).2.1
  have last (x:ℝ):(f x).s≤50/c:=(model x).2.2.1
  have npos:0<ν:=div_pos S.phase.1 (by norm_num)
  have vt:ν≤Reset.ε₀:=by dsimp only [ν,Reset.ε₀];linarith only [S.phase.2]
  have G (x:ℝ):AdjustableCycle.Profile B D (f x):=
    ⟨(model x).1,by change (3/4:ℝ)∈Icc _ _;norm_num,kr,⟨(geo x).1.le,du x⟩,
      ⟨sp x,(model x).2.2.2.1⟩,⟨by linarith only [(rel x).1,hp],(rel x).2⟩,S.tiny.trans vt⟩
  have K (x:ℝ):AdjustableCycle.Temp B T ν (f x):=by
    have plus:0<k-5/4:=by linarith only [offset'.1,S.phase.1]
    have vd:0≤B*(f x).δ:=mul_nonneg bp.le (geo x).1.le
    have low:β*κ/4≤B*(f x).δ*(k-5/4):=by nlinarith only [mul_le_mul (rel x).1 offset'.1 (half_pos S.phase.1).le vd]
    have hi:B*(f x).δ*(k-5/4)≤4*(β*κ):=by nlinarith only [mul_le_mul (rel x).2 offset'.2 plus.le (by linarith only [hp]:0≤2*β)]
    have logs:log (100*(B*(f x).δ))≤log (200*β):=log_le_log (by positivity [(geo x).1]) (by linarith only [(rel x).2])
    exact ⟨rfl,plus,by change 64*(κ/128)≤k-5/4;linarith only [offset'.1],S.tiny,S.warm.trans low,
      (by change 2*log (100*(B*(f x).δ))≤B*(f x).δ*(k-5/4);have l:2*log (200*β)≤β*κ/4:=S.lower;linarith only [logs,l,low]),(by change 2*(B*(f x).δ*(k-5/4))≤log (T/160);have h:8*(β*κ)≤log (T/160):=S.upper;linarith only [hi,h]),
      (mul_le_mul_of_nonneg_right (geo x).2.2.2.2 (by linarith only [tp]:0≤1+T)).trans S.deviation⟩
  let O:=fun x=>input B c A k x∈Icc (0:ℝ) 1
  have choose (x:ℝ) (ox:O x):=selected S.large S.room S.ambient (by linarith only [S.temp]) S.tempbox S.budget kr S.e md match' S.burn ox
  have initial:=entrance_span (m:=m) S.large S.room (by linarith only [S.temp]) kr O (fun x ox=>⟨ox,(choose x ox).1⟩)
  have odds' (x:ℝ) (ox:O x):U (f x) (w x) B∈Icc (8*(B*(f x).δ)) (14*T):=by
    obtain ⟨l,r⟩:=odds (by linarith only [hp]) (rel x) (choose x ox).2.1
    exact ⟨l,r.trans S.odds⟩
  have h (x:ℝ) (ox:O x):T+10*log B≤B*(w x).h ∧ (w x).h≤22/100:=by
    have base:=chosen_height (by linarith only [S.large]) cp bp hA (by linarith only [S.size,S.large])
      ⟨ml,mu⟩ ⟨(model x).2.1,last x⟩ (read (by linarith only [S.temp]) ox).2 (choose x ox).2.2 S.large
    exact ⟨S.clear.trans (mul_le_mul_of_nonneg_left base.1 bp.le),base.2⟩
  have CF:=cf (k:=k) S.large S.room
  have CW:=iter f CF B (fun _=>Physical.zero) ⟨continuous_const,continuous_const,continuous_const⟩ N
  obtain ⟨x,good,tail⟩:=AdjustableCycle.thermal_repeat S.temp j loops S.index dp S.angle S.leads S.available vt f w CF CW O initial
    (fun x _=>G x) (fun x _=>K x) odds' h (fun x _=>(mul_le_mul_of_nonneg_left (last x) (Nat.cast_nonneg loops)).trans S.height)
  refine ⟨x,fun z bound=>?_⟩
  by_cases upfront:z<N
  · obtain ⟨i,bad⟩:=selected_history S.large S.room S.ambient (by linarith only [S.temp]) S.tempbox S.budget kr S.e md match' S.burn good z upfront
    have q:weights B (f x) (orbit B (f x) Physical.zero z) i=sigmoid (-(B*margin (orbit B (f x) Physical.zero z) (f x) i)):=by fin_cases i <;> rfl
    have half:1/2≤weights B (f x) (orbit B (f x) Physical.zero z) i:=by
      rw [q];have s:=sigmoid_strictMono.monotone (show 0≤ -(B*margin (orbit B (f x) Physical.zero z) (f x) i) by nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp.le bad])
      simpa only [sigmoid_zero,one_div] using s
    refine ⟨i,le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) ?_) half⟩
    have p:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num);have d:1≤2*β:=dp;nlinarith only [mul_le_mul d p zero_le_one (zero_le_one.trans d)]
  · have less:z-N<loops*(2^j+j+4):=by omega
    rw [show z=N+(z-N) by omega,orbit_add];exact tail _ less
end LogisticUniformCollision.Adjustable
