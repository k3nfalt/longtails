import LongTails.Proofs.SeparableLogisticRelay.AdjustableFromZero

namespace LogisticUniformCollision.Adjustable
open Param Replay Real Set _root_.LogisticUniformCollision.Balanced LongTails.Proofs.SeparableLogisticPlanarShooting

structure Entered (B c A κ T:ℝ) (N:ℕ) (f:Frame):Prop where
  core : AdjustableCycle.Profile B (2*(B*(A/c))) f
  angle : f.θ=3/4
  low : A/(2*c)≤f.δ
  high : f.δ≤2*A/c
  interval : B*f.δ∈Icc ((B*(A/c))/2) (2*(B*(A/c)))
  cost : f.s≤50/c
  pitch : B*f.δ*(f.k-5/4)∈Icc ((B*(A/c))*κ/4) (4*((B*(A/c))*κ))
  tune : 64*(κ/128)≤f.k-5/4
  odds : U f (orbit B f Physical.zero N) B∈Icc (8*(B*f.δ)) (14*T)
  height : T+10*log B≤B*(orbit B f Physical.zero N).h ∧ (orbit B f Physical.zero N).h≤22/100
  live : ∀i<N,∃a,1/2≤weights B f (orbit B f Physical.zero i) a

lemma entered {H c B A κ:ℝ} {j loops:ℕ} (S:Numerics H c B A κ j loops):
    let β:=B*(A/c);let M:=total (periods c A);let k:=pitch M κ β;let m:=offset M κ β
    let f:=fun x=>axes c k (width c A x);let N:=length c A m
    span (fun x=>(u (f x) (orbit B (f x) Physical.zero N) B+1)/2) (fun x=>Entered B c A κ ((2:ℝ)^j) N (f x)):=by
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
  have pt (x:ℝ):B*(f x).δ*(k-5/4)∈Icc (β*κ/4) (4*(β*κ)):=by
    have plus:0≤k-5/4:=by linarith only [offset'.1,S.phase.1]
    have vd:0≤B*(f x).δ:=mul_nonneg bp.le (geo x).1.le
    exact ⟨by nlinarith only [mul_le_mul (rel x).1 offset'.1 (half_pos S.phase.1).le vd],
      by nlinarith only [mul_le_mul (rel x).2 offset'.2 plus (by linarith only [hp]:0≤2*β)]⟩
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
  obtain ⟨a,b,ab,ends,all⟩:=initial
  refine ⟨a,b,ab,ends,?_⟩
  intro x sx;obtain ⟨o,raw⟩:=all x sx
  change O x at o
  refine ⟨⟨G x,rfl,?_,(geo x).2.2.2.2,rel x,last x,pt x,?_,odds' x o,h x o,?_⟩,raw⟩
  · have lo:β/2≤B*(f x).δ:=(rel x).1
    apply (mul_le_mul_iff_right₀ bp).mp
    have eq:B*(A/(2*c))=β/2:=by dsimp only [β];ring
    rwa [eq]
  · change 64*(κ/128)≤k-5/4;have l:κ/2≤k-5/4:=offset'.1;linarith only [l]
  · intro z upfront
    obtain ⟨i,bad⟩:=selected_history S.large S.room S.ambient (by linarith only [S.temp]) S.tempbox S.budget kr S.e md match' S.burn o z upfront
    have q:weights B (f x) (orbit B (f x) Physical.zero z) i=sigmoid (-(B*margin (orbit B (f x) Physical.zero z) (f x) i)):=by fin_cases i <;> rfl
    refine ⟨i,?_⟩;rw [q];have t:=sigmoid_strictMono.monotone (show 0≤ -(B*margin (orbit B (f x) Physical.zero z) (f x) i) by nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp.le bad])
    simpa only [sigmoid_zero,one_div] using t

end LogisticUniformCollision.Adjustable
