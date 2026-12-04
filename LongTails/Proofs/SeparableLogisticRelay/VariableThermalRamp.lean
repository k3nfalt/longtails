import LongTails.Proofs.SeparableLogisticRelay.VariableThermalTime
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalRampPath
import LongTails.Proofs.SeparableLogisticRelay.WideThermalRamp
namespace LogisticUniformCollision.Balanced.Wide.Variable
open Replay Param Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma ramp {B D δ:ℝ} (big:10^50≤B) (dp:0<δ) (du:δ≤1/100)
    (heat:1000≤D) (band:1000*D≤log B) (size:exp 100≤log B) (pay:600*δ*(log B)^2≤1)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (core:∀x,O x→Profile B δ (f x))
    (start:∀x,O x→y (f x) (w x) B∈Icc (log B-100) (log B+D/100)) (ht:∀x,O x→100*log B≤B*(w x).h)
    (input:span (fun x=>(u (f x) (w x) B/width B (y (f x) (w x) B)+1)/2) O):
    let J:=rampTime B;let v:=fun x=>orbit B (f x) (w x) J;let r:=5*log B
    span (fun x=>(u (f x) (v x) B+r)/(2*r)) (fun x=>O x ∧ Ramped B D J (f x) (w x)):=by
  intro J v r
  let p:=fun (x:ℝ) (i:ℕ)=>orbit B (f x) (w x) i
  let X:=fun (i:ℕ) (x:ℝ)=>u (f x) (p x i) B
  let Y:=fun (i:ℕ) (x:ℝ)=>y (f x) (p x i) B
  let A:=fun (i:ℕ) (x:ℝ)=>width B (Y i x)+(i:ℝ)
  have bp:0<B:=by linarith only [big]
  have lg:100≤log B:=by linarith only [band,heat]
  obtain ⟨endSize,cap,htCost,_⟩:=ramp_price (δ:=0) (β:=0) bp le_rfl (mul_zero B) (by linarith only [lg]) lg
  have jl:0≤(J:ℝ)*log B:=mul_nonneg (Nat.cast_nonneg _) (by linarith only [lg])
  have cost:(J:ℝ)*(100*δ*log B)≤1:=by nlinarith only [pay,mul_le_mul_of_nonneg_right cap (mul_nonneg dp.le (by linarith only [lg]:0≤log B))]
  have nonneg (x) (o:O x):0≤(f x).δ:=by linarith only [(core x o).low,dp]
  have payf (x) (o:O x):(J:ℝ)*(100*(f x).δ*log B)≤1:=by nlinarith only [cost,mul_le_mul_of_nonneg_right (core x o).high jl]

  have rate:0≤100*δ*log B:=by positivity [show 0≤log B by linarith only [lg]]
  have chi (i:ℕ):Continuous (X i):=continuous_const.mul (iter f CF B w CW i).l
  have cy (i:ℕ):Continuous (Y i):=continuous_const.mul (iter f CF B w CW i).e
  have ca (i:ℕ):Continuous (A i):=by dsimp only [A,width,excess];exact (continuous_const.add (continuous_const.mul (continuous_const.max ((cy i).sub continuous_const)))).add continuous_const
  have ap (i:ℕ) (x:ℝ):0<A i x:=by change 0<16+2*max 0 (Y i x-log B)+(i:ℝ);linarith only [le_max_left 0 (Y i x-log B),Nat.cast_nonneg i (α:=ℝ)]
  have info (x:ℝ) (o:O x) (i:ℕ) (le:i≤J) (hist:∀ j ≤ i,|X j x|≤A j x):=
    ramp_path big (core x o).co (core x o).pitch (nonneg x o) ((core x o).high.trans du) (core x o).axis
      (core x o).angle.1 (ht x o) band heat (payf x o) size (start x o).1 (start x o).2 i le hist
  have data (x:ℝ) (o:O x) (i:ℕ) (le:i≤J) (hist:∀ j ≤ i,|X j x|≤A j x):
      Y i x∈Icc (log B-100) (log B+D/100+1) ∧ A i x≤10*log B:=by
    obtain ⟨l,u,_⟩:=info x o i le hist
    change y (f x) (w x) B≤Y i x at l
    change Y i x≤y (f x) (w x) B+i*(100*(f x).δ*log B) at u
    have dk:((i:ℝ)*log B)≥0:=mul_nonneg (Nat.cast_nonneg _) (by linarith only [lg])
    have uc:Y i x≤y (f x) (w x) B+i*(100*δ*log B):=by nlinarith only [u,mul_le_mul_of_nonneg_right (core x o).high dk]
    have ic:(i:ℝ)≤(J:ℝ):=by exact_mod_cast le
    have low:log B-100≤Y i x:=(start x o).1.trans l
    have high:Y i x≤log B+D/100+1:=by linarith only [uc,mul_le_mul_of_nonneg_right ic rate,cost,(start x o).2]
    refine ⟨⟨low,high⟩,?_⟩
    have z:excess B (Y i x)≤D/100+1:=max_le (by linarith only [heat]) (by linarith only [high])
    change 16+2*excess B (Y i x)+(i:ℝ)≤_
    linarith only [z,ic,cap,band,heat]
  have transition (i:ℕ) (le:i<J) (x:ℝ) (o:O x) (past:∀ j < i,|X j x|≤A j x):
      (X i x= -A i x→A (i+1) x≤X (i+1) x) ∧ (X i x=A i x→X (i+1) x≤ -A (i+1) x):=by
    let g:=core x o
    have a:1≤A i x:=by change 1≤16+2*max 0 (Y i x-log B)+(i:ℝ);linarith only [le_max_left 0 (Y i x-log B),Nat.cast_nonneg i (α:=ℝ)]
    have edges (raw:|X i x|≤A i x) :=
      by
        obtain ⟨y0,hi⟩:=data x o i le.le (fun j l=>by rcases lt_or_eq_of_le l with e|rfl;exact past _ e;exact raw)
        exact endpoints big g.co g.pitch (nonneg x o) (g.high.trans du) g.angle
          ((ht x o).trans (mul_le_mul_of_nonneg_left (Replay.height (f x) B (w x) i g.axis).1 bp.le)) (by change 0≤Y i x;linarith only [y0.1,lg])
          (by change Y i x≤_;linarith only [y0.2,band,heat]) (s:=A i x) (by change _≤width B (Y i x)+i;linarith only [Nat.cast_nonneg i (α:=ℝ)]) hi
    have gap:((i+1:ℕ):ℝ)≤3*A i x:=by
      have e:0≤excess B (Y i x):=le_max_left ..
      change _≤3*(16+2*excess B (Y i x)+(i:ℝ));rw [Nat.cast_succ];linarith only [e,Nat.cast_nonneg i (α:=ℝ)]
    constructor <;> intro e
    · have z:=(edges (by rw [e,abs_neg,abs_of_nonneg (zero_le_one.trans a)])).1 e
      rw [←show p x (i+1)=realStep B (f x) (p x i) from at_step B (f x) (w x) i] at z
      change 3*A i x+width B (Y (i+1) x)≤X (i+1) x at z
      change width B (Y (i+1) x)+((i+1:ℕ):ℝ)≤X (i+1) x;linarith only [z,gap]
    · have z:=(edges (by rw [e,abs_of_nonneg (zero_le_one.trans a)])).2 e
      rw [←show p x (i+1)=realStep B (f x) (p x i) from at_step B (f x) (w x) i] at z
      change X (i+1) x≤ -(3*A i x+width B (Y (i+1) x)) at z
      change X (i+1) x≤ -(width B (Y (i+1) x)+((i+1:ℕ):ℝ));linarith only [z,gap]
  have init:span (fun x=>(X 0 x/A 0 x+1)/2) O:=by simpa only [X,A,Y,p,orbit,Function.iterate_zero,id_eq,Nat.cast_zero,add_zero] using input
  obtain ⟨l,h,lh,ends,all⟩:=adaptive_strip X A chi ca ap init transition
  have rr:0<r:=by dsimp only [r];linarith only [lg]
  have wide (x:ℝ):r≤A J x:=by change 5*log B≤16+2*excess B (Y J x)+(J:ℝ);linarith only [endSize,(show 0≤excess B (Y J x) from le_max_left ..)]
  have left (x:ℝ) (e:(X J x/A J x+1)/2=0):(X J x+r)/(2*r)≤0:=by
    have z:X J x/A J x= -1:=by linarith only [e]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    linarith only [(div_eq_iff (ap _ _).ne').mp z,wide x]
  have right (x:ℝ) (e:(X J x/A J x+1)/2=1):1≤(X J x+r)/(2*r):=by
    apply (le_div_iff₀ (by positivity)).mpr
    have z:X J x/A J x=1:=by linarith only [e]
    linarith only [(div_eq_iff (ap _ _).ne').mp z,wide x]
  apply make_span (fun x=>(X J x+r)/(2*r)) (((chi J).add continuous_const).div_const _) _ lh
  · rcases ends with e|e
    · exact Or.inl ⟨left _ e.1,right _ e.2⟩
    · exact Or.inr ⟨right _ e.1,left _ e.2⟩
  intro x xl;obtain ⟨⟨o,hist⟩,_⟩:=all x xl
  let g:=core x o
  obtain ⟨d,_⟩:=data x o J le_rfl hist
  obtain ⟨_,_,hgt⟩:=info x o J le_rfl hist
  refine ⟨o,⟨?_,d.1,d.2,⟨(Replay.height (f x) B (w x) J g.axis).1,?_⟩⟩⟩
  · intro i lt
    have z:=(data x o i lt.le (fun j le=>hist j (le.trans lt.le))).1.2
    have zz:=exp_le_exp.mpr (show Y i x≤log B+(D/100+1) by linarith only [z])
    rw [exp_add,exp_log bp] at zz;exact active_pair (by linarith only [g.co.aa.1]) _ zz
  · nlinarith only [hgt,mul_le_mul_of_nonneg_right htCost g.axis]

end LogisticUniformCollision.Balanced.Wide.Variable
