import LongTails.Proofs.SeparableLogisticRelay.VariableThermalTime
import LongTails.Proofs.SeparableLogisticRelay.WideThermalTraverse
namespace LogisticUniformCollision.Balanced.Wide.Variable
open Replay Param Real Set LogisticUniformRelay LongTails.Proofs.SeparableLogisticPlanarShooting
lemma traverse {B D δ:ℝ} (big:10^50≤B) (Dp:0<D) (dp:0<δ) (du:δ≤1/100) (cost:D≤B*δ)
    (temp:10000≤log D) (band:1000*D≤log B)
    (f:ℝ→Frame) (w:ℝ→State) (CF:ContinuousFrame f) (CW:ContinuousState w) (O:ℝ→Prop)
    (core:∀x,O x→Profile B δ (f x)) (active:∀x,O x→B*(f x).δ≤U (f x) (w x) B)
    (start:∀x,O x→y (f x) (w x) B∈Icc 0 (log B)) (ht:∀x,O x→100*log B≤B*(w x).h)
    (input:span (fun x=>(u (f x) (w x) B/width B (y (f x) (w x) B)+1)/2) O):
    let K:=duration D δ;let v:=fun x=>orbit B (f x) (w x) K
    span (fun x=>(u (f x) (v x) B/width B (y (f x) (v x) B)+1)/2) (fun x=>O x ∧ Traced B D K (f x) (w x)):=by
  intro K v
  let p:=fun (x:ℝ) (i:ℕ)=>orbit B (f x) (w x) i
  let X:=fun (i:ℕ) (x:ℝ)=>u (f x) (p x i) B
  let Y:=fun (i:ℕ) (x:ℝ)=>y (f x) (p x i) B
  let A:=fun (i:ℕ) (x:ℝ)=>width B (Y i x)
  have bp:0<B:=by linarith only [big]
  have heat:1000≤D:=by linarith only [log_le_sub_one_of_pos Dp,temp]
  obtain ⟨length,top,pow⟩:=time bp Dp dp du cost temp
  have nonneg (x) (o:O x):0≤(f x).δ:=by linarith only [(core x o).low,dp]
  have height (i:ℕ) (x) (o:O x):100*log B≤B*(p x i).h:=(ht x o).trans (mul_le_mul_of_nonneg_left (Replay.height (f x) B (w x) i (core x o).axis).1 bp.le)
  have chi (i:ℕ):Continuous (X i):=continuous_const.mul (iter f CF B w CW i).l
  have cy (i:ℕ):Continuous (Y i):=continuous_const.mul (iter f CF B w CW i).e
  have ca (i:ℕ):Continuous (A i):=by dsimp only [A,width,excess];exact continuous_const.add (continuous_const.mul (continuous_const.max ((cy i).sub continuous_const)))
  have ap (i:ℕ) (x:ℝ):0<A i x:=by change 0<16+2*max 0 (Y i x-log B);linarith only [le_max_left 0 (Y i x-log B)]
  have info (x:ℝ) (o:O x) (i:ℕ) (le:i≤K) (hist:∀ j ≤ i,|X j x|≤A j x):
      Y i x≤log B+D/100 ∧ (∀ j ≤ i,Y j x≤Y i x) ∧ (p x i).h≤(w x).h+((i:ℝ)/B)*(f x).s:=by
    let G:=core x o
    have power:(1+50*(f x).δ)^K≤D/100:=(pow_le_pow_left₀ (by linarith only [nonneg x o]) (by linarith only [G.high]) K).trans pow
    obtain ⟨g,order,cap⟩:=controlled big G.co G.pitch (nonneg x o) (G.high.trans du) G.angle.1 G.axis heat band G.heat
      (active x o) (start x o).2 (ht x o) K i le power hist
    have e:(1+50*(f x).δ)^i≤D/100:=(pow_le_pow_right₀ (by linarith only [nonneg x o]) le).trans power
    change 1+excess B (Y i x)≤_ at g
    exact ⟨by linarith only [g,e,(show Y i x-log B≤excess B (Y i x) from le_max_right ..)],order,cap⟩
  have first (i:ℕ) (le:i<K) (x:ℝ) (o:O x) (past:∀ j < i,|X j x|≤A j x)
      (site:|X i x|≤A i x):=
    info x o i le.le (fun j l=>by rcases lt_or_eq_of_le l with e|rfl;exact past _ e;exact site)
  have edges (i:ℕ) (le:i<K) (x:ℝ) (o:O x) (past:∀ j < i,|X j x|≤A j x) (site:|X i x|≤A i x):=
    by
      obtain ⟨upper,order,_⟩:=first i le x o past site
      have inc:=order 0 (Nat.zero_le i)
      change y (f x) (w x) B≤Y i x at inc
      let G:=core x o
      have a:=endpoints big G.co G.pitch (nonneg x o) (G.high.trans du) G.angle (height i x o) ((start x o).1.trans inc)
        (by change Y i x≤_;linarith only [upper,band,heat]) (s:=A i x) le_rfl
        (by change 16+2*max 0 (Y i x-log B)≤10*log B
            rcases le_total (Y i x-log B) 0 with low|up
            · rw [max_eq_left low];linarith only [band,heat]
            · rw [max_eq_right up];linarith only [upper,band,heat])
      exact a
  have transition (i:ℕ) (le:i<K) (x:ℝ) (o:O x) (past:∀ j < i,|X j x|≤A j x):
      (X i x= -A i x→A (i+1) x≤X (i+1) x) ∧ (X i x=A i x→X (i+1) x≤ -A (i+1) x):=by
    have a:0≤A i x:=(ap i x).le
    constructor <;> intro e
    · have h:|X i x|≤A i x:=by rw [e,abs_neg,abs_of_nonneg a]
      have z:=(edges i le x o past h).1 e
      rw [←show p x (i+1)=realStep B (f x) (p x i) from at_step B (f x) (w x) i] at z
      change 3*A i x+A (i+1) x≤X (i+1) x at z;linarith only [z,a]
    · have h:|X i x|≤A i x:=by rw [e,abs_of_nonneg a]
      have z:=(edges i le x o past h).2 e
      rw [←show p x (i+1)=realStep B (f x) (p x i) from at_step B (f x) (w x) i] at z
      change X (i+1) x≤ -(3*A i x+A (i+1) x) at z;linarith only [z,a]
  obtain ⟨l,r,lr,ends,all⟩:=adaptive_strip X A chi ca ap input transition
  refine ⟨l,r,lr,ends,?_⟩
  intro x hx;obtain ⟨⟨o,path⟩,last⟩:=all x hx
  let G:=core x o
  obtain ⟨high,ord,cap⟩:=info x o K le_rfl path
  have paid:1≤(f x).δ*(K:ℝ):=by nlinarith only [mul_le_mul_of_nonneg_right G.low (Nat.cast_nonneg K (α:=ℝ)),length]
  have low:=finish_height big G.co G.pitch (nonneg x o) (ht x o) G.axis (start x o).1 (by linarith only [band,heat]) K paid
    (fun i l=>⟨(info x o i l (fun j le=>path j (le.trans l))).2.1 0 (Nat.zero_le _),ord i l⟩) path
  have bh:((K:ℝ)/B)≤1/100:=(div_le_iff₀ bp).mpr (by linarith only [top])
  refine ⟨⟨o,⟨?_,low,high,⟨(Replay.height (f x) B (w x) K G.axis).1,?_⟩⟩⟩,last⟩
  · intro i il
    have z:y (f x) (p x i) B≤log B+D/100:=(ord i il.le).trans high
    have bound:=exp_le_exp.mpr z
    rw [exp_add,exp_log bp] at bound
    exact active_pair (by linarith only [G.co.aa.1]) _ bound
  · nlinarith only [cap,mul_le_mul_of_nonneg_right bh G.axis]

end LogisticUniformCollision.Balanced.Wide.Variable
