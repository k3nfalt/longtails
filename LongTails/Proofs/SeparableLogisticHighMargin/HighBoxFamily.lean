import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxSchedule
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxContinuity
namespace LogisticUniformCollision.HighBox
open Real Set Replay Adjustable HighWarm
noncomputable def sensor (c d₀:ℝ) (J j:ℕ) (D K:ℝ):Frame:=axes c (slopeAt (total J) j K) (widthAt d₀ (total J) D)
structure Trial (B c ν d₀ D K T:ℝ) (J m j:ℕ):Prop where
  env:Env B ν (sensor c d₀ J j D K)
  angle:(sensor c d₀ J j D K).δ∈Icc (99*d₀/100) (101*d₀/100)
  room:100≤c*(sensor c d₀ J j D K).δ
  source:let f:=sensor c d₀ J j D K;Supply B ν (total J) f (seed f B (preTap f T) J m) (26*j)
  reserve:let f:=sensor c d₀ J j D K;(seed f B (preTap f T) J m).h+3*((26*j:ℕ):ℝ)*f.s≤1/8
  initial:let f:=sensor c d₀ J j D K;let w:=seed f B (preTap f T) J m
          (T=0→w.second f≤ -(f.δ/10)) ∧ (T=1→f.δ/10≤w.second f)
  first:let f:=sensor c d₀ J j D K
        (D=0→(burnEnd f B J).third f≤ -(f.δ/10)) ∧ (D=1→f.δ/10≤(burnEnd f B J).third f)
  history:let f:=sensor c d₀ J j D K;preTap f T=weights B f (burnEnd f B J) 2→
          ∀t<1+(11*J+6)+2+m, ∃i,margin (orbit B f Physical.zero t) f i≤0
lemma trial {B c ν d₀ D K T:ℝ} {J m j:ℕ} (C:Schedule B c ν J m j d₀)
    (δ:D∈Icc (0:ℝ) 1) (κ:K∈Icc (0:ℝ) 1) (t:T∈Icc (0:ℝ) 1):Trial B c ν d₀ D K T J m j:=by
  obtain ⟨⟨f,t,e,d,w,a,n,s,l,i,r,h⟩⟩:=configure C δ κ t
  subst t;subst f;exact ⟨w,a,n,s,l,i,r,h⟩
variable {X:Type*} [TopologicalSpace X]
lemma sensor_cont {B c ν d₀:ℝ} {D K:X→ℝ} {J m j:ℕ} (C:Schedule B c ν J m j d₀)
    (a:Continuous D) (b:Continuous K) (range:∀x,D x∈Icc (0:ℝ) 1 ∧ K x∈Icc (0:ℝ) 1):
    Shape (fun x=>sensor c d₀ J j (D x) (K x)):=by
  have t (x:X):=trial C (range x).1 (range x).2 (show (0:ℝ)∈Icc 0 1 by constructor <;> norm_num)
  refine shape ?_ ?_ (fun x=>(t x).env.delta.1) ?_
  · dsimp only [widthAt];fun_prop
  · dsimp only [slopeAt];fun_prop
  · intro x;let f:=sensor c d₀ J j (D x) (K x);change 0<c-2/f.δ
    have g:100≤c*f.δ:=(t x).room
    exact sub_pos.mpr ((div_lt_iff₀ (t x).env.delta.1).mpr (by linarith only [g]))
lemma history_shape {f:X→Frame} {B:ℝ} (J:ℕ) (F:Shape f):
    Flow fun x=>burnEnd (f x) B J:=by
  have start:Flow fun x=>State.start (f x):=by
    obtain ⟨d,θ,k,s⟩:=F;constructor <;> dsimp only [State.start] <;> fun_prop
  exact iter _ F _ _ start _
lemma third_cont {f:X→Frame} {p:X→State} (F:Shape f) (P:Flow p):Continuous fun x=>(p x).third (f x):=by
  obtain ⟨d,θ,k,s⟩:=F;obtain ⟨l,e,h⟩:=P;dsimp only [State.third,Frame.b,Frame.K];fun_prop
lemma path_cont {B ν:ℝ} {f:X→Frame} {p:X→State} {v:ℕ→X→ℝ} (F:Shape f) (P:Flow p) (A:∀x,Env B ν (f x))
    (V:∀i,Continuous (v i)) (R:∀i x,v i x∈Icc (0:ℝ) 1) (i:ℕ):
    Flow fun x=>driftPath B (f x) (p x) (fun r=>v r x) i:=by
  induction i with
  | zero=>exact P
  | succ i ih=>exact warm_evolve (heatAt i) F A (tilt_cont F ih) ih.h (V _) (R _)
lemma odds_cont {q:X→ℝ} (B:ℝ) (c:Continuous q) (m:∀x,q x∈Ioo (0:ℝ) 1):
    Continuous fun x=>LongTails.Proofs.SeparableLogisticBoxInverse.odds (q x)/B:=by
  have r (x):0<(1-q x)/q x:=div_pos (sub_pos.mpr (m x).2) (m x).1
  exact (((continuous_const.sub c).div c (fun x=>(m x).1.ne')).log (fun x=>(r x).ne')).div_const _
end LogisticUniformCollision.HighBox
