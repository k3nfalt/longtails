import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxMacro
import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmLedger
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm
def heatAt (n:ℕ):Bool:=decide (n%26=25)
def fires (n:ℕ):ℕ:=n-n/26
noncomputable def level (M k:ℝ) (n:ℕ):=centre n-(M+1/6+(fires n:ℝ))*(k-129/100)
lemma fires_heat {t:ℕ} (on:t%26=25):fires (t+1)=fires t:=by unfold fires;omega
lemma fires_burst {t:ℕ} (off:t%26≠25):fires (t+1)=fires t+1:=by unfold fires;omega
lemma level_next (M k:ℝ) (t:ℕ):level M k (t+1)=level M k t+(if heatAt t then 1 else -(k-5/4)):=by
  dsimp only [level];rw [centre_next];by_cases on:t%26=25
  · simp [heatAt,on,fires_heat on];ring
  · simp [heatAt,on,fires_burst on];ring
noncomputable def driftPath (B:ℝ) (f:Frame) (start:State) (v:ℕ→ℝ):ℕ→State
  | 0=>start
  | t+1=>let p:=driftPath B f start v t
         evolve (heatAt t) B f (tilt f p) p.h (v t)
structure Ledger (B ν:ℝ) (f:Frame) (start:State) (v:ℕ→ℝ) (M:ℝ) (t:ℕ):Prop where
  shift:|tilt f (driftPath B f start v t)-f.δ*level M f.k t|≤f.δ*(1/1000+12*(t:ℝ)*ν)
  low:(fires t:ℝ)*f.s/2≤(driftPath B f start v t).h-start.h
  high:(driftPath B f start v t).h-start.h≤3*(t:ℝ)*f.s
lemma step {B ν M:ℝ} {f:Frame} {start:State} {v:ℕ→ℝ} (t:ℕ) (old:Ledger B ν f start v M t)
    (report:let p:=driftPath B f start v t;Report (heatAt t) B ν f (tilt f p) p.h (v t)):
    Ledger B ν f start v M (t+1):=by
  let p:=driftPath B f start v t;let r:=driftPath B f start v (t+1)
  have go:=report.slow;have high:=report.height
  change |tilt f r-tilt f p-(if heatAt t then f.δ else -((f.k-5/4)*f.δ))|≤_ at go
  change (if heatAt t then 0 else f.s/2)≤r.h-p.h ∧ r.h-p.h≤3*f.s at high
  refine ⟨?_,?_,?_⟩
  · rw [level_next];change |tilt f r-f.δ*(level M f.k t+_)|≤_
    let y:=if heatAt t then 1 else -(f.k-5/4)
    have mult:(if heatAt t then f.δ else -((f.k-5/4)*f.δ))=f.δ*y:=by cases e:heatAt t <;> simp [y,e]; ring
    rw [mult] at go
    have id:tilt f r-f.δ*(level M f.k t+y)=(tilt f r-tilt f p-f.δ*y)+(tilt f p-f.δ*level M f.k t):=by ring
    rw [id];apply (abs_add_le ..).trans;push_cast
    nlinarith only [go,old.shift]
  · by_cases h:t%26=25
    · rw [fires_heat h];simp [heatAt,h] at high;change _≤r.h-start.h;nlinarith only [high.1,old.low]
    · rw [fires_burst h];simp [heatAt,h] at high;change _≤r.h-start.h;push_cast;nlinarith only [high.1,old.low]
  · change r.h-start.h≤_;push_cast;nlinarith only [old.high,high.2]
structure Supply (B ν M:ℝ) (f:Frame) (start:State) (N:ℕ):Prop where
  anchor:|tilt f start-f.δ*level M f.k 0|≤f.δ/1000
  h0:0≤start.h
  top:start.h+3*(N:ℝ)*f.s≤3/10
  pitch:(M+1/6+(fires N:ℝ))*|f.k-129/100|≤8/100
  positive:0≤M
  reserve:(N:ℝ)*ν≤1/10000
lemma limits {B ν M:ℝ} {f:Frame} {start:State} {v:ℕ→ℝ} {N t:ℕ} (env:Env B ν f) (sup:Supply B ν M f start N)
    (old:Ledger B ν f start v M t) (le:t≤N):
    let p:=driftPath B f start v t
    tilt f p∈Icc (-(21/10)*f.δ) (-(8/10)*f.δ) ∧ p.h∈Icc (0:ℝ) (3/10):=by
  intro p;have hp:0≤ν:=(exp_pos _).le.trans env.ghost
  have nt:(t:ℝ)≤N:=by exact_mod_cast le
  have cnt:(fires t:ℝ)≤fires N:=by exact_mod_cast (show fires t≤fires N by unfold fires;omega)
  have cut:|(M+1/6+(fires t:ℝ))*(f.k-129/100)|≤8/100:=by
    rw [abs_mul,abs_of_nonneg (by linarith only [sup.positive,Nat.cast_nonneg (fires t) (α:=ℝ)]:0≤M+1/6+(fires t:ℝ))]
    nlinarith only [sup.pitch,mul_le_mul_of_nonneg_right cnt (abs_nonneg (f.k-129/100))]
  have z:=center_bounds t
  have range:level M f.k t∈Icc (-(202/100):ℝ) (-(86/100)):=by
    dsimp only [level];constructor <;> linarith only [(abs_le.mp cut).1,(abs_le.mp cut).2,z.1,z.2]
  have slack:1/1000+12*(t:ℝ)*ν≤1/100:=by nlinarith only [sup.reserve,mul_le_mul_of_nonneg_right nt hp]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith only [(abs_le.mp old.shift).1,mul_le_mul_of_nonneg_left range.1 env.delta.1.le,mul_le_mul_of_nonneg_left slack env.delta.1.le,env.delta.1]
  · nlinarith only [(abs_le.mp old.shift).2,mul_le_mul_of_nonneg_left range.2 env.delta.1.le,mul_le_mul_of_nonneg_left slack env.delta.1.le,env.delta.1]
  · nlinarith only [sup.h0,old.low,mul_nonneg (Nat.cast_nonneg (fires t) (α:=ℝ)) env.leak.1]
  · nlinarith only [sup.top,old.high,mul_le_mul_of_nonneg_right nt env.leak.1]
lemma run {B ν M:ℝ} {f:Frame} {start:State} {v:ℕ→ℝ} {N:ℕ} (env:Env B ν f) (sup:Supply B ν M f start N)
    (controls:∀t<N,v t∈Icc (0:ℝ) 1):∀t≤N,Ledger B ν f start v M t:=by
  intro t;induction t with
  | zero=>intro _;refine ⟨?_,?_,?_⟩
          · simpa [driftPath,div_eq_mul_inv] using sup.anchor
          · simp [driftPath,fires]
          · simp [driftPath]
  | succ t ih=>
    intro le;have lt:t<N:=by omega
    have old:=ih lt.le
    obtain ⟨range,height⟩:=limits env sup old lt.le
    exact step t old (cycle env _ (controls t lt) range height)
end LogisticUniformCollision.HighBox
