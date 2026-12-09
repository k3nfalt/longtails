import LongTails.Proofs.SeparableLogisticHighMargin.HighPairGeometry
import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmIgnite
namespace LogisticUniformCollision.HighPulse
open Replay HighWarm Real Set
def site (a:Bool):Fin 3:=if a then 1 else 0
noncomputable def read (a:Bool) (f:Frame) (w:State):=margin w f (site a)
noncomputable def Q (a:Bool) (B:ℝ) (f:Frame) (w:State):=weights B f w (site a)
lemma response (a:Bool) (B:ℝ) (f:Frame) (w:State):Q a B f w=sigmoid (-(B*read a f w)):=by cases a <;> rfl
lemma feedback (a:Bool) (B:ℝ) (f:Frame) (w:State):
    read (!a) f (realStep B f w)=read (!a) f w-f.a*Q a B f w+Q (!a) B f w+
      (if a then -f.b else f.d)*weights B f w 2:=by
  let x:=weights B f w 0;let y:=weights B f w 1;let z:=weights B f w 2
  cases a
  · change (w.add f x y z).second f=w.second f-f.a*x+y+f.d*z
    dsimp only [State.second,State.add,Frame.d,Frame.a];ring
  · change (w.add f x y z).first=w.first-f.a*y+x+(-f.b)*z
    dsimp only [State.first,State.add,Frame.a,Frame.b];ring
structure Pure (a:Bool) (B ν:ℝ) (f:Frame) (w:State):Prop where
  pivot:Q a B f w∈Icc (f.δ/500) (f.δ/2)
  quiet:Q (!a) B f w≤ν ∧ weights B f w 2≤ν
  advance: |read (!a) f (realStep B f w)-(read (!a) f w-f.a*Q a B f w)|≤2*ν
  below:Q a B f w=f.δ/500 → f.δ/1000≤read (!a) f (realStep B f w)
  above:Q a B f w=f.δ/2 → read (!a) f (realStep B f w)≤ -(f.δ/1000)
  tall: (realStep B f w).h-w.h∈Icc 0 (f.s*ν)
  energy: if a then |tilt f (realStep B f w)-tilt f w|≤4*f.δ*ν else
    tilt f (realStep B f w)-tilt f w∈Icc (f.δ^2/1000) (f.δ^2/2)
lemma pure {B ν:ℝ} (a:Bool) {f:Frame} {w:State} (k:f.k=129/100) (θ:f.θ=3/4) (d:f.δ∈Ioc (0:ℝ) (1/10^6))
    (sp:0≤f.s) (Z:tilt f w∈Icc (2*f.δ/100) (16*f.δ/100)) (h:10*f.δ≤w.h)
    (bp:0<B) (tiny:exp (-(B*(f.δ/1000)))≤ν) (noise:ν≤f.δ/10000)
    (act:Q a B f w∈Icc (f.δ/500) (f.δ/2)):Pure a B ν f w:=by
  have zero:0≤ν:=(exp_pos _).le.trans tiny
  have aa:f.a∈Icc (99/100:ℝ) 1:=by dsimp only [Frame.a];constructor <;> linarith only [d.1,d.2]
  have aa0:0≤f.a:=by linarith only [aa.1]
  have aa2: (Q a B f w)=sigmoid (-(B*read a f w)):=response ..
  have obs:=active_read bp d.1 (by linarith only [d.2] : f.δ≤1/1000)
    (tiny.trans_lt (by linarith only [noise,d.1])) (aa2 ▸ act)
  have alt:read (!a) f w∈Icc (f.δ/50) (4*f.δ/10) ∧ f.δ≤w.third f:=by
    cases a
    · have R:=straddle k θ d Z h (Or.inl obs);exact ⟨R.1.1 obs,R.2⟩
    · have R:=straddle k θ d Z h (Or.inr obs);exact ⟨R.1.2 obs,R.2⟩
  have barely {t:ℝ} (lo:f.δ/1000≤t):sigmoid (-(B*t))≤ν:=by
    have x:=Replay.binary (y:=(0:ℝ)) bp.le (Or.inl ⟨rfl,lo⟩);linarith only [(abs_le.mp (x.trans tiny)).2]
  have un:Q (!a) B f w≤ν:=by rw [response];exact barely (by linarith only [alt.1.1,d.1])
  have off:weights B f w 2≤ν:=barely (by linarith only [alt.2,d.1] : f.δ/1000≤w.third f)
  let G:=if a then -f.b else f.d
  have ang:|G|≤1:=by
    cases a
    · change |f.d|≤1
      dsimp only [Frame.d];rw [k,θ,abs_le];constructor <;> linarith only [aa.1,aa.2,d.1,d.2]
    · change |(-f.b)|≤1
      dsimp only [Frame.b];rw [k,θ,abs_le];constructor <;> linarith only [aa.1,aa.2,d.1,d.2]
  have qe:0≤Q (!a) B f w:=(Reset.probabilities ..).1
  have q3:=Reset.probabilities B f w 2
  have err:|read (!a) f (realStep B f w)-(read (!a) f w-f.a*Q a B f w)|≤2*ν:=by
    rw [feedback]

    rw [show read (!a) f w-f.a*Q a B f w+Q (!a) B f w+G*weights B f w 2-(read (!a) f w-f.a*Q a B f w)=Q (!a) B f w+G*weights B f w 2 by ring]
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg qe,abs_mul,abs_of_nonneg q3.1];nlinarith only [un,mul_le_mul ang off q3.1 zero_le_one])
  refine ⟨act,⟨un,off⟩,err,?_,?_,?_,?_⟩
  · intro v;rw [v] at err
    nlinarith only [(abs_le.mp err).1,alt.1.1,mul_le_mul_of_nonneg_right aa.2 d.1.le,noise,d.1]
  · intro v;rw [v] at err
    nlinarith only [(abs_le.mp err).2,alt.1.2,mul_le_mul_of_nonneg_right aa.1 d.1.le,noise,d.1]
  · change w.h+f.s*weights B f w 2-w.h∈Icc _ _
    exact ⟨by nlinarith only [mul_nonneg sp q3.1],by nlinarith only [mul_le_mul_of_nonneg_left off sp]⟩
  · have ti:=Reset.tilted_motion B f w 0
    change tilt f (realStep B f w)-tilt f w=f.δ*(weights B f w 0-(f.k+f.θ)*weights B f w 2) at ti
    rw [k,θ] at ti
    cases a
    · change weights B f w 0∈Icc _ _ at act
      simp only [Bool.false_eq_true,ite_false];rw [ti]
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_left act.1 d.1.le,mul_le_mul_of_nonneg_left act.2 d.1.le,
        mul_le_mul_of_nonneg_left off d.1.le,mul_le_mul_of_nonneg_left noise d.1.le,mul_nonneg d.1.le q3.1]
    · change weights B f w 0≤ν at un;have q0:=Reset.probabilities B f w 0
      simp only [ite_true];rw [ti,abs_le]
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_left un d.1.le,mul_le_mul_of_nonneg_left off d.1.le,mul_nonneg d.1.le q3.1,mul_nonneg d.1.le q0.1,mul_nonneg d.1.le zero]
end LogisticUniformCollision.HighPulse
