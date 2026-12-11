import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmChart
namespace LogisticUniformCollision.HighWarm
open Real Replay Param Set
def elapsed:ℕ→ℕ
 | 0=>0
 | t+1=>elapsed t+if t%26=25 then 1 else 3
noncomputable def centre (t:ℕ):ℝ:= -(94/100)-(t%26:ℕ)/25
lemma center_bounds (t:ℕ):centre t∈Icc (-(194/100):ℝ) (-(94/100)):=by
  have z:(t%26:ℕ)<26:=Nat.mod_lt _ (by decide)
  have le:((t%26:ℕ):ℝ)≤25:=by exact_mod_cast (show t%26≤25 by omega)
  dsimp only [centre];constructor <;> linarith only [le,Nat.cast_nonneg (t%26) (α:=ℝ)]
lemma centre_next (t:ℕ):
    centre (t+1) = centre t + if t%26=25 then 1 else -(1/25):=by
  dsimp only [centre];by_cases p:t%26=25
  · have q:(t+1)%26=0:=by omega
    simp [p,q]
  · have q:(t+1)%26=t%26+1:=by omega
    simp [p,q];ring
structure Receipt (B ν:ℝ) (f:Frame) (w:State) (t:ℕ):Prop where
  slow:|tilt f (orbit B f w (elapsed t))-f.δ*centre t|≤f.δ*(1/100+12*(t:ℝ)*ν)
  above:(((t-t/26:ℕ):ℝ)/2)*f.s≤(orbit B f w (elapsed t)).h-w.h
  below:(orbit B f w (elapsed t)).h-w.h≤3*(t:ℝ)*f.s
  seen:∀j<elapsed t,∃i,1/2≤weights B f (orbit B f w j) i
lemma start {B ν:ℝ} {f:Frame} {w:State} (a:|tilt f w+94/100*f.δ|≤f.δ/100):Receipt B ν f w 0:=by
  constructor
  · simpa [elapsed,orbit,centre,div_eq_mul_inv,mul_comm,sub_eq_add_neg] using a
  · simp [elapsed,orbit]
  · simp [elapsed,orbit]
  · simp [elapsed]
lemma step {B ν:ℝ} {f:Frame} {w:State} (t:ℕ) (old:Receipt B ν f w t) (_d:0≤f.δ) (_s:0≤f.s)
    (_noise:ν∈Icc (0:ℝ) (1/100))
    (advance:let p:=orbit B f w (elapsed t); let v:=orbit B f w (elapsed (t+1)); let H:=t%26=25
      |tilt f v-tilt f p-(if H then f.δ else -(f.δ/25))|≤12*ν*f.δ ∧
      (if H then 0 else f.s/2)≤v.h-p.h ∧ v.h-p.h≤3*f.s ∧
      ∀j,elapsed t≤j→j<elapsed (t+1)→∃i,1/2≤weights B f (orbit B f w j) i):
    Receipt B ν f w (t+1):=by
  let p:=orbit B f w (elapsed t);let v:=orbit B f w (elapsed (t+1))
  obtain ⟨sp,lo,hi,ex⟩:=advance
  have si:|tilt f v-f.δ*centre (t+1)|≤f.δ*(1/100+12*((t+1:ℕ):ℝ)*ν):=by
    let drift : ℝ := if t%26=25 then 1 else -(1/25)
    have localError : |tilt f v - tilt f p - f.δ*drift| ≤ 12*ν*f.δ := by
      by_cases last : t%26=25 <;> simpa [drift,last,div_eq_mul_inv] using sp
    rw [centre_next]
    change |tilt f v - f.δ*(centre t + drift)| ≤ _
    rw [show tilt f v - f.δ*(centre t + drift) =
      (tilt f v - tilt f p - f.δ*drift) + (tilt f p - f.δ*centre t) by ring]
    push_cast
    exact (abs_add_le ..).trans (by nlinarith only [old.slow,localError])
  constructor
  · exact si
  · by_cases h:t%26=25
    · have count:(t+1)-(t+1)/26=t-t/26:=by omega
      rw [count];simp only [h,ite_true] at lo
      linarith only [old.above,lo]
    · have count:(t+1)-(t+1)/26=(t-t/26)+1:=by omega
      rw [count];push_cast;simp only [h,ite_false] at lo
      nlinarith only [old.above,lo]
  · push_cast;nlinarith only [old.below,hi]
  · intro j le;by_cases q:j<elapsed t
    · exact old.seen j q
    · exact ex j (by omega) le
end LogisticUniformCollision.HighWarm
