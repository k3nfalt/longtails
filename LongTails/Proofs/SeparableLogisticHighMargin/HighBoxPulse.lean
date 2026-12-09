import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmPulse
namespace LogisticUniformCollision.HighBox
open Replay HighWarm AdjustableReset Real Set
lemma heat {B ν:ℝ} {f:Frame} {w:State} (k:f.k∈Icc (5/4:ℝ) (13/10)) (θ:f.θ=3/4) (d:0≤f.δ) (s:0≤f.s)
    (a:1-ν≤weights B f w 0) (c:weights B f w 2≤ν):
    |tilt f (realStep B f w)-tilt f w-f.δ|≤4*ν*f.δ ∧
    (realStep B f w).h-w.h∈Icc 0 (ν*f.s):=by
  let r:=weights B f w
  have id:=Reset.tilted_motion B f w 0
  change tilt f (realStep B f w)-tilt f w=f.δ*(r 0-(f.k+f.θ)*r 2) at id
  rw [θ] at id
  have v:=Reset.probabilities B f w 0
  have z:=Reset.probabilities B f w 2
  change 1-ν≤r 0 at a;change r 2≤ν at c
  change r 0∈Icc 0 1 at v;change r 2∈Icc 0 1 at z
  have p:0≤f.k+3/4:=by linarith only [k.1]
  have cst:f.k+3/4≤3:=by linarith only [k.2]
  have err:=mul_le_mul cst c z.1 (by norm_num : (0:ℝ)≤3)
  have mag:=mul_le_mul_of_nonneg_left err d
  have finite:=mul_nonneg d (mul_nonneg p z.1)
  refine ⟨?_,?_⟩
  · rw [id,abs_le];constructor <;> nlinarith only [mul_le_mul_of_nonneg_left a d,mul_le_mul_of_nonneg_left c d,mul_le_mul_of_nonneg_left v.2 d,mul_nonneg d z.1,mul_nonneg d (z.1.trans c),mag,finite]
  · change w.h+f.s*r 2-w.h∈Icc 0 (ν*f.s)
    constructor <;> nlinarith only [mul_nonneg s z.1,mul_le_mul_of_nonneg_left c s]
structure Burst (B ν:ℝ) (f:Frame) (w:State):Prop where
  first:right B f (orbit B f w 1) ν
  second:left B f (orbit B f w 2) ν
  slow:|tilt f (orbit B f w 3)-tilt f w+(f.k-5/4)*f.δ|≤12*ν*f.δ
  height:(orbit B f w 3).h-w.h∈Icc ((1-ν)*f.s) ((1+2*ν)*f.s)
  axis:|(orbit B f w 3).lam-(w.lam+1/4-weights B f w 1)|≤8*ν
lemma burst {B ν:ℝ} {f:Frame} {w:State} (C:Coeff f) (k:f.k∈Icc (5/4:ℝ) (13/10)) (θ:f.θ=3/4)
    (d:f.δ∈Icc (0:ℝ) (1/100000)) (s:f.s∈Icc (0:ℝ) f.δ)
    (b:0≤B) (no:exp (-B/1000)≤ν) (nu:ν≤1/10000)
    (es:w.E∈Icc (-(1/1000):ℝ) (1/1000)) (hh:w.h∈Icc (0:ℝ) (3/10))
    (lam:w.lam∈Icc (-(1/1000):ℝ) (1/1000))
    (a:1-ν≤weights B f w 0) (t:weights B f w 1∈Icc (18/100:ℝ) (32/100)) (c:weights B f w 2≤ν):
    Burst B ν f w:=by
  let p:=orbit B f w; let q (i:ℕ):=weights B f (p i)
  have v (i:ℕ) (j:Fin 3):q i j∈Icc (0:ℝ) 1:=Reset.probabilities B f (p i) j
  have id (i:ℕ):(p (i+1)).lam=(p i).lam+q i 0-q i 1-(3/4)*q i 2:=by simpa only [θ] using (Reset.raw_step B f w i).1
  have tilt_id (i:ℕ):tilt f (p (i+1))-tilt f (p i)=f.δ*(q i 0-(f.k+3/4)*q i 2):=by simpa only [tilt,θ] using Reset.tilted_motion B f w i
  have h_id (i:ℕ):(p (i+1)).h=(p i).h+f.s*q i 2:=(Reset.raw_step B f w i).2.2
  have kr:f.k∈Icc (0:ℝ) 4:=by constructor <;> linarith only [k.1,k.2]
  have place (i:ℕ) (bound:i≤2):(p i).E∈Icc (-(1/100):ℝ) (1/100) ∧ (p i).h∈Icc (0:ℝ) (31/100):=by
    have G:=motion B f w i kr d.1 s.1
    have n:(i:ℝ)≤2:=by exact_mod_cast bound
    have cost:=mul_le_mul n d.2 d.1 (by norm_num : (0:ℝ)≤2)
    have cost':=mul_le_mul n (s.2.trans d.2) s.1 (by norm_num : (0:ℝ)≤2)
    change (p i).E∈Icc _ _ ∧ (p i).h∈Icc _ _
    exact ⟨⟨by linarith only [G.1,es.1,cost],by linarith only [G.2.1,es.2,cost]⟩,
      ⟨hh.1.trans G.2.2.1,by linarith only [G.2.2.2,hh.2,cost']⟩⟩
  change 1-ν≤q 0 0 at a;change q 0 1∈Icc _ _ at t;change q 0 2≤ν at c
  change (p 0).lam∈Icc _ _ at lam
  have one:= (shifted C b no (place 1 (by decide)).1 (place 1 (by decide)).2).2
    (by linarith only [id 0,lam.1,a,t.2,c,nu] : 64/100≤(p 1).lam)
  change q 1 0≤ν ∧ 1-ν≤q 1 1 ∧ 1-ν≤q 1 2 at one
  have two:=(shifted C b no (place 2 (by decide)).1 (place 2 (by decide)).2).1
    (by linarith only [id 0,id 1,lam.2,(v 0 0).2,t.1,(v 0 2).1,one.1,one.2.1,one.2.2,nu] : (p 2).lam≤ -(16/100))
  change 1-ν≤q 2 0 ∧ q 2 1≤ν ∧ q 2 2≤ν at two
  have l1:|q 0 0+q 1 0+q 2 0-2|≤3*ν:=by rw [abs_le];constructor <;> linarith only [a,(v 0 0).2,one.1,(v 1 0).1,two.1,(v 2 0).2,(v 0 2).1,c]
  have l3:|q 0 2+q 1 2+q 2 2-1|≤3*ν:=by rw [abs_le];constructor <;> linarith only [c,(v 0 2).1,one.2.2,(v 1 2).2,two.2.2,(v 2 2).1]
  let τ:=q 0 2+q 1 2+q 2 2-1
  have hcoef:|f.k+3/4|≤3:=by rw [abs_le];constructor <;> linarith only [k.1,k.2]
  have per:|(f.k+3/4)*τ|≤9*ν:=by
    rw [abs_mul]
    have eq:=mul_le_mul hcoef l3 (abs_nonneg _) (by norm_num : (0:ℝ)≤3)
    dsimp only [τ];nlinarith only [eq]
  have pay:|q 0 0+q 1 0+q 2 0-(f.k+3/4)*(q 0 2+q 1 2+q 2 2)+(f.k-5/4)|≤12*ν:=by
    have z:=abs_sub (q 0 0+q 1 0+q 2 0-2) ((f.k+3/4)*τ)
    have id:q 0 0+q 1 0+q 2 0-(f.k+3/4)*(q 0 2+q 1 2+q 2 2)+(f.k-5/4)=(q 0 0+q 1 0+q 2 0-2)-(f.k+3/4)*τ:=by dsimp only [τ];ring
    rw [id];linarith only [l1,z,per]
  have slow:tilt f (p 3)-tilt f (p 0)+(f.k-5/4)*f.δ=f.δ*(q 0 0+q 1 0+q 2 0-(f.k+3/4)*(q 0 2+q 1 2+q 2 2)+(f.k-5/4)):=by linear_combination tilt_id 0+tilt_id 1+tilt_id 2
  refine ⟨one,two,?_,?_,?_⟩
  · change |tilt f (p 3)-tilt f (p 0)+(f.k-5/4)*f.δ|≤_
    rw [slow,abs_mul,abs_of_nonneg d.1];nlinarith only [mul_le_mul_of_nonneg_left pay d.1]
  · have eq:(p 3).h-(p 0).h=f.s*(q 0 2+q 1 2+q 2 2):=by linear_combination h_id 0+h_id 1+h_id 2
    change (p 3).h-(p 0).h∈Icc _ _
    rw [eq]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left c s.1,mul_le_mul_of_nonneg_left (v 0 2).1 s.1,mul_le_mul_of_nonneg_left one.2.2 s.1,mul_le_mul_of_nonneg_left (v 1 2).2 s.1,mul_le_mul_of_nonneg_left two.2.2 s.1,mul_le_mul_of_nonneg_left (v 2 2).1 s.1]
  · change |(p 3).lam-((p 0).lam+1/4-q 0 1)|≤8*ν
    rw [abs_le];constructor <;> linarith only [id 0,id 1,id 2,a,(v 0 0).2,c,(v 0 2).1,one.1,(v 1 0).1,one.2.1,(v 1 1).2,one.2.2,(v 1 2).2,two.1,(v 2 0).2,two.2.1,(v 2 1).1,two.2.2,(v 2 2).1]
end LogisticUniformCollision.HighBox
