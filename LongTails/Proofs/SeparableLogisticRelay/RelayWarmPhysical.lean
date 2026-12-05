import LongTails.Proofs.SeparableLogisticRelay.RelayWarmTerms
import LongTails.Proofs.SeparableLogisticRelay.RelayEdges
import LongTails.Proofs.SeparableLogisticRelay.RelayFeedback
import LongTails.Proofs.SeparableLogisticRelay.CollisionDamping
namespace LogisticUniformCollision.Warm
open Replay Set
lemma comparison {B η:ℝ} {f:Frame} {w:State} (b:10^8≤B) (tiny:η≤1/1000000)
    (a:f.a∈Icc (99999/100000:ℝ) 1) (d:f.d∈Icc (74999/100000:ℝ) (75001/100000))
    (bb:f.b∈Icc (74999/100000:ℝ) (75001/100000)) (z:f.z∈Icc (0:ℝ) 1)
    (h:Near B f w η) (k:f.k=4) (raw:|w.X f B|≤8):
    let Q:=r B f w;let u:=orbit B f w 3;let M:=(orbit B f w 1).third f
    |M-(W w f-f.b+f.d*Q 0 1)|≤1/100000 ∧
    |u.X f B/B-(2*f.a-1-Q 0 1-f.d*Q 1 2)|≤1/100000 ∧
    u.E=w.E+f.δ*(1+Q 0 1-4*Q 1 2+(e₂ Q-4*e₃ Q)) ∧ |e₂ Q-4*e₃ Q|≤1/1000 :=by
  intro Q u M
  have bp:0<B:=by linarith only [b]
  have a0: (99/100:ℝ)≤f.a:=by linarith only [a.1]
  have cc:=residuals bp ⟨a0,a.2⟩ ⟨by linarith only [d.1],by linarith only [d.2]⟩ ⟨by linarith only [bb.1],by linarith only [bb.2]⟩ z h k
  obtain ⟨X,T,E,err⟩:=cc
  have div:|w.X f B/B|≤1/10^7:=by rw [abs_div,abs_of_pos bp,div_le_iff₀ bp];nlinarith only [b,raw]
  have frac:f.b/f.a∈Icc (0:ℝ) 2:=by refine ⟨div_nonneg (by linarith only [bb.1]) (by linarith only [a.1]),(div_le_iff₀ (by linarith only [a.1]:0<f.a)).mpr ?_⟩;linarith only [bb.2,a.1]
  have prod:|f.b/f.a*(w.X f B/B)|≤2/10^7:=by rw [abs_mul,abs_of_nonneg frac.1];nlinarith only [mul_le_mul frac.2 div (abs_nonneg _) (by norm_num : (0:ℝ)≤2)]
  change |M-(W w f-f.b+f.d*Q 0 1-f.b/f.a*(w.X f B/B))|≤_ at T
  change |(u.X f B-w.X f B)/B-(2*f.a-1-Q 0 1-f.d*Q 1 2)|≤_ at X
  rw [sub_div] at X
  exact ⟨abs_le.mpr ⟨by linarith only [(abs_le.mp T).1,(abs_le.mp prod).2,tiny],by linarith only [(abs_le.mp T).2,(abs_le.mp prod).1,tiny]⟩,
    abs_le.mpr ⟨by linarith only [(abs_le.mp X).1,(abs_le.mp div).1,tiny],by linarith only [(abs_le.mp X).2,(abs_le.mp div).2,tiny]⟩,E,by linarith only [err,tiny]⟩
lemma true_edges {B η:ℝ} {f:Frame} {w:State} (b:10^8≤B) (tiny:η≤1/1000000)
    (no:Real.exp (-B/1000)≤1/1000) (a:f.a∈Icc (99999/100000:ℝ) 1)
    (d:f.d∈Icc (74999/100000:ℝ) (75001/100000)) (bb:f.b∈Icc (74999/100000:ℝ) (75001/100000))
    (z:f.z∈Icc (0:ℝ) 1) (h:Near B f w η) (k:f.k=4) (raw:|w.X f B|≤8)
    (wp:W w f∈Icc (187/1000:ℝ) (188/1000))
    (t:r B f w 0 1∈Icc (1/8:ℝ) (7/8)):
    let T:=r B f w 0 1;let Y:=(orbit B f w 3).X f B/B
    (T=14/100→8/100≤Y) ∧ (T=37/100→Y≤ -8/100) ∧ (T=55/100→Y≤ -8/100) ∧ (T=86/100→8/100≤Y):=by
  obtain ⟨M,Y,_,_⟩:=comparison b tiny a d bb z h k raw
  exact pulse_edges (by linarith only [b]) no t (by rfl) wp a bb d (M.trans (by norm_num)) (Y.trans (by norm_num))
end LogisticUniformCollision.Warm
