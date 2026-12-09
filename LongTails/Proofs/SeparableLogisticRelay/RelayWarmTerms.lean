import LongTails.Proofs.SeparableLogisticRelay.RelayWarmSigns
namespace LogisticUniformCollision.Warm
open Replay Set
lemma error_box {B η:ℝ} {f:Frame} {w:State} (h:Near B f w η):
    let Q:=r B f w
    |e₁ Q|≤3*η ∧ |e₂ Q|≤2*η ∧ e₃ Q∈Icc (0:ℝ) (2*η):=by
  intro Q
  have v (j:ℕ) (i:Fin 3):Q j i∈Icc (0:ℝ) 1:=Reset.probabilities B f (orbit B f w j) i
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  change 1-Q 0 0≤η at h0;change Q 0 2≤η at h1;change Q 1 0≤η at h2
  change 1-Q 1 1≤η at h3;change 1-Q 2 0≤η at h4;change Q 2 1≤η at h5;change Q 2 2≤η at h6
  have nn:0≤η:=(v 0 2).1.trans h1
  simp only [e₁,e₂,e₃,abs_le,mem_Icc]
  exact ⟨⟨by linarith only [h0,h4,(v 1 0).1,nn],by linarith only [h2,(v 0 0).2,(v 2 0).2,nn]⟩,
    ⟨by linarith only [h3,(v 2 1).1,nn],by linarith only [h5,(v 1 1).2,nn]⟩,
    by linarith only [(v 0 2).1,(v 2 2).1],by linarith only [h1,h6]⟩
lemma residuals {B η:ℝ} {f:Frame} {w:State} (b:0<B) (a:f.a∈Icc (99/100:ℝ) 1)
    (d:f.d∈Icc (0:ℝ) 1) (bb:f.b∈Icc (0:ℝ) 1) (z:f.z∈Icc (0:ℝ) 1)
    (h:Near B f w η) (k:f.k=4):
    let Q:=r B f w
    let u:=orbit B f w 3
    |(u.X f B-w.X f B)/B-(2*f.a-1-Q 0 1-f.d*Q 1 2)|≤7*η ∧
    |(orbit B f w 1).third f-(W w f-f.b+f.d*Q 0 1-f.b/f.a*(w.X f B/B))|≤2*η ∧
    u.E=w.E+f.δ*(1+Q 0 1-4*Q 1 2+(e₂ Q-4*e₃ Q)) ∧ |e₂ Q-4*e₃ Q|≤10*η :=by
  intro Q u
  obtain ⟨X,E,_⟩:=three w f B
  obtain ⟨e1,e2,e3⟩:=error_box h
  change |e₁ Q|≤_ at e1;change |e₂ Q|≤_ at e2;change e₃ Q∈Icc _ _ at e3
  have nn:0≤η:=by linarith only [e3.1,e3.2]
  have p0:0≤f.a:=by linarith only [a.1]
  have ae:|f.a*e₁ Q|≤3*η:=by
    rw [abs_mul,abs_of_nonneg p0];simpa only [one_mul] using mul_le_mul a.2 e1 (abs_nonneg _) zero_le_one
  have de:f.d*e₃ Q∈Icc (0:ℝ) (2*η):=⟨mul_nonneg d.1 e3.1,by simpa only [one_mul] using mul_le_mul d.2 e3.2 e3.1 zero_le_one⟩
  have X1:(u.X f B-w.X f B)/B-(2*f.a-1-Q 0 1-f.d*Q 1 2)=f.a*e₁ Q-e₂ Q-f.d*e₃ Q:=by rw [X];field_simp [b.ne'];ring
  have T:=third_next w f B (by linarith only [a.1])
  have τ:(orbit B f w 1).third f-(W w f-f.b+f.d*Q 0 1-f.b/f.a*(w.X f B/B))=f.b*(1-Q 0 0)+f.z*Q 0 2:=by
    change (realStep B f w).third f-_=_
    change B*(realStep B f w).third f=B*(W w f-f.b+f.d*Q 0 1)-f.b/f.a*w.X f B+B*(f.b*(1-Q 0 0)+f.z*Q 0 2) at T
    field_simp [b.ne',show f.a≠0 by linarith only [a.1]] at T ⊢
    linear_combination T
  have q0:1-Q 0 0≤η:=h.first;have q2:Q 0 2≤η:=h.third
  have pos:0≤1-Q 0 0:=sub_nonneg.mpr (Reset.probabilities B f w 0).2
  have pos2:0≤Q 0 2:=(Reset.probabilities B f w 2).1
  have y:=mul_le_mul bb.2 q0 pos zero_le_one
  have y':=mul_le_mul z.2 q2 pos2 zero_le_one
  have l:=mul_nonneg bb.1 pos;have l':=mul_nonneg z.1 pos2
  rw [X1,τ]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [(abs_le.mp ae).1,(abs_le.mp e2).2,de.2]
  · linarith only [(abs_le.mp ae).2,(abs_le.mp e2).1,de.1,nn]
  · linarith only [l,l',nn]
  · nlinarith only [y,y']
  · rw [k] at E;change u.E=w.E+f.δ*(1+Q 0 1-4*Q 1 2+e₂ Q-4*e₃ Q) at E;linear_combination E
  · linarith only [(abs_le.mp e2).1,e3.2]
  · linarith only [(abs_le.mp e2).2,e3.1,nn]
end LogisticUniformCollision.Warm
