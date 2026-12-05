import LongTails.Proofs.SeparableLogisticNestedPair.PhysicalError

namespace LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

open SeparableLogisticMixedEpoch (Frame)
open scoped RealInnerProductSpace
noncomputable section

lemma increments {f : Frame} {k v u h : ℝ} (kp : 0<k) (ku : k<1) (scale : 0<1-k*v^2)
    (mp : 0≤f.m) (sp : 0≤f.s) (a b : Fin 5→ℝ) (i : Fin 5) :
    score f k v u h (fun j=>a j+b j) i=score f k v u h a i+
      ∑j,b j*score f k v u h (fun z=>if z=j then 1 else 0) i := by
  let rows:=row f k v u h
  have lin (l : Fin 5→ℝ) : score f k v u h l i=∑j,l j*⟪rows j,rows i⟫ := by
    unfold score
    rw [←rowRead (u:=u) (h:=h) f kp ku scale mp sp l i]
    simp only [sum_inner,real_inner_smul_left,rows]
  rw [lin,lin]
  simp_rw [lin (fun z=>if z=_ then 1 else 0)]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,add_mul,Finset.sum_add_distrib]

def counts (B : ℝ) (read : (Fin 5→ℝ)→Fin 5→ℝ) : ℕ→Fin 5→ℝ
  | 0 => 0
  | j+1 => fun i=>counts B read j i+Real.sigmoid (-(B*read (counts B read j) i))

end
end LongTails.Proofs.SeparableLogisticNestedPair.FiveGram

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting

open ExpandedClock
open SeparableLogisticMixedEpoch (Frame)
noncomputable section
variable {K P J : ℕ} {τ t δ r c B d : ℝ} {N : ℤ} {burn : ℕ} {x : Cube K P J τ t}

lemma replay {T : ℕ}
    (kp : 0<(physical δ r N c x).Kx) (ku : (physical δ r N c x).Kx<1)
    (scale : 0<1-(physical δ r N c x).Kx*(slope N x)^2)
    (mp : 0≤(projected δ r x).m) (sp : 0≤(projected δ r x).s)
    (proper : ∀j<T,∀i,tailAt (K:=K) (P:=P) (J:=J) N burn j i=none →
      (physical δ r N c x).amount ((physical δ r N c x).calendarMark N burn j i)=
        Real.sigmoid (-(B*(readout δ r N c x ((physical δ r N c x).coefficients N burn j) i+
          thermalError δ r c B d N burn x j i))))
    (saturated : ∀j<T,∀i h,tailAt (K:=K) (P:=P) (J:=J) N burn j i=some h →
      (physical δ r N c x).amount ((physical δ r N c x).calendarMark N burn j i)=(if h then 1 else 0) ∧
      (let z:=readout δ r N c x ((physical δ r N c x).coefficients N burn j) i+
        thermalError δ r c B d N burn x j i
       if h then z≤ -d else d≤z)) :
    ∀j≤T,∀i,readout δ r N c x (FiveGram.counts B (readout δ r N c x) j) i=
      readout δ r N c x ((physical δ r N c x).coefficients N burn j) i+
        thermalError δ r c B d N burn x j i := by
  let w:=physical δ r N c x
  let read:=readout δ r N c x
  let dose:=fun j i=>w.amount (w.calendarMark N burn j i)
  exact corrected_run (tailAt (K:=K) (P:=P) (J:=J) N burn) (gramAt δ r N c x)
    (fun j=>read (w.coefficients N burn j)) (fun j=>read (FiveGram.counts B read j)) dose T
    (fun _=>rfl) (fun j _ i=>FiveGram.increments kp ku scale mp sp _ _ i)
    (fun j _ i=>FiveGram.increments kp ku scale mp sp _ _ i) proper saturated

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
