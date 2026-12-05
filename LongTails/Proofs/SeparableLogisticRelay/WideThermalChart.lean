import LongTails.Proofs.SeparableLogisticRelay.RelayFiniteStrip

namespace LogisticUniformRelay

open Real Set LongTails.Proofs.SeparableLogisticPlanarShooting

lemma adaptive_strip {K:ℕ} {O:ℝ→Prop} (X A:ℕ→ℝ→ℝ)
    (cx:∀i,Continuous (X i)) (ca:∀i,Continuous (A i)) (ap:∀i v,0<A i v)
    (init:span (fun v=>(X 0 v/A 0 v+1)/2) O)
    (flip:∀i<K,∀v,O v→(∀ j < i,|X j v|≤A j v)→
      (X i v= -(A i v) → A (i+1) v≤X (i+1) v) ∧ (X i v=A i v→X (i+1) v≤ -(A (i+1) v))):
    span (fun v=>(X K v/A K v+1)/2) (fun v=>O v ∧ ∀j≤K,|X j v|≤A j v):=by
  let Z:=fun i v=>X i v/A i v
  have bound (i:ℕ) (v:ℝ):|Z i v|≤1 ↔ |X i v|≤A i v:=by
    dsimp only [Z];rw [abs_div,abs_of_pos (ap i v),div_le_one (ap i v)]
  have walk (i:ℕ) (hi:i<K) (v:ℝ) (o:O v) (past:∀ j < i,|Z j v|≤1):
      (Z i v= -1 → 1≤Z (i+1) v) ∧ (Z i v=1 → Z (i+1) v≤ -1):=by
    obtain ⟨lo,up⟩:=flip i hi v o (fun j l=>(bound j v).mp (past j l))
    constructor
    · intro a;apply (le_div_iff₀ (ap _ _)).mpr;rw [one_mul]
      apply lo;have eq:=(div_eq_iff (ap i v).ne').mp a;linarith only [eq]
    · intro a;apply (div_le_iff₀ (ap _ _)).mpr;rw [neg_one_mul]
      apply up;have eq:=(div_eq_iff (ap i v).ne').mp a;linarith only [eq]
  have zz:∀i,Continuous (Z i):=fun i=>(cx i).div (ca i) (fun v=>(ap i v).ne')
  obtain ⟨l,r,lr,ends,all⟩:=finite_strip Z zz (fun _=>1) (fun _=>zero_lt_one)
    (by simpa only [mul_one] using init) walk
  refine ⟨l,r,lr,by simpa only [mul_one] using ends,?_⟩
  intro v h;obtain ⟨⟨o,past⟩,endraw⟩:=all v h
  refine ⟨⟨o,fun j le=>?_⟩,by simpa only [mul_one] using endraw⟩
  apply (bound j v).mp
  rcases lt_or_eq_of_le le with lt|rfl
  · exact past j lt
  · change (Z j v+1)/(2*1)∈Icc (0:ℝ) 1 at endraw
    exact abs_le.mpr ⟨by linarith only [endraw.1],by linarith only [endraw.2]⟩

end LogisticUniformRelay
