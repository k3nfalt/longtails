import LongTails.Proofs.SeparableLogisticShiftedOutput

namespace LongTails.Proofs.SeparableLogisticShiftedShooting

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticShiftedShape
open SeparableLogisticShiftedStages SeparableLogisticMixedPivots SeparableLogisticShiftedOutput

open SeparableLogisticMixedStages (Timing)

abbrev Cell (N P : ℕ) := Fin 3 ⊕ (Fin N × Gate P)

noncomputable def read {N P : ℕ} (x : Cell N P → ℝ) (j : ℕ) (g : Gate P) :=
  if h : j<N then x (.inr (⟨j,h⟩,g)) else 0

noncomputable def fill {N P : ℕ} (x : Cell N P → ℝ) (j : ℕ) : Tape :=
  ⟨read x j .third,read x j .initial,fun i => if h : i<P then read x j (.pair ⟨i,h⟩ false) else 0,
    fun i => if h : i<P then read x j (.pair ⟨i,h⟩ true) else 0⟩

noncomputable def tape {N P : ℕ} (x : Cell N P → ℝ) : Trace N P :=
  ⟨x (.inl 0),x (.inl 1),x (.inl 2),fill x⟩

noncomputable def lo (N P : ℕ) (τ : ℝ) : Cell N P→ℝ :=
  Sum.elim ![-1,-1,0] (fun _ => -τ)

noncomputable def hi (N P : ℕ) (τ : ℝ) : Cell N P→ℝ :=
  Sum.elim ![1,1,1/32] (fun _ => τ)

noncomputable def weight (N P : ℕ) (τ : ℝ) : Cell N P→ℝ :=
  Sum.elim (fun _ => 1) (fun _ => τ)

lemma inside {N P : ℕ} {τ : ℝ} (hp : 0≤τ) (x : Cell N P→ℝ) (hx : x∈Set.Icc (lo N P τ) (hi N P τ)) :
    (tape x).inside τ := by
  have raw (j : ℕ) (g : Gate P) : |read x j g|≤τ := by
    unfold read
    split
    next hj => exact abs_le.mpr ⟨hx.1 (.inr (⟨j,hj⟩,g)),hx.2 (.inr (⟨j,hj⟩,g))⟩
    next => simpa only [abs_zero] using hp
  refine ⟨abs_le.mpr ⟨hx.1 (.inl 0),hx.2 (.inl 0)⟩,abs_le.mpr ⟨hx.1 (.inl 1),hx.2 (.inl 1)⟩,
    ⟨hx.1 (.inl 2),hx.2 (.inl 2)⟩,fun j => ⟨raw j .third,raw j .initial,?_,?_⟩⟩
  all_goals
    intro i
    dsimp only [tape,fill]
    split
    · exact raw j _
    · simpa only [abs_zero] using hp

lemma close {N P : ℕ} {τ D : ℝ} (hp : 0≤τ) (dp : 0≤D) (x y : Cell N P→ℝ)
    (h : ∀ i,|x i-y i| ≤ weight N P τ i*D) : (tape x).close (tape y) τ D := by
  have raw (j : ℕ) (g : Gate P) : |read x j g-read y j g|≤τ*D := by
    by_cases hj : j<N
    · simpa only [read,dite_eq_left hj,weight,Sum.elim_inr] using h (.inr (⟨j,hj⟩,g))
    · simp only [read,dite_eq_right hj,sub_zero,abs_zero];exact mul_nonneg hp dp
  have one (i : Fin 3) : |x (.inl i)-y (.inl i)|≤D := by simpa [weight] using h (.inl i)
  refine ⟨one 0,one 1,one 2,fun j => ⟨raw j .third,raw j .initial,?_,?_⟩⟩
  all_goals
    intro i
    dsimp only [tape,fill]
    by_cases hi : i<P
    · simp only [dite_eq_left hi];exact raw j _
    · simp only [dite_eq_right hi,sub_zero,abs_zero];exact mul_nonneg hp dp

end LongTails.Proofs.SeparableLogisticShiftedShooting
