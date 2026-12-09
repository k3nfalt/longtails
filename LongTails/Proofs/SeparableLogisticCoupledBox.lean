import LongTails.Proofs.SeparableLogisticClippedResidual
import LongTails.Proofs.SeparableLogisticLogitControl
import LongTails.Proofs.SeparableLogisticShiftedShooting

namespace LongTails.Proofs.SeparableLogisticCoupledBox

open SeparableLogisticMixedStages (Timing)
open SeparableLogisticMixedPivots (Gate lower)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticShiftedOutput SeparableLogisticShiftedShooting
open SeparableLogisticClippedResidual (error residual)

structure Schedule (J K P : ℕ) where
  gram : Trace K P → Fin 3 → Fin 3 → ℝ
  score : Trace K P → Fin J → Fin 3 → ℝ
  sign : Fin J → Fin 3 → Option Bool
  slot : Fin K × Gate P → Fin J × Fin 3

structure Regular {J K P : ℕ} (A : Schedule J K P) (τ U : ℝ) : Prop where
  unit : ∀ w, w.inside τ → ∀ a i, |A.gram w a i|≤1
  gram : ∀ w u, w.inside τ → u.inside τ → ∀ D, 0≤D → w.close u τ D →
    ∀ a i, |A.gram w a i-A.gram u a i|≤D
  score : ∀ w u, w.inside τ → u.inside τ → ∀ D, 0≤D → w.close u τ D →
    ∀ s i, |A.score w s i-A.score u s i|≤U*D

abbrev Index (J K P : ℕ) := Cell K P ⊕ (Fin J × Fin 3)

noncomputable def input {J K P : ℕ} (x : Index J K P→ℝ) := tape (fun i => x (.inl i))

noncomputable def errors {J K P : ℕ} (x : Index J K P→ℝ) (s : Fin J) (a : Fin 3) := x (.inr (s,a))

noncomputable def update {J K P : ℕ} (A : Schedule J K P) (δ r v B d : ℝ)
    (x : Index J K P → ℝ) : Index J K P → ℝ :=
  let w := input x
  let E := error (A.gram w) (errors x)
  Sum.elim (Sum.elim (w.target δ r v) (fun g => w.nextLogit δ r v B g.1 g.2-E (A.slot g).1 (A.slot g).2))
    (fun s => match A.sign s.1 s.2 with
      | none => 0
      | some z => residual B d z (A.score w s.1 s.2+E s.1 s.2))

lemma fixed {δ r v τ B d ξ U : ℝ} {K P J : ℕ} (S : Scale δ r v) (T : Timing δ τ P K)
    (A : Schedule J K P) (R : Regular A τ U) (bp : 0<B) (xi : 0<ξ) (_up : 0≤U)
    (small : 24*(J:ℝ)*ξ≤τ) (tu : τ≤1) (logit : -Real.log (lower δ P)≤B*τ/2)
    (heat : 8192≤B*τ) (box : Real.exp (-(B*d))≤ξ)
    (lip : B*Real.exp (-(B*d))*(U+1)≤ξ/2) :
    let low : Index J K P→ℝ := Sum.elim (lo K P τ) (fun _ => -ξ)
    let high : Index J K P→ℝ := Sum.elim (hi K P τ) (fun _ => ξ)
    ∃ x∈Set.Icc low high,update A δ r v B d x=x := by
  intro low high
  let wt : Index J K P→ℝ := Sum.elim (weight K P τ) (fun _ => ξ)
  have old {x : Index J K P→ℝ} (X : x∈Set.Icc low high) :
      (fun i => x (.inl i))∈Set.Icc (lo K P τ) (hi K P τ) :=
    ⟨fun i => X.1 (.inl i),fun i => X.2 (.inl i)⟩
  have tail {x : Index J K P→ℝ} (X : x∈Set.Icc low high) (s : Fin J) (i : Fin 3) :
      |errors x s i|≤ξ := abs_le.mpr ⟨X.1 (.inr (s,i)),X.2 (.inr (s,i))⟩
  apply SeparableLogisticWeightedBox.fixed low high wt (ρ:=1/2)
  · intro i;rcases i with (i|j)|s
    · fin_cases i <;> norm_num [low,high,lo,hi]
    · exact neg_le_self T.noise.le
    · exact neg_le_self xi.le
  · intro i;rcases i with (i|j)|s
    · exact zero_lt_one
    · exact T.noise
    · exact xi
  · intro x X
    have Q : (input x).inside τ := inside T.noise.le _ (old X)
    obtain ⟨b,k,a⟩ := target_box S T (input x) Q
    have bounds (i : Index J K P) : update A δ r v B d x i∈Set.Icc (low i) (high i) := by
      rcases i with (i|j)|s
      · fin_cases i
        · exact abs_le.mp b
        · exact abs_le.mp k
        · exact a
      · apply abs_le.mp
        have o := SeparableLogisticLogitControl.size S T bp (input x) Q j.1 j.2
        have e := SeparableLogisticClippedResidual.error_bound xi.le (R.unit _ Q) (tail X) ((A.slot j).1:ℕ) (A.slot j).2
        apply (abs_sub _ _).trans
        have l : -Real.log (lower δ P)/B≤τ/2 := (div_le_iff₀ bp).mpr (by linarith only [logit])
        nlinarith only [o,l,e,small,T.noise,mul_nonneg (Nat.cast_nonneg J (α:=ℝ)) xi.le]
      · change -ξ≤_ ∧ _≤ξ
        apply abs_le.mp
        change |(match A.sign s.1 s.2 with | none => 0 | some z => residual B d z _)|≤ξ
        split
        · rw [abs_zero];exact xi.le
        · exact (SeparableLogisticClippedResidual.bound bp.le _ _ _).trans box
    exact ⟨fun i => (bounds i).1,fun i => (bounds i).2⟩
  · norm_num
  · norm_num
  · intro x X y Y D dp dist i
    have Q : (input x).inside τ := inside T.noise.le _ (old X)
    have Q' : (input y).inside τ := inside T.noise.le _ (old Y)
    have rel : (input x).close (input y) τ D := close T.noise.le dp _ _ (fun i => dist (.inl i))
    have del (s : Fin J) (a : Fin 3) : |errors x s a-errors y s a|≤ξ*D := dist (.inr (s,a))
    have E (s : Fin J) (a : Fin 3) :
        |error (A.gram (input x)) (errors x) s a-error (A.gram (input y)) (errors y) s a|≤τ*D/4 := by
      apply (SeparableLogisticClippedResidual.error_lip xi.le dp (R.unit _ Q) (R.gram _ _ Q Q' D dp rel)
        (tail Y) del _ _).trans
      nlinarith only [mul_le_mul_of_nonneg_right small dp]
    rcases i with (i|j)|s
    · change |(input x).target δ r v i-(input y).target δ r v i|≤1*(1/2*D)
      exact (target_secant S T _ _ Q Q' dp rel i).trans_eq (by ring)
    · change |(_-error (A.gram (input x)) (errors x) _ _)-(_-error (A.gram (input y)) (errors y) _ _)|≤τ*(1/2*D)
      have o := SeparableLogisticLogitControl.variation S T bp (input x) (input y) Q Q' dp rel j.1 j.2
      have l : 2048*D/B≤τ*D/4 := (div_le_iff₀ bp).mpr (by nlinarith only [mul_le_mul_of_nonneg_right heat dp])
      exact (SeparableLogisticMixedSensitivity.sub_diff o (E (A.slot j).1 (A.slot j).2)).trans (by linarith only [l])
    · change |(match A.sign s.1 s.2 with | none => 0 | some z => residual B d z _)-
          (match A.sign s.1 s.2 with | none => 0 | some z => residual B d z _)|≤ξ*(1/2*D)
      cases h : A.sign s.1 s.2 with
      | none => dsimp only;rw [sub_self,abs_zero];positivity
      | some z =>
        dsimp only
        have l := SeparableLogisticMixedSensitivity.sum_diff (R.score _ _ Q Q' D dp rel s.1 s.2) (E s.1 s.2)
        have h' : U*D+τ*D/4≤(U+1)*D := by nlinarith only [mul_le_mul_of_nonneg_right tu dp,dp]
        apply (SeparableLogisticClippedResidual.lip bp.le d z _ _).trans
        have p : 0≤B*Real.exp (-(B*d)) := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left (l.trans h') p,mul_le_mul_of_nonneg_right lip dp]

end LongTails.Proofs.SeparableLogisticCoupledBox
