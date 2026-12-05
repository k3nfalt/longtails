import LongTails.Proofs.SeparableLogisticNestedPair.CalendarBounds
import FixedPointTheorems.brouwer

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting

open SeparableLogisticShiftedShooting (Cell tape)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
open SeparableLogisticShiftedOutput (Trace)

variable {K P J : ℕ}
abbrev Axis (K P J : ℕ) := Fin 5 ⊕ Pivot K P J

def low (τ t : ℝ) : Axis K P J→ℝ
  | .inl i => ![-1,-1,0,0,0] i
  | .inr (.core ..) => -τ
  | .inr (.aux ..) => 0
  | .inr (.joint ..) => -t

noncomputable def high (τ t : ℝ) : Axis K P J→ℝ
  | .inl i => ![1,1,1/32,1/64,1/64] i
  | .inr (.core ..) => τ
  | .inr (.aux ..) => t
  | .inr (.joint ..) => t

abbrev Cube (K P J : ℕ) (τ t : ℝ) := Set.Icc (low (K:=K) (P:=P) (J:=J) τ t) (high τ t)

def embedOld : Cell K P → Axis K P J
  | .inl i => .inl (i.castLE (by decide))
  | .inr (k,a) => .inr (.core k a)

noncomputable def gates {τ t : ℝ} (x : Cube K P J τ t) : Gates K P J :=
  ⟨tape (fun i=>x.val (embedOld i)),
    fun k=>⟨x.val (.inr (.joint k true)),x.val (.inr (.joint k false))⟩,
    fun k s j plus=>x.val (.inr (.aux k s j plus))⟩

lemma gateFit {τ t : ℝ} (x : Cube K P J τ t) (tn : 0≤τ) : (gates x).Fit τ t := by
  have old : (fun i=>x.val (embedOld i))∈Set.Icc
      (SeparableLogisticShiftedShooting.lo K P τ) (SeparableLogisticShiftedShooting.hi K P τ) := by
    constructor
    · rintro (i|⟨k,a⟩)
      · have v := x.property.1 (embedOld (.inl i))
        fin_cases i <;> exact v
      · exact x.property.1 (.inr (.core k a))
    · rintro (i|⟨k,a⟩)
      · have v := x.property.2 (embedOld (.inl i))
        fin_cases i <;> exact v
      · exact x.property.2 (.inr (.core k a))
  refine ⟨SeparableLogisticShiftedShooting.inside tn _ old,fun k=>?_,fun k s j plus=>?_⟩
  · exact ⟨abs_le.mpr ⟨x.property.1 (.inr (.joint k true)),x.property.2 (.inr (.joint k true))⟩,abs_le.mpr ⟨x.property.1 (.inr (.joint k false)),x.property.2 (.inr (.joint k false))⟩⟩
  · exact ⟨x.property.1 (.inr (.aux k s j plus)),x.property.2 (.inr (.aux k s j plus))⟩

lemma oldClose {τ t : ℝ} (tp : 0<τ) (x y : Cube K P J τ t) :
    (gates x).source.close (gates y).source τ ((1+1/τ)*dist x y) := by
  apply SeparableLogisticShiftedShooting.close tp.le (by positivity)
  intro i
  have bound := dist_le_pi_dist x.val y.val (embedOld i)
  change dist (x.val (embedOld i)) (y.val (embedOld i)) ≤ dist x y at bound
  rw [Real.dist_eq] at bound
  apply bound.trans
  rcases i with a|a
  · change dist x y≤1*((1+1/τ)*dist x y)
    nlinarith only [mul_nonneg (one_div_pos.mpr tp).le (dist_nonneg (x:=x) (y:=y))]
  · change dist x y≤τ*((1+1/τ)*dist x y)
    rw [←mul_assoc,mul_add,mul_one,mul_one_div_cancel tp.ne',add_mul,one_mul]
    linarith only [mul_nonneg tp.le (dist_nonneg (x:=x) (y:=y))]

lemma weightContinuous {δ r v τ t : ℝ} (S : Scale δ r v) (T : Timing δ τ P K)
    (k : Fin K) (a : SeparableLogisticMixedPivots.Gate P) :
    Continuous (fun x : Cube K P J τ t=>gateWeight δ r v (gates x) k a) := by
  let C : NNReal := ⟨128*(1+1/τ),by positivity [T.noise]⟩
  apply (show LipschitzWith C _ from LipschitzWith.of_dist_le_mul _).continuous
  intro x y
  rw [Real.dist_eq]
  have raw := SeparableLogisticNominalScores.secant S T (gates x).source (gates y).source
    (gateFit x T.noise.le).core (gateFit y T.noise.le).core (by positivity [T.noise])
    (oldClose T.noise x y) (.pivot k a)
  change _ ≤ (128*(1+1/τ))*dist x y
  rw [mul_assoc]
  exact raw

lemma targetContinuous {δ r v τ t : ℝ} (S : Scale δ r v) (T : Timing δ τ P K) (i : Fin 3) :
    Continuous (fun x : Cube K P J τ t=>(gates x).source.target δ r v i) := by
  let C : NNReal := ⟨(1+1/τ)/2,by positivity [T.noise]⟩
  apply (show LipschitzWith C _ from LipschitzWith.of_dist_le_mul _).continuous
  intro x y
  rw [Real.dist_eq]
  have raw := SeparableLogisticShiftedOutput.target_secant S T (gates x).source (gates y).source
    (gateFit x T.noise.le).core (gateFit y T.noise.le).core (by positivity [T.noise])
    (oldClose T.noise x y) i
  change _ ≤ ((1+1/τ)/2)*dist x y
  linarith only [raw]

lemma simultaneous {τ t : ℝ} (a : 0≤τ) (b : 0≤t)
    (F : Cube K P J τ t → Axis K P J → ℝ) (cont : ∀i,Continuous (fun x=>F x i))
    (inside : ∀x,F x∈Cube K P J τ t) : ∃x,F x=x.val := by
  let L := low (K:=K) (P:=P) (J:=J) τ t
  let U := high (K:=K) (P:=P) (J:=J) τ t
  have le : L≤U := by
    rintro (i|p)
    · fin_cases i <;> norm_num [L,U,low,high]
    · cases p <;> dsimp [L,U,low,high] <;> linarith
  have ne : (Set.Icc L U).Nonempty := ⟨L,le_rfl,le⟩
  let f : C(Cube K P J τ t,Cube K P J τ t) :=
    ⟨fun x=>⟨F x,inside x⟩,(continuous_pi cont).subtype_mk _⟩
  obtain ⟨x,fix⟩ := brouwer_fixed_point (Set.Icc L U) (convex_Icc ..) isCompact_Icc ne f
  exact ⟨x,congrArg Subtype.val fix⟩

end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
