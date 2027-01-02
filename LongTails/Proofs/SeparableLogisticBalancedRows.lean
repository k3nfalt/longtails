import LongTails.Proofs.SeparableLogisticActiveData
import LongTails.Proofs.SeparableLogisticRareGeometry
import LongTails.Proofs.SeparableLogisticModerate

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticRareGeometry
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticBalancedRows

variable {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n) (e : Fin 3 ↪ Fin p.n)

noncomputable def arm (g t b : ℝ) : Point p := embed e (p.R*g) (p.R*t) (p.R*b)

noncomputable def balanced (g t b : ℝ) : Data p :=
  data index (arm e g t b) (arm e g t (-b)) (arm e g (-g) 0)

lemma exact_params {g b t : ℝ} (hm : 0 < m) (hr : 0 < r) (hg : 0 < g) (ht : g ≤ t)
    (hunit : g^2+t^2+b^2=1) (hR : 0 < p.R) (hγ : p.R*g=p.γ) :
    margin (balanced index e g t b)=p.γ ∧ radius (balanced index e g t b)=p.R := by
  have t0 := hg.trans_le ht
  let u := embed e 1 0 0
  have hu : ‖u‖=1 := by
    have e : ‖u‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq,show u = embed e 1 0 0 from rfl,embed_inner]; norm_num
    nlinarith only [e,norm_nonneg u]
  let ind : Fin 3 → Fin p.n :=
    ![index (.inl ⟨0,hm⟩),index (.inr (.inl ⟨0,hm⟩)),index (.inr (.inr ⟨0,hr⟩))]
  let q : Fin 3 → ℝ := ![g/(2*(t+g)),g/(2*(t+g)),t/(t+g)]
  constructor
  · rw [← hγ]
    apply margin_of_barycenter _ u ind q (mul_pos hR hg).le hu
    · intro i
      obtain ⟨j,rfl⟩ := index.surjective i
      rcases j with i | i | i <;> simp [balanced,signed_at,row,u,arm,embed_inner]
    · intro i
      fin_cases i <;> simp [q] <;> positivity
    · simp [q,Fin.sum_univ_three]; field_simp; ring
    · simp [balanced,ind,q,Fin.sum_univ_three,signed_at,row,u,arm,embed_smul,embed_add]
      congr 1 <;> field_simp <;> ring
  · have norm (s a : ℝ) : ‖arm e g s a‖^2 = p.R^2*(g^2+s^2+a^2) := by
      rw [← real_inner_self_eq_norm_sq, arm,embed_inner]; ring
    have first : ‖arm e g t b‖ = p.R := by
      have q := norm t b
      rw [hunit,mul_one] at q
      nlinarith only [q,norm_nonneg (arm e g t b),hR]
    have second : ‖arm e g t (-b)‖ ≤ p.R := by
      have q := norm t (-b)
      rw [neg_sq,hunit,mul_one] at q
      nlinarith only [q,hR]
    have last : ‖arm e g (-g) 0‖ ≤ p.R := by
      have h : g^2+(-g)^2+0^2 ≤ 1 := by nlinarith only [hunit,ht,hg,sq_nonneg b]
      nlinarith only [norm (-g) 0,mul_le_mul_of_nonneg_left h (sq_nonneg p.R),hR]
    refine radius_of_witness _ (fun i => ?_) (index (.inl ⟨0,hm⟩)) ?_
    · obtain ⟨j,rfl⟩ := index.surjective i
      rcases j with i | i | i <;> simp [balanced,data,row,first,second,last]
    · simp [balanced,data,row,first]

lemma score_update {g t b B : ℝ} {w : Point p} (hR : 0 < p.R) (hr : 0 < (r:ℝ))
    (h : ⟪w,arm e g t b⟫ = ⟪w,arm e g t (-b)⟫) (s a : ℝ) :
    let Y := ⟪w,arm e g t b⟫
    let X := ⟪w,arm e g (-g) 0⟫
    ⟪step (balanced index e g t b) (B*(p.n:ℝ)/p.R^2) w,arm e g s a⟫ =
      ⟪w,arm e g s a⟫ + B*r*((2*m/r)*(g^2+t*s)*Real.sigmoid (-Y) +
        (g^2-g*s)*Real.sigmoid (-X)) := by
  dsimp only
  unfold balanced step gradient
  rw [sum_rows index _ _ _ (fun x => Real.sigmoid (-⟪w,x⟫) • x), ← h]
  simp only [smul_neg,sub_neg_eq_add, ← Nat.cast_smul_eq_nsmul ℝ,inner_add_left,
    real_inner_smul_left,arm,embed_inner]
  have hn : (0:ℝ) < p.n := by positivity
  field_simp
  ring

lemma scores {g t b B : ℝ} {w : Point p} (hR : 0 < p.R) (hr : 0 < (r:ℝ))
    (h : ⟪w,arm e g t b⟫ = ⟪w,arm e g t (-b)⟫) :
    let Y := ⟪w,arm e g t b⟫
    let X := ⟪w,arm e g (-g) 0⟫
    let z := step (balanced index e g t b) (B*(p.n:ℝ)/p.R^2) w
    let k := 2*(m:ℝ)/r
    let c := g^2-t*g
    ⟪z,arm e g t b⟫ = ⟪z,arm e g t (-b)⟫ ∧
    ⟪z,arm e g t b⟫ = Y+B*r*(k*(g^2+t^2)*Real.sigmoid (-Y)+c*Real.sigmoid (-X)) ∧
    ⟪z,arm e g (-g) 0⟫ = X+B*r*(k*c*Real.sigmoid (-Y)+2*g^2*Real.sigmoid (-X)) := by
  dsimp only
  rw [score_update index e hR hr h t b,score_update index e hR hr h t (-b),
    score_update index e hR hr h (-g) 0,← h]
  exact ⟨rfl,by ring,by ring⟩

end LongTails.Proofs.SeparableLogisticBalancedRows
