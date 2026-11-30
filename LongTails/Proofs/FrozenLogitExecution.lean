import LongTails.Proofs.FrozenReadoutCoordinates
import LongTails.Proofs.FrozenLogitDynamics
import LongTails.Proofs.Execution

open OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.FrozenLogitExecution

open LongTails.Setups
open BrightnessFrozenReadout
open TwoSampleQuadraticPerceptron (Features margin)
open ManySampleConvolutionalPerceptron (Space)
open FrozenReadoutCoordinates
open FrozenLogitDynamics (path force)
open BrightnessRotationRawDynamics (iterate)

noncomputable def margins (p : RawParams) (w : ℝ × Features p.d) := score p.rows w

noncomputable def gram (p : RawParams) (i j : Fin p.n) := ⟪p.z j,p.z i⟫

lemma step_scores (p : RawParams) (w : ℝ × Features p.d) (η : ℝ) (i : Fin p.n) :
    margins p (w + η • (answer p.rows w).1) i =
    margins p w i + η * (p.R^2*p.dc i*force p.dc (margins p w) +
      force (gram p i) (margins p w)) := by
  let m := margins p w
  have hv (j : Fin p.n) : vote (m j) = Real.sigmoid (-m j) := by
    simp [vote,Real.sigmoid_def]
  change (p.R*p.dc i)*(w.1 + η*((p.n:ℝ)⁻¹*∑ j, (p.R*p.dc j)*vote (m j))) +
    ⟪w.2 + η • ((p.n:ℝ)⁻¹ • ∑ j, vote (m j) • p.z j),p.z i⟫ = _
  simp only [inner_add_left,real_inner_smul_left,sum_inner,hv,mul_assoc p.R,← Finset.mul_sum]
  change _ = (p.R*p.dc i)*w.1 + ⟪w.2,p.z i⟫ + η * _
  simp only [force,gram]
  have hsum : ∑ j, Real.sigmoid (-m j)*⟪p.z j,p.z i⟫ =
      ∑ j, ⟪p.z j,p.z i⟫*Real.sigmoid (-(margins p w j)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm ..
  rw [hsum]
  dsimp only [m]
  ring

lemma path_scores (p : RawParams) (hR : 0 < p.R) (η : ℝ) (k : ℕ) :
    margins p (iterate p η k) =
      path p.dc (margins p p.input.start) (gram p) (p.R^2)⁻¹ (η*p.R^2) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    rw [BrightnessRotationRawDynamics.next,step_scores,ih]
    simp only [path]
    field_simp

lemma fits_iff (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0) (hR : 0 < R)
    (K : ℕ) (b η : ℝ) (k : ℕ) :
    let p := coordinates X s R K b
    BrightnessScaledTwoTap.Fitted (X.joint s R) X.x (physical X s R (iterate p η k)) ↔
      fits p.rows (iterate p η k) := by
  unfold BrightnessScaledTwoTap.Fitted fits
  exact forall_congr' fun i => by rw [score_eq X s hg hR K b _ (iterate_centered ..)]

lemma execution_hits {Q S : Type*} (f : S → S) (score : S → Prop) [DecidablePred score]
    (point : Q → S) (step : Q → Q) (init : Q) (s : ℕ → S)
    (hstart : point init = s 0) (hs : ∀ k, s (k+1) = f (s k))
    (hstep : ∀ q, point (step q) = if score (point q) then point q else f (point q))
    (k : ℕ) : score (point (step^[k] init)) ↔ ∃ j ≤ k, score (s j) := by
  have eq_or (j : ℕ) : score (point (step^[j] init)) ∨ point (step^[j] init) = s j := by
    induction j with
    | zero => exact Or.inr hstart
    | succ j ih =>
      rw [Function.iterate_succ_apply',hstep]
      split_ifs with H
      · exact Or.inl H
      · exact Or.inr (by rw [ih.resolve_left H,hs])
  induction k with
  | zero => simp [hstart]
  | succ k ih =>
    rw [Function.iterate_succ_apply',hstep]
    split_ifs with H
    · exact iff_of_true H <| (ih.mp H).imp fun _ h => ⟨h.1.trans (Nat.le_succ _),h.2⟩
    · rw [(eq_or k).resolve_left H,← hs]
      constructor
      · exact fun h => ⟨k+1,le_rfl,h⟩
      · rintro ⟨j,hj,hf⟩
        rcases Nat.eq_or_lt_of_le hj with rfl | hh
        · exact hf
        · exact (H (ih.mpr ⟨j,Nat.le_of_lt_succ hh,hf⟩)).elim


lemma execution_iff (X : Cohort) (s : Space X.d) {R : ℝ} (hg : gain s ≠ 0) (hR : 0 < R)
    (K : ℕ) (b η : ℝ)
    (A : Algorithm (Space X.d) (BrightnessScaledTwoTap.Reply X.d) (Space X.d))
    (hA : usesRate (X.joint s R) η A)
    (o : Oracle (Space X.d) (BrightnessScaledTwoTap.Reply X.d))
    (ho : ∀ t q ξ, o.answer t q ξ = BrightnessScaledTwoTap.answer (X.joint s R) X.x q.2)
    (seed : A.Seed) (ξ : (j : ℕ) → o.Seed j) (k : ℕ) :
    let q := X.joint s R
    let p := coordinates X s R K b
    BrightnessScaledTwoTap.Fitted q X.x (execute o A (fun _ => k) seed ξ) ↔
      ∃ j ≤ k, fits p.rows (iterate p (η*(Real.sqrt R * gain s)^2) j) := by
  classical
  let q := X.joint s R
  let p := coordinates X s R K b
  let rate := η*(Real.sqrt R * gain s)^2
  let w := fun j => physical X s R (iterate p rate j)
  let oracle := BrightnessScaledTwoTap.answer q X.x
  let step := fun a => A.update a (oracle (A.query a).2)
  let next := fun θ : Space X.d => (θ.1,θ.2 + η • (oracle θ).descent.2)
  obtain ⟨point,hi,hq,hu,hout⟩ := hA
  have hstep (z : A.State) : point (step z) =
      if BrightnessScaledTwoTap.Fitted q X.x (point z) then point z else next (point z) := by
    dsimp only [step]
    rw [hu,hq]
    simp only [update,oracle,BrightnessScaledTwoTap.answer,decide_eq_true_eq]
    rfl
  have hstart : point (A.initial seed) = w 0 :=
    (hi seed).trans (physical_start X s hg hR K b).symm
  change BrightnessScaledTwoTap.Fitted q X.x (execute o A (fun _ => k) seed ξ) ↔ _
  rw [execute_eq_of_answer_eq o oracle (fun t v => ho t (0,v)) A k seed ξ, execute_iterate, hout]
  change BrightnessScaledTwoTap.Fitted q X.x (point (step^[k] (A.initial seed))) ↔ _
  rw [execution_hits next _ point step (A.initial seed) w hstart
    (physical_step X s hg hR K b η) hstep]
  exact exists_congr fun j => and_congr_right fun _ => fits_iff X s hg hR K b rate j

lemma fails (p : Params) (hp : spec.valid p)
    (A : Algorithm (Space p.X.d) (BrightnessScaledTwoTap.Reply p.X.d) (Space p.X.d))
    (hA : frozen (p.X.joint p.s p.R) A)
    (o : Oracle (Space p.X.d) (BrightnessScaledTwoTap.Reply p.X.d))
    (ho : ∀ t q ξ, o.answer t q ξ = BrightnessScaledTwoTap.answer (p.X.joint p.s p.R) p.X.x q.2)
    (k : ℕ) (hk : k ≤ window p.a p.R) (seed : A.Seed) (ξ : (j : ℕ) → o.Seed j) :
    ¬ BrightnessScaledTwoTap.Fitted (p.X.joint p.s p.R) p.X.x
      (execute o A (fun _ => k) seed ξ) := by
  obtain ⟨_,hg,_,hr,hfast,hslow⟩ := hp
  obtain ⟨η,hη,hA⟩ := hA
  intro he
  obtain ⟨j,hj,hfit⟩ := (execution_iff p.X p.s hg hr.positiveScale
    (window p.a p.R) p.debt η A hA o ho seed ξ k).mp he
  let r := p.normalized
  have hj' : (j : ℝ) ≤ r.window := Nat.cast_le.mpr (hj.trans hk)
  have hprice := (BrightnessRotationRawDynamics.scale_prices r hr (le_refl _)).1.le
  exact BrightnessRotationRawDynamics.all_steps_fail r hr (mul_pos hη
    (sq_pos_of_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hr.positiveScale).ne' hg))) j (hj.trans hk)
    ((mul_le_mul_of_nonneg_right hj' (sq_nonneg _)).trans hfast)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj' hprice) (sq_nonneg _)).trans hslow)
    hfit

end LongTails.Proofs.FrozenLogitExecution
