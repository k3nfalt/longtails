import LongTails.Proofs.SeparableLogisticTwoTypes

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticPlane
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticFiring
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticTwoTypeHorizon

def rareFails (p : Params) (k T : ℕ) (g b s B : ℝ) : Prop :=
  let c := g^2-b*s
  let d := g^2+s^2
  let Z := B*(k*c+d)/2
  let q := LongTails.Proofs.SeparableLogisticTwoTypes.coeff B (B*(k+c)/2) Z c d k
  ∀ t < T, (p.n : ℝ)*p.ε < Real.log (1+Real.exp (-(Z+c*(q t).1+d*(q t).2)))

def hardPair (p : Params) (k T : ℕ) (g B : ℝ) : Prop :=
  ∃ b s : ℝ, 0 < b ∧ 0 < s ∧ s ≤ b ∧ g^2+b^2=1 ∧ g^2-b*s≤0 ∧ rareFails p k T g b s B

lemma rawFailure {p : Params} {k : ℕ} (index : (Fin k ⊕ Unit) ≃ Fin p.n)
    (e : Fin 2 ↪ Fin p.n) {g b s B ρ : ℝ} (hunit : g^2+b^2=1)
    (hR : 0<ρ) (he : p.ε < Real.log 2) (T : ℕ) (hscore : rareFails p k T g b s B) :
    let D := two index e g b s ρ
    ∀ j ≤ T, p.ε < loss D ((step D (B*(p.n : ℝ)/ρ^2))^[j] 0) := by
  intro D j hj
  let y := plane e g b
  let z := plane e g (-s)
  let c := g^2-b*s
  let d := g^2+s^2
  cases j with
    | zero => simpa only [Function.iterate_zero_apply,loss_zero] using he
    | succ t =>
      let x := normalized index (fun _ => y) z
      let w := LongTails.Proofs.SeparableLogisticSimplexPath.path (fun _ : Fin k => y) z B t
      have hx : ∀ i,signed D i=ρ • x i := signed_row index _ _ _
      rw [path_scaled D x hR.ne' hx,show x=normalized index (fun _ => y) z from rfl,normalized_path]
      change p.ε < loss D ((B/ρ) • w)
      have hh : Real.log (1+Real.exp (-⟪(B/ρ) • w,signed D (index (.inr ()))⟫))/(p.n : ℝ)
          ≤ loss D ((B/ρ) • w) := by
        unfold loss
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.single_le_sum (f := fun i => Real.log (1+Real.exp (-⟪(B/ρ) • w,signed D i⟫)))
          (fun i _ => Real.log_nonneg (by linarith [Real.exp_pos (-⟪(B/ρ) • w,signed D i⟫)]))
          (Finset.mem_univ _)
      rw [score_scaled D x hR.ne' hx] at hh
      change Real.log (1+Real.exp (-(B*⟪w,normalized index (fun _ => y) z (index (.inr ()))⟫)))/_ ≤ _ at hh
      simp only [normalized,Equiv.symm_apply_apply,Sum.elim_inr] at hh
      have hyy : ⟪y,y⟫=1 := by dsimp only [y]; rw [inner_plane]; nlinarith only [hunit]
      have hyz : ⟪y,z⟫=c := by dsimp only [y,z,c]; rw [inner_plane]; ring
      have hzz : ⟪z,z⟫=d := by dsimp only [z,d]; rw [inner_plane]; ring
      have hpath := (LongTails.Proofs.SeparableLogisticTwoTypes.scores (k := k) y z (B := B) hyy hyz hzz t).2
      change B*⟪w,z⟫=_ at hpath
      rw [hpath] at hh
      apply lt_of_lt_of_le _ hh
      rw [lt_div_iff₀ (by exact_mod_cast p.n.pos : (0:ℝ)<p.n),mul_comm p.ε]
      exact hscore t (by omega)


lemma of_term {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ))
    {g b s B : ℝ} (hg : 0 < g) (hb : 0 < b) (hs : 0 < s) (hs' : s ≤ b)
    (hunit : g^2+b^2=1) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (he : p.ε < Real.log 2) (T : ℕ)
    (hscore : let c := g^2-b*s
              let d := g^2+s^2
              let Z := B*(k*c+d)/2
              let q := LongTails.Proofs.SeparableLogisticTwoTypes.coeff B (B*(k+c)/2) Z c d k
              ∀ t < T, (p.n : ℝ)*p.ε < Real.log (1+Real.exp (-(Z+c*(q t).1+d*(q t).2)))) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  classical
  let index : (Fin k ⊕ Unit) ≃ Fin p.n := Fintype.equivOfCardEq (by simp; omega)
  let e : Fin 2 ↪ Fin p.n := Fin.castLEEmb (by omega)
  let D := two index e g b s p.R
  obtain ⟨hmg,hr⟩ := exact_params index e hk hg hb hs hs' hunit hR
  refine ⟨⟨D,hmg.trans hγ,hr⟩,fun j hj => ?_⟩
  have raw := rawFailure (p:=p) index e hunit hR he T hscore
  change p.ε < loss D ((stoppedStep D _)^[j] 0)
  rw [stopped_of_miss D _ j (fun t h => raw t (h.le.trans hj))]
  exact raw j hj

lemma realizePair {p : Params} {k T : ℕ} {g B : ℝ} (hk : 0 < k)
    (hn : k+1=(p.n : ℕ)) (hg : 0<g) (hR : 0<p.R) (hγ : p.R*g=p.γ) (he : p.ε<Real.log 2)
    (pair : hardPair p k T g B) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  obtain ⟨b,s,hb,hs,sb,unit,_,risk⟩ := pair
  exact of_term hk hn hg hb hs sb unit hR hγ he T risk

end LongTails.Proofs.SeparableLogisticTwoTypeHorizon
