import LongTails.Proofs.SeparableLogisticUniformExecution
import LongTails.Proofs.SeparableLogisticAccuracyRange
import LongTails.Proofs.SeparableLogisticInstances

namespace LongTails.Proofs.SeparableLogisticCombinedUpper

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticUniformRates
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTuning
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticAccuracyRange
open scoped RealInnerProductSpace

lemma at_least_two {p : Params} (D : Instance p) (hR : 0 < p.R) (hna : ¬ p.R^2 ≤ 2*p.γ^2) :
    2 ≤ (p.n:ℕ) := by
  by_contra! hn
  have h (i : Fin p.n) : i=0 := by
    apply Fin.ext; rw [Fin.val_zero]; have := i.isLt; omega
  let y := signed D.val 0
  have he := radius_of_witness D.val (R:=‖D.val.x 0‖)
    (fun i => by rw [h i]) 0 le_rfl
  have hnorm : ‖y‖=p.R := by
    have haux : ‖y‖=‖D.val.x 0‖ := by dsimp [y,signed]; split <;> simp
    exact haux.trans (he.symm.trans D.property.2)
  let u := p.R⁻¹ • y
  have hu : ‖u‖=1 := by
    dsimp only [u]; rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),hnorm,inv_mul_cancel₀ hR.ne']
  have hsep (i : Fin p.n) : p.R ≤ ⟪u,signed D.val i⟫ := by
    rw [h i]; change p.R ≤ ⟪p.R⁻¹ • y,y⟫
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hnorm]; field_simp; norm_num
  have hmg := margin_of_barycenter D.val u (fun _ : Unit => 0) (fun _ => 1) hR.le hu
    hsep (by norm_num) (by simp) (by simp [u,smul_smul,hR.ne',y])
  have hh := hmg.symm.trans D.property.1
  exact hna (by rw [hh]; nlinarith only [sq_nonneg p.γ])

lemma general {p : Params} (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε)
    (he : p.ε < Real.log 2) (hna : ¬ p.R^2 ≤ 2*p.γ^2)
    (hcoarse : ¬ Real.log 2-p.ε ≤ 1/32) (hangle : ¬7*p.R ≤ 10*p.γ) :
    loss D.val ((stoppedStep D.val (rate p))^[generalCount p] 0) ≤ p.ε := by
  have ha := accuracy D hε hγ
  dsimp only at ha
  rw [ite_eq_right (not_le.mpr he),ite_eq_right hna,ite_eq_right hcoarse,ite_eq_right hangle] at ha
  apply stopped_later D.val (rate p) _ ha
  have hsq : 1 ≤ (p.R/p.γ)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos hγ)]; nlinarith only [lt_of_not_ge hna,sq_nonneg p.γ]
  have h := profile_budget (H:=1/Real.sqrt p.ε) (ε:=p.ε) hsq
    (show 1 ≤ (p.n:ℝ) by exact_mod_cast p.n.pos)
    (count (p.γ/(2*p.R)) (min (1/2) ((p.n:ℝ)*p.ε/2)) p.n p.n)
  dsimp only at h
  apply h.trans
  exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))

lemma three_budget {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ) (hε : 0 < p.ε)
    (he : p.ε < Real.log 2) (hna : ¬ p.R^2 ≤ 2*p.γ^2) (hcoarse : ¬ Real.log 2-p.ε ≤ 1/32)
    (hangle : ¬ 7*p.R ≤ 10*p.γ) (hg : 3-1/(512*(p.n:ℝ)) ≤ 9*(p.γ/p.R)^2) :
    let n := (p.n:ℝ)
    let D₀ := Real.log (2/p.ε)/p.ε
    let η := if n ≤ D₀ then threeRate p else rate p
    0 < η ∧ loss D.val ((stoppedStep D.val η)^[⌈10000*min n D₀⌉₊+3] 0) ≤ p.ε := by
  let n := (p.n:ℝ)
  let d := Real.log (2/p.ε)/p.ε
  have hn : 1 ≤ n := by dsimp only [n]; exact_mod_cast p.n.pos
  dsimp only; split
  next h =>
    obtain ⟨hη,hit⟩ := SeparableLogisticUniformExecution.three_stopped D hR hγ hε hg
    refine ⟨hη,stopped_later _ _ ?_ hit⟩
    rw [min_eq_left h]
    apply Nat.add_le_add_right
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (by push_cast; nlinarith only [hn] : ((4096*(p.n:ℕ):ℕ):ℝ) ≤ 10000*(p.n:ℝ)).trans (Nat.le_ceil _)
  next h =>
    have hlim : (p.R/p.γ)^2 ≤ 4 := by
      have hsmall : 1/(512*n) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hbound : 1/4 ≤ (p.γ/p.R)^2 := by linarith only [hg,hsmall]
      rw [div_pow,le_div_iff₀ (sq_pos_of_pos hR)] at hbound
      rw [div_pow,div_le_iff₀ (sq_pos_of_pos hγ)]
      nlinarith only [hbound]
    refine ⟨positive_rate D hε hγ,stopped_later _ _ ?_ (general D hγ hε he hna hcoarse hangle)⟩
    rw [min_eq_right (le_of_not_ge h)]
    unfold generalCount
    apply (min_le_left _ _).trans
    apply (Nat.ceil_mono _).trans (Nat.le_add_right _ _)
    have hd : 0 ≤ d := div_nonneg (Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith [Real.log_two_lt_d9]))) hε.le
    apply (mul_le_mul_of_nonneg_left (min_le_right _ d) (by positivity)).trans
    nlinarith only [mul_le_mul_of_nonneg_right hlim hd,hd]

end LongTails.Proofs.SeparableLogisticCombinedUpper
