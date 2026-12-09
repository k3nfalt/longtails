import LongTails.Proofs.SeparableLogisticRelayGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace LongTails.Proofs.SeparableLogisticLogTransport

open SeparableLogisticGraphFlux

private lemma logChord {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : b ≤ a) :
    (Real.log a-Real.log b)^2 ≤ (a-b)^2/(a*b) := by
  let t := (Real.log a-Real.log b)/2
  have ht : 0 ≤ t := by dsimp only [t]; linarith only [Real.log_le_log hb hab]
  have h := Real.self_le_sinh_iff.mpr ht
  rw [Real.sinh_eq] at h
  have hsq := sq_le_sq₀ (by linarith only [ht] : 0 ≤ 2*t)
    (by linarith only [ht,h] : 0 ≤ Real.exp t-Real.exp (-t))
  have hs := hsq.mpr (by linarith only [h])
  have he : Real.exp t^2=a/b := by
    rw [sq,← Real.exp_add,show t+t=Real.log a-Real.log b by dsimp only [t]; ring,
      Real.exp_sub,Real.exp_log ha,Real.exp_log hb]
  have hf : Real.exp (-t)^2=b/a := by
    rw [Real.exp_neg,inv_pow,he,inv_div]
  have hx : Real.exp t*Real.exp (-t)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hdiff : (Real.exp t-Real.exp (-t))^2=(a-b)^2/(a*b) := by
    rw [sub_sq,show 2*Real.exp t*Real.exp (-t)=2*(Real.exp t*Real.exp (-t)) by ring,hx,he,hf]
    field_simp; ring
  rwa [hdiff,show 2*t=Real.log a-Real.log b by dsimp only [t]; ring] at hs

lemma logSquared {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log a-Real.log b)^2 ≤ (a-b)^2/(a*b) := by
  rcases le_total b a with h|h
  · exact logChord ha hb h
  · simpa only [sub_sq_comm (Real.log b) (Real.log a),sub_sq_comm b a,mul_comm b a] using logChord hb ha h

variable {ι : Type*} [Fintype ι]

lemma logEnergy (A : ι → ι → ℝ) (π u : ι → ℝ) (s : ℝ)
    (hpos : ∀ i,0 < u i) (hA : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i)
    (hπ : ∑ i,π i=1) (hsuper : ∀ i,0 ≤ current A u i+s*π i*u i) :
    energy A (fun i => Real.log (u i)) ≤ 2*s := by
  let f := fun i j => A i j*(u j-u i)/u i
  have pair (i j) : A i j*(Real.log (u i)-Real.log (u j))^2 ≤ f i j+f j i := by
    apply (mul_le_mul_of_nonneg_left (logSquared (hpos i) (hpos j)) (hA i j)).trans_eq
    dsimp only [f]; rw [← hsym i j]; field_simp [(hpos i).ne',(hpos j).ne']; ring
  have row (i) : ∑ j,f i j ≤ s*π i := by
    apply (le_of_mul_le_mul_right (a := u i) _ (hpos i))
    rw [Finset.sum_mul]
    have hf (j) : f i j*u i= -(A i j*(u i-u j)) := by
      dsimp only [f]; rw [div_mul_cancel₀ _ (hpos i).ne']; ring
    simp_rw [hf,Finset.sum_neg_distrib]
    linarith only [hsuper i,show current A u i=∑ j,A i j*(u i-u j) from rfl]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [← Finset.mul_sum,hπ,mul_one] at total
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => pair i j))
  simp_rw [Finset.sum_add_distrib] at he
  have hx : (∑ i,∑ j,f i j) = ∑ i,∑ j,f j i := Finset.sum_comm
  change (∑ i,∑ j,A i j*(Real.log (u i)-Real.log (u j))^2) ≤ _
  linarith only [he,hx,total]

lemma compare (A : ι → ι → ℝ) (π u : ι → ℝ) {s R X : ℝ}
    (hpos : ∀ i,0 < u i) (hA : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i)
    (hπ : ∑ i,π i=1) (hsuper : ∀ i,0 ≤ current A u i+s*π i*u i)
    (hpath : ∀ v : ι → ℝ,∀ i j,(v i-v j)^2 ≤ R*energy A v) (hR : 0 ≤ R)
    (hX : 0 ≤ X) (hs : 2*s*R ≤ X^2) (i j : ι) :
    u i ≤ Real.exp X*u j := by
  have he := mul_le_mul_of_nonneg_left (logEnergy A π u s hpos hA hsym hπ hsuper) hR
  have hb := hpath (fun a => Real.log (u a)) i j
  have hh : Real.log (u i)-Real.log (u j) ≤ X := by
    change (Real.log (u i)-Real.log (u j))^2 ≤ _ at hb
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hX).mp (by rw [sq_abs]; linarith only [hb,he,hs,mul_comm R (2*s)]))
  have H := Real.exp_le_exp.mpr (show Real.log (u i) ≤ X+Real.log (u j) by linarith only [hh])
  rwa [Real.exp_add,Real.exp_log (hpos i),Real.exp_log (hpos j)] at H

end LongTails.Proofs.SeparableLogisticLogTransport

namespace LongTails.Proofs.SeparableLogisticLogTransport

variable {ι : Type*} [Fintype ι]

lemma masses (π Q : ι → ℝ) {E u N : ℝ} (hE : 1 ≤ E) (hu : 0 ≤ u)
    (hπ : ∀ i,0 < π i) (hsum : ∑ i,π i=1) (hN : ∑ i,Q i=N)
    (hsmall : E*u ≤ N/2)
    (hcomp : ∀ i j,Q i/π i+u ≤ E*(Q j/π j+u)) (i : ι) :
    π i*N/(2*E) ≤ Q i ∧ Q i ≤ 2*π i*(E*N) := by
  have hEp : 0 < E := by linarith
  have havg : (∑ j,π j*(Q j/π j+u))=N+u := by
    have cancel (j : ι) : π j*(Q j/π j)=Q j := by rw [mul_comm,div_mul_cancel₀ _ (hπ j).ne']
    simp_rw [mul_add,cancel]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hsum,hN,one_mul]
  have hlow := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hcomp j i) (hπ j).le
  rw [havg,← Finset.sum_mul,hsum,one_mul] at hlow
  have hhi := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hcomp i j) (hπ j).le
  simp_rw [show ∀ j,π j*(E*(Q j/π j+u))=E*(π j*(Q j/π j+u)) by intro j; ring] at hhi
  rw [← Finset.mul_sum,havg,← Finset.sum_mul,hsum,one_mul] at hhi
  have hN' : 0 ≤ N := by linarith only [hsmall,mul_nonneg hEp.le hu]
  have hN'' : N ≤ E*N := le_mul_of_one_le_left hN' hE
  have h₁ : N/2 ≤ E*(Q i/π i) := by linarith only [hlow,hsmall,hu,mul_add E (Q i/π i) u]
  have h₂ : Q i/π i ≤ 2*(E*N) := by linarith only [hhi,hsmall,hu,hN'',mul_add E N u,hN']
  have h₃ := mul_le_mul_of_nonneg_right h₁ (hπ i).le
  have h₄ := mul_le_mul_of_nonneg_right h₂ (hπ i).le
  rw [mul_assoc,div_mul_cancel₀ _ (hπ i).ne'] at h₃
  rw [div_mul_cancel₀ _ (hπ i).ne'] at h₄
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [h₃,show N/2*π i=π i*N/2 by ring,show Q i*(2*E)=2*(E*Q i) by ring]
  · linarith only [h₄,show 2*(E*N)*π i=2*π i*(E*N) by ring]

end LongTails.Proofs.SeparableLogisticLogTransport
