import LongTails.Proofs.SeparableLogisticRelayGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace LongTails.Proofs.SeparableLogisticLogTransport

open SeparableLogisticGraphFlux

lemma logSquared {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log a-Real.log b)^2 ≤ (a-b)^2/(a*b) := by
  let t := (Real.log a - Real.log b) / 2
  have double : 2*t = Real.log a - Real.log b := by dsimp [t]; ring
  have chord : t^2 ≤ (Real.sinh t)^2 := by
    apply sq_le_sq.mpr
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg t)
  calc
    (Real.log a - Real.log b)^2 = 4*t^2 := by rw [← double]; ring
    _ ≤ 4*(Real.sinh t)^2 := by linarith only [chord]
    _ = 2*Real.cosh (2*t)-2 := by rw [Real.cosh_two_mul, Real.cosh_sq]; ring
    _ = (a-b)^2/(a*b) := by
      rw [double, Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub,
        Real.exp_log ha, Real.exp_log hb]
      field_simp
      ring

variable {ι : Type*} [Fintype ι]

lemma logEnergy (A : ι → ι → ℝ) (π u : ι → ℝ) (s : ℝ)
    (hpos : ∀ i,0 < u i) (hA : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i)
    (hπ : ∑ i,π i=1) (hsuper : ∀ i,0 ≤ current A u i+s*π i*u i) :
    energy A (fun i => Real.log (u i)) ≤ 2*s := by
  let v := fun i => -(u i)⁻¹
  have edge (i j) : A i j*(Real.log (u i)-Real.log (u j))^2 ≤
      A i j*(u i-u j)*(v i-v j) := by
    apply (mul_le_mul_of_nonneg_left (logSquared (hpos i) (hpos j)) (hA i j)).trans_eq
    dsimp only [v]; field_simp [(hpos i).ne',(hpos j).ne']; ring
  have row (i) : v i*current A u i ≤ s*π i := by
    change -((u i)⁻¹)*current A u i ≤ _
    rw [neg_mul,← mul_neg,inv_mul_eq_div]
    exact (div_le_iff₀ (hpos i)).mpr (by linarith only [hsuper i])
  calc
    energy A (fun i => Real.log (u i)) ≤ ∑ i,∑ j,A i j*(u i-u j)*(v i-v j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => edge i j
    _ = _ := pairing A hsym u v
    _ ≤ 2*∑ i,s*π i := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => row i) (by norm_num)
    _ = 2*s := by rw [← Finset.mul_sum,hπ,mul_one]

lemma compare (A : ι → ι → ℝ) (π u : ι → ℝ) {s R X : ℝ}
    (hpos : ∀ i,0 < u i) (hA : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i)
    (hπ : ∑ i,π i=1) (hsuper : ∀ i,0 ≤ current A u i+s*π i*u i)
    (hpath : ∀ v : ι → ℝ,∀ i j,(v i-v j)^2 ≤ R*energy A v) (hR : 0 ≤ R)
    (hX : 0 ≤ X) (hs : 2*s*R ≤ X^2) (i j : ι) :
    u i ≤ Real.exp X*u j := by
  have hh : Real.log (u i)-Real.log (u j) ≤ X := by
    apply le_of_sq_le_sq _ hX
    calc
      _ ≤ R*energy A (fun a => Real.log (u a)) := hpath _ i j
      _ ≤ R*(2*s) := mul_le_mul_of_nonneg_left (logEnergy A π u s hpos hA hsym hπ hsuper) hR
      _ ≤ X^2 := by rwa [mul_comm]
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
