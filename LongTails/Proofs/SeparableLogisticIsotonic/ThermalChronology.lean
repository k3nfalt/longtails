import LongTails.Proofs.SeparableLogisticIsotonic.ThermalWarp
import LongTails.Proofs.SeparableLogisticIsotonic.ThermalRelative

namespace LogisticRenewal.Thermal
noncomputable section
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma pair (w : ℕ→E) (u : ℕ→ℝ) {j : ℕ} {a : ℝ} (ap : 0<a) (uz : u 0=0)
    (inc : Monotone u)
    (proj : ∀ s<j,u s<u (s+1) →
      ⟪w j-w s,w (j+1)-w j⟫ ≤ a*Real.log ((2/a)/u (s+1))) :
    ⟪∑ i∈Finset.range j,u (i+1) • (w (i+1)-w i),w (j+1)-w j⟫
      ≤ a*u j*(1+Real.log ((2/a)/u j)) := by
  let d:=w (j+1)-w j
  have h : ∀ s≤j,⟪∑ i∈Finset.range s,u (i+1) • (w (i+1)-w i),d⟫ + u s*⟪w j-w s,d⟫
      ≤a*u s*(1+Real.log ((2/a)/u s)) := by
    intro s
    induction s with
    | zero => simp [uz]
    | succ s ih =>
      intro sj
      have h0:=ih (Nat.le_of_succ_le sj)
      rw [Finset.sum_range_succ,inner_add_left,real_inner_smul_left]
      have ident : ⟪w (s+1)-w s,d⟫+⟪w j-w (s+1),d⟫=⟪w j-w s,d⟫ := by simp only [inner_sub_left];ring
      have nn : 0≤u s := by simpa [uz] using inc (Nat.zero_le s)
      rcases eq_or_lt_of_le (inc (Nat.le_succ s)) with eq|lt
      · rw [←eq];nlinarith only [h0,congrArg (fun z:ℝ=>u s*z) ident]
      · have p:=proj s sj lt
        have fee:=ceiling nn (nn.trans_lt lt) (div_pos (by norm_num : 0<(2:ℝ)) ap) lt.le
        change ⟪w j-w s,d⟫≤_ at p
        have b:=mul_le_mul_of_nonneg_left p (sub_nonneg.mpr lt.le)
        have e:=mul_le_mul_of_nonneg_left fee ap.le
        nlinarith only [h0,b,e,congrArg (fun z:ℝ=>u (s+1)*z) ident]
  simpa [d] using h j le_rfl

lemma next_pair (w : ℕ→E) (u : ℕ→ℝ) {j : ℕ} {a : ℝ} (ap : 0<a) (uz : u 0=0)
    (inc : Monotone u)
    (proj : ∀ s≤j,u s<u (s+1) →
      ⟪w j-w s,w (j+1)-w j⟫ ≤ a*Real.log ((2/a)/u (s+1))) :
    ⟪∑ i∈Finset.range j,u (i+1) • (w (i+1)-w i),w (j+1)-w j⟫
      ≤ a*u (j+1)*(1+Real.log ((2/a)/u (j+1))) := by
  have p:=pair w u ap uz inc (fun s sj=>proj s sj.le)
  rcases eq_or_lt_of_le (inc (Nat.le_succ j)) with h|h
  · rwa [←h]
  · have z:=proj j le_rfl h
    simp only [sub_self,inner_zero_left] at z
    have nn : 0≤u j:=by simpa [uz] using inc (Nat.zero_le j)
    have fee:=ceiling nn (nn.trans_lt h) (div_pos (by norm_num : 0<(2:ℝ)) ap) h.le
    have price:=mul_le_mul_of_nonneg_left fee ap.le
    have profit:=mul_nonneg (sub_nonneg.mpr h.le) z
    nlinarith only [p,price,profit]

lemma energy (w : ℕ→E) (u a : ℕ→ℝ) (N : ℕ) (ap : ∀ j,0<a j)
    (move : ∀ j,‖w (j+1)-w j‖≤a j) (uz : u 0=0) (inc : Monotone u)
    (proj : ∀ j<N,∀ s≤j,u s<u (s+1) →
      ⟪w j-w s,w (j+1)-w j⟫ ≤ a j*Real.log ((2/a j)/u (s+1))) :
    ‖∑ i∈Finset.range N,u (i+1) • (w (i+1)-w i)‖^2 ≤
      ∑ i∈Finset.range N,u (i+1)^2*(a i^2+2*a i*(1+Real.log ((2/a i)/u (i+1)))) := by
  induction N with
  | zero => simp
  | succ j ih =>
    have p:=next_pair w u (ap j) uz inc (proj j (Nat.lt_succ_self j))
    have h:=ih (fun i hi=>proj i (Nat.lt_succ_of_lt hi))
    have nn : 0≤u (j+1):=by simpa [uz] using inc (Nat.zero_le (j+1))
    rw [Finset.sum_range_succ,Finset.sum_range_succ,norm_add_sq_real,real_inner_smul_right,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg nn]
    have sq:=sq_le_sq' (by linarith only [norm_nonneg (w (j+1)-w j),ap j]) (move j)
    nlinarith only [h,mul_le_mul_of_nonneg_left p nn,mul_le_mul_of_nonneg_left sq (sq_nonneg (u (j+1)))]
end
end LogisticRenewal.Thermal
