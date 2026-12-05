import LongTails.Proofs.SeparableLogisticIsotonic.ThermalChronology
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Information LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι]

theorem actual (x : ι→E) (unit : ∀ i, ‖x i‖≤1) (z : E) (margin : ∀ i,1≤⟪z,x i⟫)
    {B : ℝ} (bp : 0<B) (N : ℕ) (u : ℕ→ℝ) (uz : u 0=0) (inc : Monotone u)
    (cal : ∀ i<N,u i<u (i+1)→B*O x B i*u (i+1)≤2) :
    (∑ i∈Finset.range N, (2*u (i+1)*(B*m x B i)-
      u (i+1)^2*((B*m x B i)^2+2*(B*m x B i)*(1+Real.log ((2/(B*m x B i))/u (i+1))))))
    ≤‖z‖^2 := by
  let w:=fun i=>B • point x B i
  let a:=fun i=>B*m x B i
  have ap i : 0<a i:=mul_pos bp (mp x B i)
  have step i : w (i+1)-w i=B • jump (point x B) i:=by simp only [w,jump,smul_sub]
  have mv i : ‖w (i+1)-w i‖≤a i:=by
    rw [step,norm_smul,Real.norm_eq_abs,abs_of_pos bp]
    exact mul_le_mul_of_nonneg_left (jump_bound x B i unit) bp.le
  have proj j (jn : j<N) s (sj : s≤j) (lt : u s<u (s+1)) :
      ⟪w j-w s,w (j+1)-w j⟫≤a j*Real.log ((2/a j)/u (s+1)) := by
    have up : 0<u (s+1):=lt_of_le_of_lt (by simpa [uz] using inc (Nat.zero_le s)) lt
    have o:=cal s (sj.trans_lt jn) lt
    have cut : O x B s/m x B j≤(2/a j)/u (s+1):=by
      apply (le_div_iff₀ up).mpr
      apply (le_div_iff₀ (ap j)).mpr
      dsimp only [a];convert o using 1 ; field_simp [(mp x B j).ne']
    have raw:=relative x B s j
    have rhs:=mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (op x B s) (mp x B j)) cut) (mp x B j).le
    rw [step,show w j-w s=B • (point x B j-point x B s) by simp [w,smul_sub],
      real_inner_smul_left,real_inner_smul_right]
    dsimp only [a]
    nlinarith only [mul_le_mul_of_nonneg_left (raw.trans rhs) bp.le]
  have en:=energy w u a N ap mv uz inc proj
  let v:=∑ i∈Finset.range N,u (i+1) • (w (i+1)-w i)
  have bound i : a i≤⟪z,w (i+1)-w i⟫:=by
    rw [step,real_inner_smul_right,jump_sum,inner_sum]
    apply mul_le_mul_of_nonneg_left _ bp.le
    apply Finset.sum_le_sum;intro k _
    rw [real_inner_smul_right]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (margin k) (show 0≤weight x B i k from Real.sigmoid_nonneg _)
  have len : (∑ i∈Finset.range N,u (i+1)*a i)≤⟪z,v⟫:=by
    dsimp only [v];rw [inner_sum];apply Finset.sum_le_sum;intro i _
    rw [real_inner_smul_right];apply mul_le_mul_of_nonneg_left (bound i)
    simpa [uz] using inc (Nat.zero_le (i+1))
  have e:=sq_nonneg ‖z-v‖
  rw [norm_sub_sq_real] at e
  change ‖v‖^2≤_ at en
  change (∑ i∈Finset.range N,(2*u (i+1)*a i-u (i+1)^2*(a i^2+2*a i*(1+Real.log ((2/a i)/u (i+1))))))≤_
  simp_rw [show ∀ i,2*u (i+1)*a i=2*(u (i+1)*a i) by intro i;ring]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  linarith

end
end LogisticRenewal.Thermal
