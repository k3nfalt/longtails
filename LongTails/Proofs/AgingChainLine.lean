import LongTails.Proofs.AgingChainModes

open scoped BigOperators Topology

namespace LongTails.Proofs.AgingChainLine

open LongTails.Proofs.AgingChainProfiles LongTails.Proofs.AgingChainModes

def line (y v : ℕ → ℝ) (t : ℝ) : ℕ → ℝ := fun i => y i + t * v i

lemma line_hasDerivAt (y v : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (fun s => line y v s i) (v i) t := by
  have h := ((hasDerivAt_id t).mul_const (v i)).const_add (y i)
  simpa [line] using h

lemma line_zero (y v : ℕ → ℝ) : line y v 0 = y := by
  funext i; simp [line]

noncomputable def dcost (y v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, dtau (y i) (k - i) * v i

noncomputable def ddcost (y v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, ddtau (y i) (k - i) * v i ^ 2

noncomputable def dgq (y v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < 2 then 0 else dgate (y (k - 2)) * v (k - 2)

noncomputable def ddgq (y v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < 2 then 0 else ddgate (y (k - 2)) * v (k - 2) ^ 2

noncomputable def da (y v : ℕ → ℝ) (k : ℕ) : ℝ :=
  (dgq y v k - gq y k * dcost y v k) * Em y k

noncomputable def dda (y v : ℕ → ℝ) (k : ℕ) : ℝ :=
  (ddgq y v k - 2 * dgq y v k * dcost y v k +
    gq y k * (dcost y v k ^ 2 - ddcost y v k)) * Em y k

noncomputable def dZ (N : ℕ) (y v : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range (N + 1), da y v k

noncomputable def ddZ (N : ℕ) (y v : ℕ → ℝ) : ℝ := ∑ k ∈ Finset.range (N + 1), dda y v k

noncomputable def soft (N : ℕ) (y : ℕ → ℝ) : ℝ := -(8 * Real.log (Zs N y))

noncomputable def dsoft (N : ℕ) (y v : ℕ → ℝ) : ℝ := -(8 * (dZ N y v / Zs N y))

noncomputable def ddsoft (N : ℕ) (y v : ℕ → ℝ) : ℝ :=
  -(8 * (ddZ N y v / Zs N y - (dZ N y v / Zs N y) ^ 2))

lemma cost_line (y v : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => cost (line y v s) k) (dcost (line y v t) v k) t := by
  unfold cost dcost
  apply HasDerivAt.fun_sum
  intro i _
  have h := (tau_hasDerivAt (line y v t i) (k - i)).comp t (line_hasDerivAt y v i t)
  exact h

lemma dcost_line (y v : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => dcost (line y v s) v k) (ddcost (line y v t) v k) t := by
  unfold dcost ddcost
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((dtau_hasDerivAt (line y v t i) (k - i)).comp t (line_hasDerivAt y v i t)).mul_const
    (v i)
  refine h.congr_deriv ?_
  ring

lemma Em_line (y v : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => Em (line y v s) k) (-(dcost (line y v t) v k) * Em (line y v t) k) t := by
  have h := ((cost_line y v k t).const_sub ((k : ℝ) / 8)).exp
  unfold Em
  refine h.congr_deriv ?_
  ring

lemma gq_line (y v : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => gq (line y v s) k) (dgq (line y v t) v k) t := by
  unfold gq dgq
  by_cases hk : k < 2
  · simp only [ifPos hk]
    exact hasDerivAt_const t 1
  · simp only [ifNeg hk]
    have h := (gate_hasDerivAt (line y v t (k - 2))).comp t (line_hasDerivAt y v (k - 2) t)
    exact h

lemma dgq_line (y v : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => dgq (line y v s) v k) (ddgq (line y v t) v k) t := by
  unfold dgq ddgq
  by_cases hk : k < 2
  · simp only [ifPos hk]
    exact hasDerivAt_const t 0
  · simp only [ifNeg hk]
    have h := ((dgate_hasDerivAt (line y v t (k - 2))).comp t
      (line_hasDerivAt y v (k - 2) t)).mul_const (v (k - 2))
    refine h.congr_deriv ?_
    ring

lemma am_line (y v : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => am (line y v s) k) (da (line y v t) v k) t := by
  have h := (gq_line y v k t).mul (Em_line y v k t)
  unfold am da
  refine h.congr_deriv ?_
  ring

lemma da_line (y v : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => da (line y v s) v k) (dda (line y v t) v k) t := by
  have h1 := (dgq_line y v k t).sub ((gq_line y v k t).mul (dcost_line y v k t))
  have h := h1.mul (Em_line y v k t)
  unfold da dda
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

lemma Zs_line (N : ℕ) (y v : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => Zs N (line y v s)) (dZ N (line y v t) v) t := by
  unfold Zs dZ
  apply HasDerivAt.fun_sum
  intro k _
  exact am_line y v k t

lemma dZ_line (N : ℕ) (y v : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => dZ N (line y v s) v) (ddZ N (line y v t) v) t := by
  unfold dZ ddZ
  apply HasDerivAt.fun_sum
  intro k _
  exact da_line y v k t

lemma soft_line (N : ℕ) (y v : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => soft N (line y v s)) (dsoft N (line y v t) v) t := by
  have hZ := Zs_pos N (line y v t)
  have h := (((Zs_line N y v t).log hZ.ne').const_mul 8).neg
  unfold soft dsoft
  exact h

lemma dsoft_line (N : ℕ) (y v : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => dsoft N (line y v s) v) (ddsoft N (line y v t) v) t := by
  have hZ := Zs_pos N (line y v t)
  have h := ((((dZ_line N y v t).div (Zs_line N y v t) hZ.ne')).const_mul 8).neg
  unfold dsoft ddsoft
  refine h.congr_deriv ?_
  field_simp

end LongTails.Proofs.AgingChainLine
