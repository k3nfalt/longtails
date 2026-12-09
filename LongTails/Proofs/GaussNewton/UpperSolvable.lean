import LongTails.Proofs.GaussNewton.UpperRun
import LongTails.Proofs.GaussNewton.UpperInexact

open Set
open LongTails.Proofs GaussNewtonWeakConvexity GaussNewtonThreeSquaresPL
namespace GaussNewton.Upper

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {F : E → Y} {J : E → E →L[ℝ] Y} {x : ℕ → E} {L μ ε : ℝ} {m : ℕ → ℝ}

private lemma rescale_coarse {f f' a b : ℝ} (hL : 0<L) (hm : 0<μ) (ha : 0<a) (hb : 0<b)
    (h : μ/(a*L) ≤ f → f' ≤ f-μ/(b*L)) (ht : 1/a ≤ L/μ*f) :
    L/μ*f' ≤ L/μ*f-1/b := by
  have ht' : 1 ≤ L/μ*f*a := (div_le_iff₀ ha).mp ht
  have ht'' := mul_le_mul_of_nonneg_left ht' hm.le
  have hid : μ*(L/μ*f*a)=f*(a*L) := by field_simp
  rw [hid] at ht''
  have hrate := h ((div_le_iff₀ (mul_pos ha hL)).mpr (by linarith))
  apply (mul_le_mul_of_nonneg_left hrate (div_pos hL hm).le).trans_eq
  field_simp

private lemma rescale_quadratic {f f' c : ℝ} (hL : 0<L) (hm : 0<μ)
    (h : f' ≤ c*(L/μ)*f^2) : L/μ*f' ≤ c*(L/μ*f)^2 := by
  apply (mul_le_mul_of_nonneg_left h (div_pos hL hm).le).trans_eq
  ring

private lemma rescale_progress {f f' c : ℝ} (hL : 0<L) (hm : 0<μ) (hf : 0 ≤ f) (hc : 0<c)
    (h : μ*f/(2*(c*L*f+μ)) ≤ f-f') : (L/μ*f)/(2*(c*(L/μ*f)+1)) ≤ L/μ*f-L/μ*f' := by
  rw [←mul_sub]
  apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left h (div_pos hL hm).le)
  have ha : 0<c*L*f+μ := by positivity
  have hb : 0<c*(L/μ*f)+1 := by positivity
  field_simp

theorem adaptive_norm_run (h : AcceptedRun false F J x m) (hM : ∀ k, m k ≤ L)
    (hm : 0<μ) (he : 0<ε) (he2 : L/μ*ε ≤ 1/2)
    (hF : ∀ y, HasFDerivAt F (J y) y) (hJ : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖) (N : ℕ) :
    let q₀ := L/μ*‖F (x 0)‖
    let ℓ := Real.logb 2 (1/(L/μ*ε))
    ((∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2) →
      4*q₀+Real.logb 2 ℓ+1 ≤ N → ‖F (x N)‖ ≤ ε) ∧
    ((∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → ∀ u : Y, Real.sqrt μ*‖u‖ ≤ ‖(J y).adjoint u‖) →
      2*q₀+Real.logb 2 ℓ+2 ≤ N → ‖F (x N)‖ ≤ ε) := by
  have hL := (h.positive 0).trans_le (hM 0)
  let f (k : ℕ) := ‖F (x k)‖
  let q (k : ℕ) := L/μ*f k
  have hs := div_pos hL hm
  have hn k : 0 ≤ q k := mul_nonneg hs.le (norm_nonneg _)
  have ha : Antitone f := run_antitone h
  have hq : Antitone q := fun _ _ hh ↦ mul_le_mul_of_nonneg_left (ha hh) hs.le
  have hcompare k w : f (k+1) ≤ normModel F J L (x k) w := by
    simpa [f,model] using run_comparison h k (hM k) w
  have hroot k (hz : ¬ 0<f k) : f k=0 ∧ f (k+1)=0 := by
    have h1 : f k=0 := le_antisymm (le_of_not_gt hz) (norm_nonneg _)
    exact ⟨h1,le_antisymm ((ha (Nat.le_succ k)).trans h1.le) (norm_nonneg _)⟩
  constructor
  · intro hpl hN
    have step k : (μ/(2*L) ≤ f k → f (k+1) ≤ f k-μ/(4*L)) ∧ f (k+1) ≤ L/μ*(f k)^2 := by
      by_cases hz : 0<f k
      · obtain ⟨u,hu⟩ := normModel_minimum_exists F J hL (x k)
        exact solvable_norm_model F J hL hF hJ (x k) u hm hz
          (fun y hy ↦ hpl y (hy.trans (ha (Nat.zero_le k)))) hu (hcompare k u)
      obtain ⟨a,b⟩ := hroot k hz
      rw [a,b]; simp [show 0<μ/(2*L) by positivity]
    apply (mul_le_mul_iff_right₀ hs).mp
    apply norm_pl_budget q hn hq (mul_pos hs he) he2 _ _ N hN
    · intro k hk
      exact rescale_coarse hL hm (by norm_num) (by norm_num) (step k).1 hk
    · intro k _
      simpa using rescale_quadratic (c := 1) hL hm (by simpa using (step k).2)
  · intro hnd hN
    have step k : (μ/L ≤ f k → f (k+1) ≤ f k-μ/(2*L)) ∧ f (k+1) ≤ L/(2*μ)*(f k)^2 := by
      by_cases hz : 0<f k
      · obtain ⟨u,hu⟩ := normModel_minimum_exists F J hL (x k)
        exact nondegenerate_norm_model F J hL (x k) u hm hz
          (hnd _ (ha (Nat.zero_le k))) hu (hcompare k u)
      obtain ⟨a,b⟩ := hroot k hz
      rw [a,b]; simp [show 0<μ/L by positivity]
    apply (mul_le_mul_iff_right₀ hs).mp
    apply norm_nd_budget q hn hq (mul_pos hs he) he2 _ _ N hN
    · intro k hk
      apply rescale_coarse (a := 1) (b := 2) hL hm (by norm_num) (by norm_num)
      · simpa using (step k).1
      · simpa using hk
    · intro k _
      apply le_trans (rescale_quadratic (f := f k) (c := 1/2) hL hm ?_) (le_of_eq (by dsimp only [q]; ring))
      calc
        _ ≤ L/(2*μ)*(f k)^2 := (step k).2
        _ = _ := by ring

theorem adaptive_three_run (h : AcceptedRun true F J x m) (hM : ∀ k, m k ≤ L)
    (hm : 0<μ) (he : 0<ε) (he2 : L/μ*ε ≤ 1/2)
    (hF : ∀ y, HasFDerivAt F (J y) y) (hJ : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖) (N : ℕ) :
    let q₀ := L/μ*‖F (x 0)‖
    let ℓ := Real.logb 2 (1/(L/μ*ε))
    ((∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2) →
      (∀ k, ‖F (x (k+1))‖ ≤ ‖F (x k)+J (x k) (x (k+1)-x k)‖+m k/2*‖x (k+1)-x k‖^2) →
      8*q₀+Real.logb (3/2) ℓ+5 ≤ N → ‖F (x N)‖ ≤ ε) ∧
    ((∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → ∀ u : Y, Real.sqrt μ*‖u‖ ≤ ‖(J y).adjoint u‖) →
      4*q₀+Real.logb 2 ℓ+5 ≤ N → ‖F (x N)‖ ≤ ε) := by
  have hL := (h.positive 0).trans_le (hM 0)
  let f (k : ℕ) := ‖F (x k)‖
  let q (k : ℕ) := L/μ*f k
  have hs := div_pos hL hm
  have hn k : 0 ≤ q k := mul_nonneg hs.le (norm_nonneg _)
  have ha : Antitone f := run_antitone h
  have hq : Antitone q := fun _ _ hh ↦ mul_le_mul_of_nonneg_left (ha hh) hs.le
  have hsq k (hz : 0<f k) : IsMinOn (squaredModel F J (m k*f k) (x k)) univ (x (k+1)-x k) := by
    apply (upper_min_iff F J _ _ hz).mp
    have hz' : F (x k) ≠ 0 := norm_pos_iff.mp hz
    simpa [model,hz',f] using h.minimum k
  have global_step k (hz : 0<f k) := by
    let v := x (k+1)-x k
    let Q := GaussNewtonJMLR.Implementation.model (F (x k)) (J (x k)) (m k)
    have heq (u : E) : Q u = model true F J (m k) (x k) u := by
      have hnz : F (x k) ≠ 0 := norm_pos_iff.mp hz
      simp only [model,hnz,ne_eq,not_false_eq_true,and_self,ite_true]
      unfold Q GaussNewtonJMLR.Implementation.model upperModel squaredModel
      field_simp; ring
    have hfraction (u : E) : 1*(Q 0-Q u) ≤ Q 0-Q v := by
      rw [one_mul]; apply sub_le_sub_left
      rw [heq v,heq u]; exact h.minimum k (mem_univ u)
    have hacc : ‖F (x k+v)‖ ≤ Q v := by simpa [v,heq] using h.accept k
    exact Inexact.one_step F J (x k) v (h.positive k) (hM k) hm (by norm_num) hz hF hJ hfraction hacc
  have hroot k (hz : ¬ 0<f k) : f k=0 ∧ f (k+1)=0 := by
    have h1 : f k=0 := le_antisymm (le_of_not_gt hz) (norm_nonneg _)
    exact ⟨h1,le_antisymm ((ha (Nat.le_succ k)).trans h1.le) (norm_nonneg _)⟩
  constructor
  · intro hpl haccept hN
    have step k : μ*f k/(2*(2*L*f k+μ)) ≤ f k-f (k+1) ∧
        (L*f k ≤ μ → f (k+1) ≤ 7/4*f k*Real.sqrt (L*f k/μ)) := by
      by_cases hz : 0<f k
      · have hp (y : E) (hy : ‖F y‖ ≤ ‖F (x k)‖) := hpl y (hy.trans (ha (Nat.zero_le k)))
        constructor
        · simpa only [f,add_sub_cancel,one_mul] using (global_step k hz).1 hp
        · intro hh
          have hacc := haccept k
          have hstrong : ‖F (x k+(x (k+1)-x k))‖ ≤ ‖F (x k)+J (x k) (x (k+1)-x k)‖ +
              m k/2*‖x (k+1)-x k‖^2 := by simpa only [add_sub_cancel] using hacc
          simpa only [f,add_sub_cancel] using solvable_three_local_accepted F J hL hF hJ _ _ hm hz hp
            (h.positive k) (hM k) (hsq k hz) hstrong hh
      obtain ⟨a,b⟩ := hroot k hz
      simp [a,b]
    apply (mul_le_mul_iff_right₀ hs).mp
    apply three_pl_budget q hn hq (mul_pos hs he) he2 _ _ N hN
    · intro k
      exact rescale_progress hL hm (norm_nonneg _) (by norm_num) (step k).1
    · intro k hk
      have heq : L*f k/μ=q k := by dsimp [q]; ring
      have hh : L*f k ≤ μ := by have h' := (div_le_iff₀ hm).mp (heq.trans_le hk); linarith
      have hl := (step k).2 hh
      rw [heq] at hl
      apply (mul_le_mul_of_nonneg_left hl hs.le).trans_eq
      dsimp only [q]; ring
  · intro hnd hN
    have step k : μ*f k/(2*(L*f k+μ)) ≤ f k-f (k+1) ∧ f (k+1) ≤ 3*L/(2*μ)*(f k)^2 := by
      by_cases hz : 0<f k
      · have H := hnd _ (ha (Nat.zero_le k))
        constructor
        · simpa only [f,add_sub_cancel,one_mul] using (global_step k hz).2 H
        · have hb := GaussNewtonDualRates.dual_taylor_rate F J hL.le (Real.sqrt_pos.mpr hm)
            (mul_pos (h.positive k) hz) hF hJ (x k) _ H (hsq k hz)
          rw [Real.sq_sqrt hm.le,add_sub_cancel] at hb
          have hf0 : 0 ≤ f k := hz.le
          have hr := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (h.positive k).le hf0) hf0)
            hm (le_add_of_nonneg_right (mul_nonneg (h.positive k).le hf0))
          have hmL := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM k) hf0) hf0
          change f (k+1) ≤ m k*f k*f k/(μ+m k*f k) + L*(f k)^2/(2*μ) at hb
          apply hb.trans
          calc
            _ ≤ L*f k*f k/μ + L*(f k)^2/(2*μ) := add_le_add
              (hr.trans (div_le_div_of_nonneg_right hmL hm.le)) le_rfl
            _ = _ := by ring
      obtain ⟨a,b⟩ := hroot k hz
      simp [a,b]
    apply (mul_le_mul_iff_right₀ hs).mp
    apply three_nd_budget q hn hq (mul_pos hs he) he2 _ _ N hN
    · intro k
      simpa using rescale_progress (c := 1) hL hm (norm_nonneg _) (by norm_num) (by simpa using (step k).1)
    · intro k _
      apply rescale_quadratic hL hm
      calc
        _ ≤ 3*L/(2*μ)*(f k)^2 := (step k).2
        _ = _ := by ring

theorem solvable_norm_run (h : AcceptedRun false F J x (fun _ ↦ L))
    (hm : 0<μ) (he : 0<ε) (he2 : L/μ*ε ≤ 1/2)
    (hF : ∀ y, HasFDerivAt F (J y) y) (hJ : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖) (N : ℕ) :
    let q₀ := L/μ*‖F (x 0)‖
    let ℓ := Real.logb 2 (1/(L/μ*ε))
    ((∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2) →
      4*q₀+Real.logb 2 ℓ+1 ≤ N → ‖F (x N)‖ ≤ ε) ∧
    ((∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → ∀ u : Y, Real.sqrt μ*‖u‖ ≤ ‖(J y).adjoint u‖) →
      2*q₀+Real.logb 2 ℓ+2 ≤ N → ‖F (x N)‖ ≤ ε) :=
  adaptive_norm_run h (fun _ ↦ le_rfl) hm he he2 hF hJ N

theorem solvable_three_run (h : AcceptedRun true F J x (fun _ ↦ L))
    (hm : 0<μ) (he : 0<ε) (he2 : L/μ*ε ≤ 1/2)
    (hF : ∀ y, HasFDerivAt F (J y) y) (hJ : ∀ y z, ‖J y-J z‖ ≤ L*‖y-z‖) (N : ℕ) :
    let q₀ := L/μ*‖F (x 0)‖
    let ℓ := Real.logb 2 (1/(L/μ*ε))
    ((∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2) →
      8*q₀+Real.logb (3/2) ℓ+5 ≤ N → ‖F (x N)‖ ≤ ε) ∧
    ((∀ y, ‖F y‖ ≤ ‖F (x 0)‖ → ∀ u : Y, Real.sqrt μ*‖u‖ ≤ ‖(J y).adjoint u‖) →
      4*q₀+Real.logb 2 ℓ+5 ≤ N → ‖F (x N)‖ ≤ ε) := by
  have H := adaptive_three_run h (fun _ ↦ le_rfl) hm he he2 hF hJ N
  refine ⟨fun hpl ↦ H.1 hpl (fun k ↦ ?_),H.2⟩
  simpa only [add_sub_cancel] using GaussNewtonMajorization.norm_majorization F J
    (h.positive 0).le hF hJ (x k) (x (k+1)-x k)

end GaussNewton.Upper
