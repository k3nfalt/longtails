import LongTails.Proofs.GaussNewton.Krylov
import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable section
open Submodule
open scoped RealInnerProductSpace

namespace GaussNewtonJMLR.CG
open Krylov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure State (E : Type*) where
  x : E
  r : E
  p : E

def step (A : Module.End ℝ E) (z : State E) : State E := by
  classical
  exact if z.r = 0 then z else
    let α := ‖z.r‖^2 / ⟪A z.p,z.p⟫
    let r' := z.r - α • A z.p
    let β := ‖r'‖^2 / ‖z.r‖^2
    ⟨z.x + α • z.p, r', r' + β • z.p⟩

def iterate (A : Module.End ℝ E) (b : E) : ℕ → State E
  | 0 => ⟨0,b,b⟩
  | k+1 => step A (iterate A b k)

private lemma growth (A : Module.End ℝ E) (b : E) (k : ℕ) :
    space A b (k+1) = space A b k ⊔ ℝ ∙ ((A^k) b) := by
  apply le_antisymm
  · rw [span_powers]
    apply span_le.mpr
    rintro v ⟨i, hi, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · apply mem_sup_left
      rw [span_powers]
      exact subset_span ⟨i,h,rfl⟩
    · exact mem_sup_right (mem_span_singleton_self _)
  · apply sup_le (mono_succ A b k)
    apply (span_singleton_le_iff_mem ..).mpr
    rw [span_powers]
    exact subset_span ⟨k,by omega,rfl⟩

private lemma exchange (K : Submodule ℝ E) (a p : E)
    (hp : p ∈ K ⊔ ℝ ∙ a) (hn : p ∉ K) : K ⊔ ℝ ∙ a = K ⊔ ℝ ∙ p := by
  have hh := mem_sup.mp hp
  obtain ⟨z,hz,w,hw,eq⟩ := hh
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hw
  have hc : c ≠ 0 := by rintro rfl; simp at eq; exact hn (eq ▸ hz)
  have ha : a = c⁻¹ • (p-z) := by rw [← eq]; simp [smul_smul, hc]
  apply le_antisymm
  · refine sup_le le_sup_left ((span_singleton_le_iff_mem ..).mpr ?_)
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem_sup_right (mem_span_singleton_self _))
      (mem_sup_left hz))
  · exact sup_le le_sup_left ((span_singleton_le_iff_mem ..).mpr hp)

private lemma orth_sup {K : Submodule ℝ E} {v p : E}
    (h : ∀ w ∈ K, ⟪v,w⟫ = 0) (hp : ⟪v,p⟫ = 0) :
    ∀ w ∈ K ⊔ ℝ ∙ p, ⟪v,w⟫ = 0 := by
  intro w hw
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp hw
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hz
  simp [inner_add_right, real_inner_smul_right, h y hy, hp]

private structure Invariant (A : Module.End ℝ E) (b : E) (k : ℕ) (z : State E) : Prop where
  xm : z.x ∈ space A b k
  residual : z.r = b - A z.x
  orth : ∀ w ∈ space A b k, ⟪z.r,w⟫ = 0
  active : z.r ≠ 0 → (z.p-z.r ∈ space A b k ∧ ∀ w ∈ space A b k, ⟪A z.p,w⟫ = 0)

private theorem update {A : Module.End ℝ E} {b : E} {k : ℕ} {z : State E}
    (sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (pos : ∀ j v, v ∈ space A b j → v ≠ 0 → 0 < ⟪A v,v⟫)
    (inv : Invariant A b k z) : Invariant A b (k+1) (step A z) := by
  classical
  by_cases hr : z.r=0
  · simpa [step, hr] using (show Invariant A b (k+1) z from
      ⟨mono_succ _ _ _ inv.xm, inv.residual, by simp [hr], by simp [hr]⟩)
  obtain ⟨hd,hconj⟩ := inv.active hr
  let K := space A b k
  let K' := space A b (k+1)
  have hm : K ≤ K' := mono_succ A b k
  have hrm : z.r ∈ K' := inv.residual ▸ K'.sub_mem (seed_mem A b k) (next_mem A b inv.xm)
  have hpm : z.p ∈ K' := by simpa using K'.add_mem (hm hd) hrm
  have hinner : ⟪z.r,z.p⟫ = ‖z.r‖^2 := by
    have h := inv.orth _ hd
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  have hrr : 0 < ‖z.r‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
  have hout : z.p ∉ K := fun hp ↦ by linarith [inv.orth _ hp]
  have hden := pos (k+1) z.p hpm (fun h ↦ hout (h ▸ K.zero_mem))
  have he : K' = K ⊔ ℝ ∙ z.p := by
    change space A b (k+1) = _
    rw [growth]
    exact exchange K _ _ ((growth A b k) ▸ hpm) hout
  let α := ‖z.r‖^2/⟪A z.p,z.p⟫
  let r := z.r-α • A z.p
  let β := ‖r‖^2/‖z.r‖^2
  have ha : α * ⟪A z.p,z.p⟫ = ‖z.r‖^2 := by dsimp [α]; field_simp
  have hb : β * ‖z.r‖^2 = ‖r‖^2 := by dsimp [β]; field_simp
  have hα : α ≠ 0 := (div_pos hrr hden).ne'
  have hro : ∀ w ∈ K', ⟪r,w⟫ = 0 := by
    rw [he]
    apply orth_sup
    · intro w hw
      simp [r, inner_sub_left, real_inner_smul_left, inv.orth _ hw, hconj _ hw]
    · simp [r, inner_sub_left, real_inner_smul_left, hinner, ha]
  have hrap : α*⟪r,A z.p⟫ = -‖r‖^2 := by
    have h := real_inner_self_eq_norm_sq r
    nth_rw 2 [show r = z.r-α • A z.p from rfl] at h
    rw [inner_sub_right, real_inner_smul_right, hro _ hrm] at h
    linarith
  have hpc : ⟪A (r+β • z.p),z.p⟫ = 0 := by
    rw [map_add, map_smul, inner_add_left, real_inner_smul_left, sym r z.p]
    apply mul_left_cancel₀ hα
    rw [mul_zero, mul_add, show α*(β*⟪A z.p,z.p⟫) = β*(α*⟪A z.p,z.p⟫) by ring, ha, hb, hrap]
    ring
  have hup : step A z = ⟨z.x+α • z.p, r, r+β • z.p⟩ := by simp [step, hr, r, α, β]
  rw [hup]
  refine ⟨K'.add_mem (hm inv.xm) (K'.smul_mem α hpm), ?_, hro, fun _ ↦ ⟨?_, ?_⟩⟩
  · dsimp [r]
    rw [inv.residual, map_add, map_smul]
    abel
  · simpa using K'.smul_mem β hpm
  · change ∀ w ∈ K', ⟪A (r+β • z.p),w⟫=0
    rw [he]
    apply orth_sup _ hpc
    intro w hw
    rw [map_add, map_smul, inner_add_left, real_inner_smul_left, sym r w, hconj w hw,
      hro _ (next_mem A b hw)]
    ring

private theorem invariant (A : Module.End ℝ E) (b : E)
    (sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (pos : ∀ j v, v ∈ space A b j → v ≠ 0 → 0 < ⟪A v,v⟫) :
    ∀ k, Invariant A b k (iterate A b k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [iterate, space], by simp [iterate], ?_, ?_⟩
    · simp [space]
    · simp [iterate,space]
  | succ k ih => exact update sym pos ih

theorem projected_minimum (A : Module.End ℝ E) (b : E)
    (sym : ∀ x y, ⟪A x,y⟫ = ⟪x,A y⟫)
    (pos : ∀ j v, v ∈ space A b j → v ≠ 0 → 0 < ⟪A v,v⟫) (k : ℕ) :
    let z := iterate A b k
    z.x ∈ space A b k ∧ z.r = b - A z.x ∧
    ∀ w ∈ space A b k,
      (⟪A z.x,z.x⟫/2 - ⟪b,z.x⟫) + ⟪A (w-z.x),w-z.x⟫/2 =
        ⟪A w,w⟫/2 - ⟪b,w⟫ ∧ 0 ≤ ⟪A (w-z.x),w-z.x⟫ := by
  let z := iterate A b k
  have h := invariant A b sym pos k
  refine ⟨h.xm,h.residual,fun w hw ↦ ⟨?_,?_⟩⟩
  · have ho := h.orth (w-z.x) ((space A b k).sub_mem hw h.xm)
    rw [h.residual, inner_sub_left, inner_sub_right, inner_sub_right] at ho
    change ⟪A z.x,z.x⟫/2-⟪b,z.x⟫ + ⟪A (w-z.x),w-z.x⟫/2 = _
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, sym w z.x,
      real_inner_comm (A z.x) w]
    change ⟪b,w⟫-⟪b,z.x⟫-(⟪A z.x,w⟫-⟪A z.x,z.x⟫)=0 at ho
    linarith
  · change 0 ≤ ⟪A (w-z.x),w-z.x⟫
    by_cases eq : w-z.x = 0
    · simp [eq]
    · exact (pos _ _ ((space A b k).sub_mem hw h.xm) eq).le

lemma space_neg_seed (A : Module.End ℝ E) (b : E) (k : ℕ) :
    space A (-b) k = space A b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : ℝ ∙ (-b) = ℝ ∙ b := by
      apply le_antisymm
      · exact (span_singleton_le_iff_mem ..).mpr ((ℝ ∙ b).neg_mem (mem_span_singleton_self b))
      · apply (span_singleton_le_iff_mem ..).mpr
        simpa using (ℝ ∙ (-b)).neg_mem (mem_span_singleton_self (-b))
    simp only [space, ih, h]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace E] [CompleteSpace Y]

theorem shifted_normal_minimum (J : E →L[ℝ] Y) (r : Y) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    let N := J.adjoint.toLinearMap.comp J.toLinearMap
    let z := iterate (N + lam • LinearMap.id) (-(J.adjoint r)) k
    z.x ∈ space N (J.adjoint r) k ∧
    ∀ w ∈ space N (J.adjoint r) k, ‖r+J z.x‖^2+lam*‖z.x‖^2 ≤ ‖r+J w‖^2+lam*‖w‖^2 := by
  let N := J.adjoint.toLinearMap.comp J.toLinearMap
  let H : Module.End ℝ E := N+lam • LinearMap.id
  let b := -(J.adjoint r)
  have applyH (x : E) : H x = J.adjoint (J x) + lam • x := rfl
  have hs (x y : E) : ⟪H x,y⟫ = ⟪x,H y⟫ := by
    simp [applyH, inner_add_left, inner_add_right, J.adjoint_inner_left, J.adjoint_inner_right,
      real_inner_smul_left, real_inner_smul_right]
  have energy (x : E) : ⟪H x,x⟫ = ‖J x‖^2 + lam*‖x‖^2 := by
    rw [applyH, inner_add_left, J.adjoint_inner_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hk (j : ℕ) : space H b j = space N (J.adjoint r) j := by
    change space (N+lam • LinearMap.id) (-(J.adjoint r)) j = _
    rw [shift_invariant, space_neg_seed]
  have hp (j : ℕ) (v : E) (hv : v ∈ space H b j) (hn : v ≠ 0) : 0 < ⟪H v,v⟫ := by
    rw [hk] at hv
    obtain ⟨y, hy⟩ := row_space J.toLinearMap J.adjoint.toLinearMap r j hv
    change J.adjoint y = v at hy
    have hj : J v ≠ 0 := by
      intro eq
      have h := J.adjoint_inner_left v y
      rw [hy, eq, inner_zero_right, real_inner_self_eq_norm_sq] at h
      exact hn (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))
    rw [energy]
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hj))
      (mul_nonneg hlam (sq_nonneg ‖v‖))
  let z := iterate H b k
  obtain ⟨hxm, _, ho⟩ := projected_minimum H b hs hp k
  refine ⟨hk k ▸ hxm, ?_⟩
  intro w hw
  obtain ⟨hv,hpos⟩ := ho w ((hk k).symm ▸ hw)
  change ⟪H z.x,z.x⟫/2 - ⟪b,z.x⟫ + ⟪H (w-z.x),w-z.x⟫/2 = _ at hv
  change ‖r + J z.x‖^2 + _ ≤ _
  rw [energy z.x, energy w] at hv
  simp only [b, inner_neg_left, J.adjoint_inner_left] at hv
  rw [norm_add_sq_real, norm_add_sq_real]
  linarith

end GaussNewtonJMLR.CG
