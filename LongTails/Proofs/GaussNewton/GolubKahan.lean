import LongTails.Proofs.GaussNewton.Krylov
import Mathlib

noncomputable section
open Submodule Finset
open scoped RealInnerProductSpace
namespace GaussNewtonJMLR.GolubKahan
open Krylov

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace E] [CompleteSpace Y]

def unit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : H) := ‖x‖⁻¹ • x

lemma norm_unit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {x : H} (h : ‖x‖ ≠ 0) :
    ‖unit x‖ = 1 := by simp [unit, norm_smul, h]

lemma recover {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (x : H) : ‖x‖ • unit x = x := by
  by_cases h : x = 0
  · simp [h,unit]
  · simp [unit, smul_smul, norm_ne_zero_iff.mpr h]

structure Pair (E Y : Type*) where
  u : Y
  v : E
  a : ℝ

def initial (J : E →L[ℝ] Y) (r : Y) : Pair E Y :=
  let u := unit r
  ⟨u, unit (J.adjoint u), ‖J.adjoint u‖⟩

def leftResidual (J : E →L[ℝ] Y) (z : Pair E Y) := J z.v - z.a • z.u

def advance (J : E →L[ℝ] Y) (z : Pair E Y) : Pair E Y :=
  let w := leftResidual J z
  let u := unit w
  let d := J.adjoint u - ‖w‖ • z.v
  ⟨u, unit d, ‖d‖⟩

def pair (J : E →L[ℝ] Y) (r : Y) : ℕ → Pair E Y
  | 0 => initial J r
  | k+1 => advance J (pair J r k)

section Process
variable (J : E →L[ℝ] Y) (r : Y)

def u (k : ℕ) := (pair J r k).u
def v (k : ℕ) := (pair J r k).v
def a (k : ℕ) := (pair J r k).a
def b (k : ℕ) := ‖leftResidual J (pair J r k)‖

lemma start : ‖r‖ • u J r 0 = r := recover r
lemma start_adjoint : J.adjoint (u J r 0) = a J r 0 • v J r 0 := (recover _).symm

lemma forward (k : ℕ) : J (v J r k) = a J r k • u J r k + b J r k • u J r (k+1) := by
  have h := recover (leftResidual J (pair J r k))
  change b J r k • u J r (k+1) = J (v J r k) - a J r k • u J r k at h
  rw [h]; abel

lemma backward (k : ℕ) : J.adjoint (u J r (k+1)) =
    b J r k • v J r k + a J r (k+1) • v J r (k+1) := by
  have h := recover (J.adjoint (u J r (k+1)) - b J r k • v J r k)
  change a J r (k+1) • v J r (k+1) = J.adjoint (u J r (k+1)) - b J r k • v J r k at h
  rw [h]; abel

lemma norm_u_start (hr : ‖r‖ ≠ 0) : ‖u J r 0‖ = 1 := norm_unit hr
lemma norm_u_succ {k : ℕ} (hb : b J r k ≠ 0) : ‖u J r (k+1)‖=1 := norm_unit hb

lemma norm_v {k : ℕ} (ha : a J r k ≠ 0) : ‖v J r k‖=1 := by
  cases k with
  | zero => exact norm_unit ha
  | succ k => exact norm_unit ha

end Process

def orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (f : ℕ → H) (k : ℕ) :=
  ∀ i < k, ∀ j < k, ⟪f i, f j⟫ = if i=j then 1 else 0

private lemma extend {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℕ → H} {k : ℕ} (ho : orth f k) (hn : ‖f k‖=1) (hz : ∀ j < k, ⟪f j,f k⟫=0) :
    orth f (k+1) := by
  intro i hi j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl <;>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
  · exact ho i hi' j hj'
  · simp [hz i hi', hi'.ne]
  · rw [real_inner_comm (f j) _]
    simp [hz j hj', hj'.ne']
  · simp [hn]

lemma extend_left (J : E →L[ℝ] Y) (r : Y) {t : ℕ} (hb : b J r t ≠ 0)
    (hu : orth (u J r) (t+1)) (hv : orth (v J r) (t+1)) : orth (u J r) (t+2) := by
  apply extend hu (norm_u_succ J r hb)
  intro i hi
  have h := J.adjoint_inner_left (v J r t) (u J r i)
  rw [forward J r t, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hu i hi t (by omega)] at h
  cases i with
  | zero =>
    rw [start_adjoint,real_inner_smul_left,hv 0 (by omega) t (by omega)] at h
    split_ifs at h with eq <;> first | subst t; simp_all | simp_all
  | succ i =>
    rw [backward,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      hv i (by omega) t (by omega), hv (i+1) hi t (by omega)] at h
    rw [ite_eq_right (by omega : i ≠ t)] at h
    by_cases he : i+1=t
    · subst t
      simp_all
    · simp_all

lemma extend_right (J : E →L[ℝ] Y) (r : Y) {t : ℕ} (ha : a J r (t+1) ≠ 0)
    (hu : orth (u J r) (t+2)) (hv : orth (v J r) (t+1)) : orth (v J r) (t+2) := by
  apply extend hv (norm_v J r ha)
  intro i hi
  have h := J.adjoint_inner_right (v J r i) (u J r (t+1))
  rw [backward,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    forward,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    hv i hi t (by omega), hu i (by omega) (t+1) (by omega),
    hu (i+1) (by omega) (t+1) (by omega), ite_eq_right (by omega : i ≠ t+1)] at h
  by_cases he : i=t
  · subst t
    simp_all
  · simp_all

theorem orthogonal_columns (J : E →L[ℝ] Y) (r : Y) (hr : ‖r‖ ≠ 0) (k : ℕ)
    (ha : ∀ i ≤ k, a J r i ≠ 0) (hb : ∀ i < k, b J r i ≠ 0) :
    orth (u J r) (k+1) ∧ orth (v J r) (k+1) := by
  induction k with
  | zero =>
    exact ⟨extend (by simp [orth]) (norm_u_start J r hr) (by simp),
      extend (by simp [orth]) (norm_v J r (ha 0 le_rfl)) (by simp)⟩
  | succ k ih =>
    obtain ⟨hu,hv⟩ := ih (fun i h ↦ ha i (by omega)) (fun i h ↦ hb i (by omega))
    have h := extend_left J r (hb k (by omega)) hu hv
    exact ⟨h,extend_right J r (ha _ le_rfl) h hv⟩

def columns {H : Type*} [AddCommGroup H] [Module ℝ H] (f : ℕ → H) (k : ℕ) :=
  span ℝ {x | ∃ i < k, f i=x}

lemma col_mem {H : Type*} [AddCommGroup H] [Module ℝ H] {f : ℕ → H} {k i : ℕ} (hi : i < k) :
    f i ∈ columns f k := subset_span ⟨i,hi,rfl⟩

omit [CompleteSpace E] in
lemma space_mono (A : Module.End ℝ E) (s : E) : Monotone (space A s) :=
  monotone_nat_of_le_succ (mono_succ A s)

def normal (J : E →L[ℝ] Y) := J.adjoint.toLinearMap.comp J.toLinearMap

theorem columns_eq_space (J : E →L[ℝ] Y) (r : Y) (k : ℕ) :
    columns (v J r) k = space (normal J) (J.adjoint r) k := by
  let K := space (normal J) (J.adjoint r)
  have hduv (i : ℕ) : J.adjoint (u J r i) ∈ K (i+1) ∧ v J r i ∈ K (i+1) := by
    induction i with
    | zero =>
      have h : J.adjoint (u J r 0) ∈ K 1 := by
        change J.adjoint (‖r‖⁻¹ • r) ∈ _
        rw [map_smul]
        exact (K 1).smul_mem _ (seed_mem _ _ 0)
      exact ⟨h,(K 1).smul_mem _ h⟩
    | succ i ih =>
      have h : J.adjoint (u J r (i+1)) ∈ K (i+2) := by
        change J.adjoint (‖leftResidual J (pair J r i)‖⁻¹ •
          (J (v J r i)-a J r i • u J r i)) ∈ _
        rw [map_smul, map_sub, map_smul]
        exact (K _).smul_mem _ ((K _).sub_mem (next_mem _ _ ih.2)
          ((K _).smul_mem _ (mono_succ _ _ _ ih.1)))
      exact ⟨h,(K _).smul_mem _ ((K _).sub_mem h ((K _).smul_mem _ (mono_succ _ _ _ ih.2)))⟩
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact space_mono _ _ (Nat.succ_le_of_lt hi) (hduv i).2
  · induction k with
    | zero => exact bot_le
    | succ k ih =>
      let C := columns (v J r) (k+1)
      have hold (i : ℕ) (hi : i ≤ k) : J.adjoint (u J r i) ∈ C := by
        cases i with
        | zero =>
          rw [start_adjoint]
          exact C.smul_mem _ (col_mem (by omega : 0 < k+1))
        | succ i =>
          rw [backward]
          exact C.add_mem (C.smul_mem _ (col_mem (by omega : i < k+1)))
            (C.smul_mem _ (col_mem (by omega : i+1 < k+1)))
      change span ℝ {J.adjoint r} ⊔ (K k).map (normal J) ≤ C
      apply sup_le
      · apply (span_singleton_le_iff_mem ..).mpr
        nth_rw 1 [← start J r]
        rw [map_smul]
        exact C.smul_mem _ (hold 0 (by omega))
      · apply le_trans (Submodule.map_mono ih)
        rw [columns, Submodule.map_span]
        apply span_le.mpr
        rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
        change J.adjoint (J (v J r i)) ∈ C
        rw [forward, map_add, map_smul, map_smul]
        exact C.add_mem (C.smul_mem _ (hold i (by omega))) (C.smul_mem _ (hold (i+1) (by omega)))

theorem stable_models (J : E →L[ℝ] Y) (r : Y) (k : ℕ) [FiniteDimensional ℝ E]
    (hstop : space (normal J) (J.adjoint r) (k+1) = space (normal J) (J.adjoint r) k) :
    let K := space (normal J) (J.adjoint r) k
    ∀ x : E, ∃ p ∈ K, ‖r+J p‖ ≤ ‖r+J x‖ ∧ ‖p‖ ≤ ‖x‖ := by
  let K := space (normal J) (J.adjoint r) k
  have hb : J.adjoint r ∈ K := by simpa only [hstop] using seed_mem (normal J) (J.adjoint r) k
  have hN (v : E) (hv : v ∈ K) : (normal J) v ∈ K := by
    simpa only [hstop] using next_mem (normal J) (J.adjoint r) hv
  dsimp only
  intro x
  let p := K.starProjection x
  have hp : p ∈ K := (K.orthogonalProjectionOnto x).2
  have ho := K.sub_starProjection_mem_orthogonal x
  have hr : ⟪r+J p,J (x-p)⟫ = 0 := by
    rw [← J.adjoint_inner_left, map_add]
    exact K.inner_right_of_mem_orthogonal (K.add_mem hb (hN p hp)) ho
  have hx : r+J x = r+J p+J (x-p) := by rw [map_sub]; abel
  refine ⟨p,hp,?_,K.norm_starProjection_apply_le x⟩
  have he : ‖r+J x‖^2 = ‖r+J p‖^2 + ‖J (x-p)‖^2 := by
    rw [hx, norm_add_sq_real, hr]; ring
  nlinarith [norm_nonneg (r+J p), norm_nonneg (r+J x), sq_nonneg ‖J (x-p)‖]

theorem stable_at_dimension (J : E →L[ℝ] Y) (r : Y)
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] (k : ℕ)
    (hk : min (Module.finrank ℝ E) (Module.finrank ℝ Y) ≤ k) :
    space (normal J) (J.adjoint r) (k+1) = space (normal J) (J.adjoint r) k := by
  let K := space (normal J) (J.adjoint r)
  have persist (i : ℕ) (h : K (i+1) = K i) : ∀ j ≥ i, K (j+1)=K j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact h
    | succ j hj ih =>
      change span ℝ {J.adjoint r} ⊔ (K (j+1)).map (normal J) =
        span ℝ {J.adjoint r} ⊔ (K j).map (normal J)
      rw [ih]
  by_contra h
  have hd (i : ℕ) (hi : i ≤ k+1) : i ≤ Module.finrank ℝ (K i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hne : K (i+1) ≠ K i := fun he ↦ h (persist i he k (by omega))
      have hh := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (mono_succ _ _ i) (Ne.symm hne))
      exact (ih (by omega)).trans_lt hh
  have ht := hd (k+1) le_rfl
  have rangeBound : K (k+1) ≤ J.adjoint.toLinearMap.range :=
    row_space J.toLinearMap J.adjoint.toLinearMap r (k+1)
  have hy := (Submodule.finrank_mono rangeBound).trans J.adjoint.toLinearMap.finrank_range_le
  have hx := Submodule.finrank_le (K (k+1))
  omega

abbrev Vec (k : ℕ) := EuclideanSpace ℝ (Fin k)

def synth {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (f : ℕ → H) (k : ℕ) : Vec k →L[ℝ] H :=
  ∑ i : Fin k, (EuclideanSpace.proj i).smulRight (f i.val)

lemma synth_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : ℕ → H) (k : ℕ) (x : Vec k) : synth f k x = ∑ i : Fin k, x i • f i.val := by
  simp [synth,_root_.sum_apply]

def column (d j : ℕ) : Vec d :=
  if h : j < d then EuclideanSpace.single ⟨j,h⟩ 1 else 0

lemma synth_column {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : ℕ → H) (d j : ℕ) : synth f d (column d j) = if j < d then f j else 0 := by
  classical
  by_cases h : j<d
  · rw [synth_apply]
    simp [column,h,PiLp.single_apply,ite_smul]
  · simp [column,h]

lemma synth_range {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (f : ℕ → H) (k : ℕ) : (synth f k).range = columns f k := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    rw [ContinuousLinearMap.coe_coe, synth_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (col_mem i.isLt)
  · apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨column k i,by simp [synth_column,hi]⟩

lemma synth_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℕ → H) (k : ℕ) (ho : orth f k) (x : Vec k) : ‖synth f k x‖ = ‖x‖ := by
  have hf : Orthonormal ℝ (fun i : Fin k ↦ f i.val) := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [Fin.ext_iff] using ho i i.isLt j j.isLt
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    synth_apply, hf.inner_sum, EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro i _
  simp [pow_two]

def bidiagonal (J : E →L[ℝ] Y) (r : Y) (d k : ℕ) : Vec k →L[ℝ] Vec d :=
  ∑ i : Fin k, (EuclideanSpace.proj i).smulRight
    (a J r i.val • column d i.val + b J r i.val • column d (i.val+1))

lemma projected (J : E →L[ℝ] Y) (r : Y) {k d : ℕ} (hk : k ≤ d) (hd : 0 < d)
    (hu : orth (u J r) d) (hv : orth (v J r) k)
    (ht : ∀ i < k, d ≤ i+1 → b J r i=0) (y : Vec k) :
    (synth (v J r) k).range = space (normal J) (J.adjoint r) k ∧
    J (synth (v J r) k y) = synth (u J r) d (bidiagonal J r d k y) ∧
    ‖r+J (synth (v J r) k y)‖ = ‖‖r‖ • column d 0 + bidiagonal J r d k y‖ ∧
    ‖synth (v J r) k y‖ = ‖y‖ := by
  have he : J (synth (v J r) k y) = synth (u J r) d (bidiagonal J r d k y) := by
    rw [synth_apply,map_sum]
    simp only [bidiagonal, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, map_sum,
      map_smul, map_add, synth_column, EuclideanSpace.coe_proj]
    apply sum_congr rfl
    intro i _
    rw [forward]
    by_cases hj : i.val+1<d
    · simp [i.isLt.trans_le hk,hj]
    · simp [i.isLt.trans_le hk,hj,ht i i.isLt (le_of_not_gt hj)]
  have hr : synth (u J r) d (‖r‖ • column d 0) = r := by simp [synth_column,hd,start]
  refine ⟨(synth_range _ _).trans (columns_eq_space J r k), he, ?_, synth_norm _ _ hv _⟩
  calc
    _ = ‖synth (u J r) d (‖r‖ • column d 0 + bidiagonal J r d k y)‖ := by rw [map_add,hr,he]
    _ = _ := synth_norm _ _ hu _

theorem projected_before_breakdown (J : E →L[ℝ] Y) (r : Y) (hr : ‖r‖ ≠ 0) (k : ℕ)
    (ha : ∀ i ≤ k, a J r i ≠ 0) (hb : ∀ i ≤ k, b J r i ≠ 0) (y : Vec (k+1)) :
    J (synth (v J r) (k+1) y) = synth (u J r) (k+2) (bidiagonal J r (k+2) (k+1) y) ∧
    ‖r+J (synth (v J r) (k+1) y)‖ = ‖‖r‖ • column (k+2) 0 + bidiagonal J r (k+2) (k+1) y‖ ∧
    ‖synth (v J r) (k+1) y‖ = ‖y‖ := by
  obtain ⟨hu,hv⟩ := orthogonal_columns J r hr k ha (fun i h ↦ hb i h.le)
  exact (projected J r (by omega) (by omega) (extend_left J r (hb _ le_rfl) hu hv) hv
    (fun _ _ _ ↦ by omega) y).2

theorem projected_terminal (J : E →L[ℝ] Y) (r : Y) (hr : ‖r‖ ≠ 0) (k : ℕ)
    (ha : ∀ i ≤ k, a J r i ≠ 0) (hb : ∀ i < k, b J r i ≠ 0) (hz : b J r k=0) (y : Vec (k+1)) :
    J (synth (v J r) (k+1) y) = synth (u J r) (k+1) (bidiagonal J r (k+1) (k+1) y) ∧
    ‖r+J (synth (v J r) (k+1) y)‖ = ‖‖r‖ • column (k+1) 0 + bidiagonal J r (k+1) (k+1) y‖ ∧
    ‖synth (v J r) (k+1) y‖ = ‖y‖ := by
  obtain ⟨hu,hv⟩ := orthogonal_columns J r hr k ha hb
  exact (projected J r le_rfl (by omega) hu hv (fun i hi hj ↦ (show i=k by omega) ▸ hz) y).2

lemma stable_of_zero_column (J : E →L[ℝ] Y) (r : Y) (k : ℕ) (hz : v J r k=0) :
    space (normal J) (J.adjoint r) (k+1) = space (normal J) (J.adjoint r) k := by
  apply le_antisymm _ (mono_succ _ _ _)
  rw [← columns_eq_space, ← columns_eq_space]
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | rfl
  · exact col_mem hl
  · rw [hz]
    exact zero_mem _

lemma stable_at_zero_coefficient (J : E →L[ℝ] Y) (r : Y) (k : ℕ)
    (hz : b J r k=0 ∨ a J r (k+1)=0) :
    space (normal J) (J.adjoint r) (k+2) = space (normal J) (J.adjoint r) (k+1) := by
  apply stable_of_zero_column
  have he : v J r (k+1) = unit (J.adjoint (u J r (k+1)) - b J r k • v J r k) := rfl
  rw [he]
  rcases hz with hb | ha
  · have hu : u J r (k+1) = 0 := by
      change ‖leftResidual J (pair J r k)‖⁻¹ • leftResidual J (pair J r k)=0
      change ‖leftResidual J (pair J r k)‖=0 at hb
      simp [hb]
    simp [hu,hb,unit]
  · change ‖J.adjoint (u J r (k+1))-b J r k • v J r k‖=0 at ha
    simp [norm_eq_zero.mp ha,unit]

theorem stable_minima (J : E →L[ℝ] Y) (r : Y) (k : ℕ) [FiniteDimensional ℝ E]
    (hstop : space (normal J) (J.adjoint r) (k+1) = space (normal J) (J.adjoint r) k)
    {M : ℝ} (hM : 0 ≤ M) (p : E) :
    let K := space (normal J) (J.adjoint r) k
    (IsMinOn (fun h ↦ ‖r+J h‖ + M/2*‖h‖^2) K p ↔
      IsMinOn (fun h ↦ ‖r+J h‖ + M/2*‖h‖^2) Set.univ p) ∧
    (IsMinOn (fun h ↦ ‖r+J h‖^2 + M*‖h‖^2) K p ↔
      IsMinOn (fun h ↦ ‖r+J h‖^2 + M*‖h‖^2) Set.univ p) := by
  dsimp only
  constructor <;> constructor
  · intro h x _
    obtain ⟨q,hq,hl,hn⟩ := stable_models J r k hstop x
    exact (h hq).trans (add_le_add hl (by gcongr))
  · intro h
    exact h.of_subset (Set.subset_univ _)
  · intro h x _
    obtain ⟨q,hq,hr,hn⟩ := stable_models J r k hstop x
    exact (h hq).trans (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hr 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hM))
  · intro h
    exact h.of_subset (Set.subset_univ _)

lemma zero_seed_models (J : E →L[ℝ] Y) (r : Y) (hz : J.adjoint r = 0) {M : ℝ} (hM : 0 ≤ M) :
    IsMinOn (fun h ↦ ‖r+J h‖ + M/2*‖h‖^2) Set.univ 0 ∧
      IsMinOn (fun h ↦ ‖r+J h‖^2+M*‖h‖^2) Set.univ 0 := by
  have hr (h : E) : ‖r‖ ≤ ‖r+J h‖ := by
    have he := norm_add_sq_real r (J h)
    rw [← J.adjoint_inner_left, hz, inner_zero_left] at he
    nlinarith [norm_nonneg r, norm_nonneg (r+J h), sq_nonneg ‖J h‖]
  constructor <;> intro h _ <;> simp only [map_zero,add_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero] <;>
    first | exact (hr h).trans (le_add_of_nonneg_right (by positivity))
          | exact (pow_le_pow_left₀ (norm_nonneg _) (hr h) 2).trans (le_add_of_nonneg_right (by positivity))

end GaussNewtonJMLR.GolubKahan
