import LongTails.Proofs.BitBudgetInstance

open scoped BigOperators

namespace LongTails.Proofs.BitBudgetStationarity

open LongTails.Proofs.BitBudgetJets LongTails.Proofs.BitBudgetJets.J2
open LongTails.Proofs.BitBudgetProfiles LongTails.Proofs.BitBudgetLeaves
open LongTails.Proofs.BitBudgetInstance
open LongTails.Proofs.AbcChainProfiles (pos pos_nonneg pos_of_nonneg pos_of_nonpos rr)
open LongTails.Proofs.EllSmoothProfiles

variable {ι : Type*}

open Classical in
noncomputable def msk (S : Finset ι) (a : ι → ℝ) : ι → ℝ := fun i => if i ∈ S then a i else 0

lemma dot_msk (S : Finset ι) (a b : ι → ℝ) : dot S b (msk S a) = dot S b a := by
  unfold dot msk
  exact Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]

lemma nsq_msk (S : Finset ι) (a : ι → ℝ) : nsq S (msk S a) = nsq S a := by
  unfold nsq msk
  exact Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]

lemma nsq_univ_msk [Fintype ι] (S : Finset ι) (a : ι → ℝ) :
    nsq Finset.univ (msk S a) = nsq S a := by
  classical
  unfold nsq msk
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun i hi => by simp only [hi, ↓reduceIte]
  · intro i _ hi
    simp only [hi, ↓reduceIte]
    norm_num

def Vanish (S : Finset ι) (δ : ι → ℝ) : Prop := ∀ i ∈ S, δ i = 0

lemma msk_vanish {S S' : Finset ι} (h : Disjoint S' S) (a : ι → ℝ) : Vanish S' (msk S a) := by
  intro i hi
  unfold msk
  simp only [Finset.disjoint_left.mp h hi, ↓reduceIte]

lemma dot_vanish {S : Finset ι} {δ : ι → ℝ} (h : Vanish S δ) (b : ι → ℝ) : dot S b δ = 0 := by
  unfold dot
  exact Finset.sum_eq_zero fun i hi => by rw [h i hi, mul_zero]

lemma nsq_vanish {S : Finset ι} {δ : ι → ℝ} (h : Vanish S δ) : nsq S δ = 0 := by
  unfold nsq
  exact Finset.sum_eq_zero fun i hi => by rw [h i hi]; norm_num

lemma qJ_d_vanish {S : Finset ι} {δ : ι → ℝ} (h : Vanish S δ) (u p : ι → ℝ) :
    (qJ S u p δ).d = 0 := by
  rw [qJ_d, dot_vanish h, dot_vanish h]
  ring

lemma hJ_d_vanish {X : Finset ι} {δ : ι → ℝ} (h : Vanish X δ) (c p : ι → ℝ) :
    (hJ X c p δ).d = 0 := by
  rw [hJ_d, dot_vanish h]
  ring

lemma chiJ_d_vanish {X : Finset ι} {δ : ι → ℝ} (h : Vanish X δ) (c p : ι → ℝ) :
    (chiJ X c p δ).d = 0 := by
  rw [chiJ_d, dot_vanish h]
  ring

lemma qv_zero (S : Finset ι) (p : ι → ℝ) : qv S 0 p = 0 := by
  simp [qv, dot]

section Fin

variable [Fintype ι]

lemma blockSet_disjoint (blk : ι → ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (blockSet blk i) (blockSet blk j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  exact h (hx.symm.trans hy)

lemma block_work_disjoint (blk : ι → ℕ) {T j : ℕ} (h : j < T) :
    Disjoint (blockSet blk j) (workSet blk T) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [blockSet, workSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  omega

lemma phiJ_d (q : J2) : (phiJ q).d = dpsi (2 * q.v) * (2 * q.d) := rfl

lemma mJ_d (h χ q : J2) : (mJ h χ q).d = 8 * h.d - 3 * (χ.d * q.v + χ.v * q.d) := rfl

lemma blockJ_d (blk : ι → ℕ) (I : Inst ι) (p δ : ι → ℝ) (j : ℕ) :
    (blockJ blk I p δ j).d = dot (blockSet blk j) p δ -
      2 ^ 18 * (rr ((qj blk I j p δ).v - 1 / 8) * (qj blk I j p δ).d) := by
  have e : (blockJ blk I p δ j).d = 1 / 2 * (2 * dot (blockSet blk j) p δ) -
      2 ^ 18 * (rr ((qj blk I j p δ).v - 1 / 8) * ((qj blk I j p δ).d - 0)) := rfl
  rw [e]; ring

lemma phiJ_of_ge {q : J2} (h : 1 / 2 ≤ q.v) : phiJ q = const 1 := by
  have h1 : (1 : ℝ) ≤ 2 * q.v := by linarith
  apply J2.ext
  · change psi (2 * q.v) = 1; exact psi_of_ge h1
  · change dpsi (2 * q.v) * (2 * q.d) = 0; rw [dpsi_of_ge h1, zero_mul]
  · change ddpsi (2 * q.v) * (2 * q.d) ^ 2 + dpsi (2 * q.v) * (2 * q.s) = 0
    rw [dpsi_of_ge h1, ddpsi_of_ge h1]; ring

lemma phiJ_of_le {q : J2} (h : q.v ≤ 1 / 4) : phiJ q = const 0 := by
  have h1 : 2 * q.v ≤ 1 / 2 := by linarith
  apply J2.ext
  · change psi (2 * q.v) = 0; exact psi_of_le h1
  · change dpsi (2 * q.v) * (2 * q.d) = 0; rw [dpsi_of_le h1, zero_mul]
  · change ddpsi (2 * q.v) * (2 * q.d) ^ 2 + dpsi (2 * q.v) * (2 * q.s) = 0
    rw [dpsi_of_le h1, ddpsi_of_le h1]; ring

lemma dzJ_of_le {q : J2} (h : q.v ≤ 1 / 8) : dzJ q = const 0 := by
  have h1 : q.v - 1 / 8 ≤ 0 := by linarith
  apply J2.ext
  · change 2 ^ 18 * rc (q.v - 1 / 8) = 0; rw [rc_of_nonpos h1, mul_zero]
  · change 2 ^ 18 * (rr (q.v - 1 / 8) * (q.d - 0)) = 0; rw [rr_of_nonpos h1]; ring
  · change 2 ^ 18 * (pos (q.v - 1 / 8) * (q.d - 0) ^ 2 + rr (q.v - 1 / 8) * (q.s - 0)) = 0
    rw [rr_of_nonpos h1, pos_of_nonpos h1]; ring

lemma mJ_chi_zero (h q q' : J2) : mJ h (const 0) q = mJ h (const 0) q' := by
  apply J2.ext <;> simp only [mJ, J2.sub, J2.smul, J2.mul, const] <;> ring

lemma well_bound {W ρ ω g c : ℝ} (hW : 1 < W) (hω : 0 ≤ ω) (hω2 : ω ^ 2 = W) (hρ : 0 < ρ)
    (hρW : ρ ^ 2 * (1 + W) = 1) (hc : |c| ≤ 15) (hc0 : 2 ≤ W → c = 0)
    (h : |W * (32 * ρ + c)| ≤ g * ω) : 1 / 3 ≤ g := by
  have hω1 : 1 < ω := by
    by_contra hh
    push Not at hh
    have : ω ^ 2 ≤ 1 := pow_le_one₀ hω hh
    linarith
  have h' := (abs_le.mp h).2
  rcases lt_or_ge W 2 with hW2 | hW2
  · have hρ2 : 1 / 4 < ρ ^ 2 := by nlinarith
    have hρ1 : 1 / 2 < ρ := by nlinarith
    have hc' := (abs_le.mp hc).1
    have h1 : W * 1 ≤ W * (32 * ρ + c) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ω * ω ≤ g * ω := by nlinarith
    have h3 : ω ≤ g := le_of_mul_le_mul_right h2 (by linarith)
    linarith
  · rw [hc0 hW2, add_zero] at h'
    have h1 : 1 / 4 ≤ (ρ * ω) ^ 2 := by
      rw [mul_pow, hω2]
      nlinarith
    have h2 : 1 / 2 ≤ ρ * ω := by
      have h0 : 0 ≤ ρ * ω := mul_nonneg hρ.le hω
      nlinarith
    have h3 : 16 * ω ≤ g * ω := by
      have e : W * (32 * ρ) = 32 * (ρ * ω) * ω := by rw [← hω2]; ring
      have : 32 * (1 / 2) * ω ≤ 32 * (ρ * ω) * ω :=
        mul_le_mul_of_nonneg_right (by linarith) hω
      linarith
    have h4 : 16 ≤ g := le_of_mul_le_mul_right h3 (by linarith)
    linarith

section Large

variable {blk : ι → ℕ} {T : ℕ} {I : Inst ι}

lemma stage_flat (p : ι → ℝ) {δ : ι → ℝ} (i : ℕ) (hS : Vanish (blockSet blk i) δ)
    (hX : Vanish (workSet blk T) δ) :
    (stage blk T I p δ i).φ.d = 0 ∧ (stage blk T I p δ i).m.d = 0 := by
  have hq : (qj blk I i p δ).d = 0 := qJ_d_vanish hS _ _
  constructor
  · change (phiJ (qj blk I i p δ)).d = 0
    rw [phiJ_d, hq]; ring
  · change (mJ _ _ (qj blk I i p δ)).d = 0
    rw [mJ_d, hq, hJ_d_vanish hX, chiJ_d_vanish hX]; ring

lemma finJ_flat (p : ι → ℝ) {δ : ι → ℝ} (hX : Vanish (workSet blk T) δ) :
    (finJ blk T p δ).d = 0 := by
  change 8 * (hJ _ _ p δ).d = 0
  rw [hJ_d_vanish hX]; ring

lemma blockJ_flat (p : ι → ℝ) {δ : ι → ℝ} (i : ℕ) (hS : Vanish (blockSet blk i) δ) :
    (blockJ blk I p δ i).d = 0 := by
  rw [blockJ_d, dot_vanish hS]
  unfold qj
  rw [qJ_d_vanish hS]; ring

lemma mix_skip (p δ : ι → ℝ) {j : ℕ} (hjT : j < T)
    (hpre : ∀ i, i < j → 1 / 2 ≤ qv (blockSet blk i) (I.u i) p) :
    mixFrom (stage blk T I p δ) (finJ blk T p δ) T 0 =
      mixStep (stage blk T I p δ j).φ (stage blk T I p δ j).m
        (mixFrom (stage blk T I p δ) (finJ blk T p δ) (T - j - 1) (j + 1)) := by
  rw [mixFrom_skip _ _ j T 0 (Nat.zero_le _) (by omega) (fun i _ hi => by
    change phiJ (qj blk I i p δ) = const 1
    apply phiJ_of_ge
    unfold qj; rw [qJ_v]; exact hpre i hi)]
  have e : 0 + T - j = (T - j - 1) + 1 := by omega
  rw [e, mixFrom]

noncomputable def lamCoef (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (p : ι → ℝ) (j : ℕ) : ℝ :=
  2 ^ 18 * rr (qv (blockSet blk j) (I.u j) p - 1 / 8) +
    3 * (1 - psi (2 * qv (blockSet blk j) (I.u j) p)) *
      chiv (workSet blk T) ((2 : ℝ) • I.v j) p -
    2 * dpsi (2 * qv (blockSet blk j) (I.u j) p) *
      ((mixFrom (stage blk T I p 0) (finJ blk T p 0) (T - j - 1) (j + 1)).v -
        (stage blk T I p 0 j).m.v)

lemma block_dir_d (p : ι → ℝ) {δ : ι → ℝ} {j : ℕ} (hjT : j < T)
    (hpre : ∀ i, i < j → 1 / 2 ≤ qv (blockSet blk i) (I.u i) p)
    (hoff : ∀ i, i ≠ j → Vanish (blockSet blk i) δ) (hX : Vanish (workSet blk T) δ) :
    (FJ blk T I p δ).d =
      dot (blockSet blk j) p δ - lamCoef blk T I p j * (qj blk I j p δ).d := by
  have ed : (FJ blk T I p δ).d = (∑ i ∈ Finset.range T, (blockJ blk I p δ i).d) +
      (mixFrom (stage blk T I p δ) (finJ blk T p δ) T 0).d := rfl
  have hsum : ∑ i ∈ Finset.range T, (blockJ blk I p δ i).d = (blockJ blk I p δ j).d := by
    rw [Finset.sum_eq_single j]
    · intro i _ hij
      exact blockJ_flat p i (hoff i hij)
    · intro hj
      exact absurd (Finset.mem_range.mpr hjT) hj
  have hM : (mixFrom (stage blk T I p δ) (finJ blk T p δ) (T - j - 1) (j + 1)).d = 0 :=
    mixFrom_d_zero (finJ_flat p hX) _ _
      (fun i hi => stage_flat p i (hoff i (by omega)) hX)
  have hqv : (qj blk I j p δ).v = qv (blockSet blk j) (I.u j) p := by unfold qj; rw [qJ_v]
  have hmd : (stage blk T I p δ j).m.d =
      -3 * (chiv (workSet blk T) ((2 : ℝ) • I.v j) p * (qj blk I j p δ).d) := by
    change (mJ _ _ (qj blk I j p δ)).d = _
    rw [mJ_d, hJ_d_vanish hX, chiJ_d_vanish hX, chiJ_v]; ring
  have hφd : (stage blk T I p δ j).φ.d =
      dpsi (2 * qv (blockSet blk j) (I.u j) p) * (2 * (qj blk I j p δ).d) := by
    change (phiJ (qj blk I j p δ)).d = _
    rw [phiJ_d, hqv]
  have hφv : (stage blk T I p δ j).φ.v = psi (2 * qv (blockSet blk j) (I.u j) p) :=
    (stage_v blk T I p δ j).1
  have hmv : (stage blk T I p δ j).m.v = (stage blk T I p 0 j).m.v := by
    rw [(stage_v blk T I p δ j).2, (stage_v blk T I p 0 j).2]
  rw [ed, hsum, mix_skip p δ hjT hpre, blockJ_d, hqv]
  simp only [mixStep, J2.add, J2.mul, J2.sub]
  rw [hM, hmd, hφd, hφv, mix_v_indep blk T I p δ 0, hmv]
  unfold lamCoef
  ring

lemma lam_ge (hI : I.Ok blk T) (p : ι → ℝ) {j : ℕ}
    (hcase : (qv (blockSet blk j) (I.u j) p ≤ 1 / 4 ∧
        nsq (workSet blk T) (p - (2 : ℝ) • I.v j) ≤ 1) ∨
      1 / 4 < qv (blockSet blk j) (I.u j) p) : 3 ≤ lamCoef blk T I p j := by
  have h1 := abs_le.mp (mix_stage_bound hI p 0 (T - j - 1) (j + 1)).1
  have h2 := abs_le.mp (stage_ok hI p 0 j).mv
  change -67 ≤ _ - 8 * hv (workSet blk T) 0 p ∧ _ - 8 * hv (workSet blk T) 0 p ≤ 67 at h2
  have hrr := rr_nonneg (qv (blockSet blk j) (I.u j) p - 1 / 8)
  have hχ0 := chiv_nonneg (workSet blk T) ((2 : ℝ) • I.v j) p
  have hψ1 := psi_le_one (2 * qv (blockSet blk j) (I.u j) p)
  unfold lamCoef
  rcases hcase with ⟨hq, hW⟩ | hq
  · have e1 : dpsi (2 * qv (blockSet blk j) (I.u j) p) = 0 := dpsi_of_le (by linarith)
    have e2 : psi (2 * qv (blockSet blk j) (I.u j) p) = 0 := psi_of_le (by linarith)
    have e3 := chiv_of_le (workSet blk T) ((2 : ℝ) • I.v j) p hW
    rw [e1, e2, e3]
    linarith
  · have e1 : (1 : ℝ) / 128 ≤ rr (qv (blockSet blk j) (I.u j) p - 1 / 8) := by
      have := rr_mono (by linarith : (1 : ℝ) / 8 ≤ qv (blockSet blk j) (I.u j) p - 1 / 8)
      rw [rr_of_nonneg (by norm_num)] at this
      linarith
    have d0 := dpsi_nonneg (2 * qv (blockSet blk j) (I.u j) p)
    have d1 := dpsi_le (2 * qv (blockSet blk j) (I.u j) p)
    have e2 : 0 ≤ 3 * (1 - psi (2 * qv (blockSet blk j) (I.u j) p)) *
        chiv (workSet blk T) ((2 : ℝ) • I.v j) p :=
      mul_nonneg (by linarith) hχ0
    have e3 : dpsi (2 * qv (blockSet blk j) (I.u j) p) *
        ((mixFrom (stage blk T I p 0) (finJ blk T p 0) (T - j - 1) (j + 1)).v -
          (stage blk T I p 0 j).m.v) ≤ 5 * 134 := by
      have hx : (mixFrom (stage blk T I p 0) (finJ blk T p 0) (T - j - 1) (j + 1)).v -
          (stage blk T I p 0 j).m.v ≤ 134 := by linarith [h1.2, h2.1]
      rcases le_or_gt 0 ((mixFrom (stage blk T I p 0) (finJ blk T p 0) (T - j - 1) (j + 1)).v -
          (stage blk T I p 0 j).m.v) with hs | hs
      · exact mul_le_mul d1 hx hs (by norm_num)
      · have := mul_nonpos_of_nonneg_of_nonpos d0 hs.le
        linarith
    linarith

lemma large_block (hI : I.Ok blk T)
    (hunit : ∀ j, j < T → nsq (blockSet blk j) (I.u j) = 1) (p : ι → ℝ) {j : ℕ} (hjT : j < T)
    (hpre : ∀ i, i < j → 1 / 2 ≤ qv (blockSet blk i) (I.u i) p)
    (hqj : qv (blockSet blk j) (I.u j) p < 1 / 2)
    (hcase : (qv (blockSet blk j) (I.u j) p ≤ 1 / 4 ∧
        nsq (workSet blk T) (p - (2 : ℝ) • I.v j) ≤ 1) ∨
      1 / 4 < qv (blockSet blk j) (I.u j) p) {g : ℝ}
    (hg : ∀ δ, |(FJ blk T I p δ).d| ≤ g * Real.sqrt (nsq Finset.univ δ)) : 1 / 3 ≤ g := by
  have hΛ := lam_ge hI p hcase
  have hu1 := hunit j hjT
  have hoff : ∀ a : ι → ℝ, ∀ i, i ≠ j → Vanish (blockSet blk i) (msk (blockSet blk j) a) :=
    fun a i hij => msk_vanish (blockSet_disjoint blk hij) a
  have hXv : ∀ a : ι → ℝ, Vanish (workSet blk T) (msk (blockSet blk j) a) :=
    fun a => msk_vanish (block_work_disjoint blk hjT).symm a
  have hN := nsq_nonneg (blockSet blk j) p
  have hr := rv_pos (blockSet blk j) p
  have hrsq := rv_sq (blockSet blk j) p
  have hnn : Real.sqrt (nsq (blockSet blk j) p) ^ 2 = nsq (blockSet blk j) p := Real.sq_sqrt hN
  have du := block_dir_d (I := I) p hjT hpre (hoff (I.u j)) (hXv (I.u j))
  have dz := block_dir_d (I := I) p hjT hpre (hoff p) (hXv p)
  have gu := hg (msk (blockSet blk j) (I.u j))
  have gz := hg (msk (blockSet blk j) p)
  rw [nsq_univ_msk, hu1, Real.sqrt_one, mul_one, du] at gu
  rw [nsq_univ_msk, dz] at gz
  unfold qj at gu gz
  rw [qJ_d, dot_msk, dot_msk, dot_self, hu1, dot_comm (blockSet blk j) p (I.u j)] at gu
  rw [qJ_d, dot_msk, dot_msk, dot_self] at gz
  have hqn : qv (blockSet blk j) (I.u j) p ^ 2 ≤
      Real.sqrt (nsq (blockSet blk j) p) ^ 2 * rv (blockSet blk j) p ^ 2 := by
    unfold qv
    rw [hnn, mul_pow]
    have := dot_sq_le (blockSet blk j) (I.u j) p
    rw [hu1, one_mul] at this
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  refine radial_bound (lam := 1) (Lam := lamCoef blk T I p j)
    (q := qv (blockSet blk j) (I.u j) p) (s := dot (blockSet blk j) (I.u j) p)
    (r := rv (blockSet blk j) p) (n := Real.sqrt (nsq (blockSet blk j) p)) one_pos
    (by linarith) hqj hr (by rw [hnn]; exact hrsq) (Real.sqrt_nonneg _) rfl hqn ?_ ?_
  · have e : 1 * dot (blockSet blk j) (I.u j) p - lamCoef blk T I p j * rv (blockSet blk j) p *
        (1 - qv (blockSet blk j) (I.u j) p ^ 2) =
        dot (blockSet blk j) (I.u j) p - lamCoef blk T I p j * (1 * rv (blockSet blk j) p -
          dot (blockSet blk j) (I.u j) p * rv (blockSet blk j) p ^ 3 *
            dot (blockSet blk j) (I.u j) p) := by
      unfold qv; ring
    rw [e]
    exact gu
  · have e : 1 * Real.sqrt (nsq (blockSet blk j) p) ^ 2 - lamCoef blk T I p j *
        qv (blockSet blk j) (I.u j) p * rv (blockSet blk j) p ^ 2 =
        nsq (blockSet blk j) p - lamCoef blk T I p j * (dot (blockSet blk j) (I.u j) p *
          rv (blockSet blk j) p - dot (blockSet blk j) (I.u j) p * rv (blockSet blk j) p ^ 3 *
            nsq (blockSet blk j) p) := by
      rw [hnn]
      unfold qv
      linear_combination (-(lamCoef blk T I p j * dot (blockSet blk j) (I.u j) p *
        rv (blockSet blk j) p)) * hrsq
    rw [e]
    exact gz

theorem large_gradient (hI : I.Ok blk T)
    (hunit : ∀ j, j < T → nsq (blockSet blk j) (I.u j) = 1) (p : ι → ℝ)
    (hex : ∃ j, j < T ∧ qv (blockSet blk j) (I.u j) p < 1 / 2) {g : ℝ}
    (hg : ∀ δ, |(FJ blk T I p δ).d| ≤ g * Real.sqrt (nsq Finset.univ δ)) : 1 / 3 ≤ g := by
  classical
  let j := Nat.find hex
  obtain ⟨hjT, hqj⟩ : j < T ∧ qv (blockSet blk j) (I.u j) p < 1 / 2 := Nat.find_spec hex
  have hpre : ∀ i, i < j → 1 / 2 ≤ qv (blockSet blk i) (I.u i) p := by
    intro i hi
    by_contra hh
    push Not at hh
    exact Nat.find_min hex hi ⟨hi.trans hjT, hh⟩
  set S := blockSet blk j with hS
  set X := workSet blk T with hX
  set u := I.u j with hu
  set c := (2 : ℝ) • I.v j with hc
  have hqv : ∀ δ, (qj blk I j p δ).v = qv S u p := fun δ => by unfold qj; rw [qJ_v]
  rcases le_or_gt (qv S u p) (1 / 4) with hq4 | hq4
  · rcases le_or_gt (nsq X (p - c)) 1 with hW | hW
    · exact large_block hI hunit p hjT hpre hqj (Or.inl ⟨hq4, hW⟩) hg
    · let δ := msk X (p - c)
      have hoffS : ∀ i, i < T → Vanish (blockSet blk i) δ := fun i hi =>
        msk_vanish (block_work_disjoint blk hi) _
      have hφ : (stage blk T I p δ j).φ = const 0 := by
        change phiJ (qj blk I j p δ) = const 0
        exact phiJ_of_le (by rw [hqv]; exact hq4)
      have ed : (FJ blk T I p δ).d = (∑ i ∈ Finset.range T, (blockJ blk I p δ i).d) +
          (mixFrom (stage blk T I p δ) (finJ blk T p δ) T 0).d := rfl
      have hsum : ∑ i ∈ Finset.range T, (blockJ blk I p δ i).d = 0 :=
        Finset.sum_eq_zero fun i hi => blockJ_flat p i (hoffS i (Finset.mem_range.mp hi))
      have hW' : dot X (p - c) δ = nsq X (p - c) := by rw [dot_msk, dot_self]
      have hmd : (stage blk T I p δ j).m.d = nsq X (p - c) * (32 * rv X (p - c) +
          3 * dpsi (1 / 2 * nsq X (p - c)) * qv S u p) := by
        change (mJ _ _ (qj blk I j p δ)).d = _
        rw [mJ_d, hJ_d, chiJ_d, hW', hqv, qj, qJ_d_vanish (hoffS j hjT)]
        ring
      have hfd : (FJ blk T I p δ).d = nsq X (p - c) * (32 * rv X (p - c) +
          3 * dpsi (1 / 2 * nsq X (p - c)) * qv S u p) := by
        rw [ed, hsum, mix_skip p δ hjT hpre, hφ, mixStep_const_zero, hmd, zero_add]
      have hgδ := hg δ
      rw [hfd, nsq_univ_msk] at hgδ
      have hqabs := abs_qv_le S u p (hI.hu j)
      have hd0 := dpsi_nonneg (1 / 2 * nsq X (p - c))
      have hd1 := dpsi_le (1 / 2 * nsq X (p - c))
      refine well_bound hW (Real.sqrt_nonneg _) (Real.sq_sqrt (nsq_nonneg _ _)) (rv_pos X (p - c))
        (rv_sq X (p - c)) (c := 3 * dpsi (1 / 2 * nsq X (p - c)) * qv S u p) ?_ ?_ hgδ
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg hd0]
        have : 3 * dpsi (1 / 2 * nsq X (p - c)) * |qv S u p| ≤ 3 * 5 * 1 :=
          mul_le_mul (by linarith) hqabs (abs_nonneg _) (by norm_num)
        linarith
      · intro h2
        rw [dpsi_of_ge (by linarith)]
        ring
  · exact large_block hI hunit p hjT hpre hqj (Or.inr hq4) hg

end Large

def _root_.LongTails.Proofs.BitBudgetInstance.Inst.zeroU (I : Inst ι) (j : ℕ) : Inst ι := ⟨Function.update I.u j 0, I.v⟩

def _root_.LongTails.Proofs.BitBudgetInstance.Inst.zeroV (I : Inst ι) (j : ℕ) : Inst ι := ⟨I.u, Function.update I.v j 0⟩

theorem FJ_congr_u (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (j : ℕ) (p δ : ι → ℝ)
    (hq : qv (blockSet blk j) (I.u j) p ≤ 1 / 8)
    (hW : 2 ≤ nsq (workSet blk T) (p - (2 : ℝ) • I.v j)) :
    FJ blk T I p δ = FJ blk T (I.zeroU j) p δ := by
  have hne : ∀ i, i ≠ j → (I.zeroU j).u i = I.u i := fun i hi => Function.update_of_ne hi _ _
  have hj : (I.zeroU j).u j = 0 := Function.update_self _ _ _
  have hb : ∀ i, blockJ blk I p δ i = blockJ blk (I.zeroU j) p δ i := by
    intro i
    by_cases hi : i = j
    · subst hi
      unfold blockJ
      rw [dzJ_of_le (q := qj blk I i p δ) (by unfold qj; rw [qJ_v]; exact hq),
        dzJ_of_le (q := qj blk (I.zeroU i) i p δ)
          (by unfold qj; rw [qJ_v, hj, qv_zero]; norm_num)]
    · unfold blockJ qj
      rw [hne i hi]
  have hs : ∀ i, stage blk T I p δ i = stage blk T (I.zeroU j) p δ i := by
    intro i
    by_cases hi : i = j
    · subst hi
      unfold stage
      have hv' : (I.zeroU i).v i = I.v i := rfl
      rw [hv', chiJ_of_ge _ _ p δ hW,
        phiJ_of_le (q := qj blk I i p δ) (by unfold qj; rw [qJ_v]; linarith),
        phiJ_of_le (q := qj blk (I.zeroU i) i p δ)
          (by unfold qj; rw [qJ_v, hj, qv_zero]; norm_num),
        mJ_chi_zero _ (qj blk I i p δ) (qj blk (I.zeroU i) i p δ)]
    · unfold stage qj
      rw [hne i hi]
      rfl
  unfold FJ
  rw [show blockJ blk I p δ = blockJ blk (I.zeroU j) p δ from funext hb,
    show stage blk T I p δ = stage blk T (I.zeroU j) p δ from funext hs]

theorem FJ_congr_v (blk : ι → ℕ) (T : ℕ) (I : Inst ι) (j : ℕ) (hj : 0 < j) (p δ : ι → ℝ)
    (hq : qv (blockSet blk (j - 1)) (I.u (j - 1)) p ≤ 1 / 4) :
    FJ blk T I p δ = FJ blk T (I.zeroV j) p δ := by
  have hs : ∀ i, i ≠ j → stage blk T I p δ i = stage blk T (I.zeroV j) p δ i := by
    intro i hi
    unfold stage
    have hv' : (I.zeroV j).v i = I.v i := Function.update_of_ne hi _ _
    rw [hv']
    rfl
  have h0 : (stage blk T I p δ (j - 1)).φ = const 0 := by
    change phiJ (qj blk I (j - 1) p δ) = const 0
    exact phiJ_of_le (by unfold qj; rw [qJ_v]; exact hq)
  have hb : blockJ blk I p δ = blockJ blk (I.zeroV j) p δ := rfl
  unfold FJ
  rw [hb, mixFrom_congr_cut _ j hs h0 T 0 hj]

end Fin

end LongTails.Proofs.BitBudgetStationarity
