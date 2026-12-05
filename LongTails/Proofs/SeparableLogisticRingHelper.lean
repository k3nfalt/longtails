import LongTails.Proofs.SeparableLogisticRingFiring
import LongTails.Proofs.SeparableLogisticCopiedHelper
import Mathlib.LinearAlgebra.Matrix.Gershgorin

open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticHelper (make)
open LongTails.Proofs.SeparableLogisticSimplexParameters (mean mean_bound centered_sum)
open LongTails.Proofs.SeparableLogisticCopiedHelper (level level_bounds mean_abs centered_abs)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticRingHelper

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma off_sum {G : ι → ι → ℝ} {f σ : ℝ} (hG : Coupled G f σ) (j : ι) :
    ∑ i ∈ Finset.univ.erase j, |G j i| = σ := by
  have h1 : ∑ i ∈ Finset.univ.erase j, |G j i| = ∑ i ∈ Finset.univ.erase j, -G j i :=
    Finset.sum_congr rfl fun i hi => abs_of_nonpos (off_nonpos hG.linked (Finset.ne_of_mem_erase hi))
  have h2 := Finset.sum_erase_add Finset.univ (fun i => -G j i) (Finset.mem_univ j)
  simp only [Finset.sum_neg_distrib] at h2
  rw [hG.sum, hG.diag] at h2
  rw [h1, Finset.sum_neg_distrib]
  linarith

lemma off_sum_le {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (j : ι) :
    ∑ i ∈ Finset.univ.erase j, |G j i| ≤ σ := by
  have h1 : ∑ i ∈ Finset.univ.erase j, |G j i| = ∑ i ∈ Finset.univ.erase j, -G j i :=
    Finset.sum_congr rfl fun i hi => abs_of_nonpos (off_nonpos hG (Finset.ne_of_mem_erase hi))
  have h2 := Finset.sum_erase_add Finset.univ (fun i => -G j i) (Finset.mem_univ j)
  simp only [Finset.sum_neg_distrib] at h2
  rw [hG.diag] at h2
  rw [h1, Finset.sum_neg_distrib]
  linarith [hG.sum j]

omit [DecidableEq ι] in
lemma row_sum {G : ι → ι → ℝ} {f σ : ℝ} (hG : Coupled G f σ) (i : ι) :
    ∑ j, G j i = 1-σ := by
  simp_rw [hG.symm _ i]
  exact hG.sum i

lemma solve {G : ι → ι → ℝ} {f σ : ℝ} (hG : Linked G f σ) (hσ : σ < 1) (c : ι → ℝ) :
    ∃ x : ι → ℝ, (∀ i, ∑ j, x j * G j i = c i) ∧
      ∀ M, (∀ i, |c i| ≤ M) → ∀ i, |x i| ≤ M/(1-σ) := by
  let A : Matrix ι ι ℝ := Matrix.of fun i j => G j i
  have hdet : A.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro k
    simp only [A, Matrix.of_apply, Real.norm_eq_abs, hG.diag, abs_one]
    simp_rw [hG.symm _ k]
    exact (off_sum_le hG k).trans_lt hσ
  let x := A⁻¹.mulVec c
  have hx : A.mulVec x = c := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  have heq (i : ι) : ∑ j, x j * G j i = c i := by
    have := congrFun hx i
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨x, heq, fun M hM i => ?_⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|) ⟨i, Finset.mem_univ i⟩
  have hs : 0 < 1-σ := by linarith
  have hsplit := Finset.sum_erase_add Finset.univ (fun j => x j * G j k) (Finset.mem_univ k)
  rw [heq k, hG.diag, mul_one] at hsplit
  have hrest : |∑ j ∈ Finset.univ.erase k, x j * G j k| ≤ |x k| * σ := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase k, |x j * G j k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, |x k| * |G k j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, hG.symm j k]
        exact mul_le_mul_of_nonneg_right (hk j (Finset.mem_univ j)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (off_sum_le hG k) (abs_nonneg _)
  have hxk : |x k| ≤ M + |x k| * σ := by
    have h1 : x k = c k - ∑ j ∈ Finset.univ.erase k, x j * G j k := by linarith
    calc
      |x k| = |c k - ∑ j ∈ Finset.univ.erase k, x j * G j k| := congrArg abs h1
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (hM k) hrest)
  rw [le_div_iff₀ hs]
  nlinarith [hk i (Finset.mem_univ i), abs_nonneg (x i)]

set_option maxHeartbeats 1600000 in
lemma ring_helper {G : ι → ι → ℝ} {f σ s g N D : ℝ} (hG : Coupled G f σ) (hs : s = 1-σ)
    (u : E) (v : ι → E) (z : ι → ℝ)
    (hr : 1 ≤ (Fintype.card ι : ℝ)) (hN : 1 ≤ N)
    (hρ : 0 < s-(Fintype.card ι : ℝ)*g^2) (hD : 2*D ≤ s) (hDg : 8*D < g^2)
    (hfit : g^2+(Fintype.card ι : ℝ)*(g^2+(s+2*D)/N)^2/(s-(Fintype.card ι : ℝ)*g^2)+16*D^2/s ≤ 1)
    (hu : ‖u‖=1) (ho : ∀ j, ⟪u,v j⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=G j i-g^2)
    (hz : (∑ i, |z i|) ≤ D) :
    ∃ t d : ι → ℝ, (∀ i, 0 ≤ t i) ∧ ‖make u v t g‖ ≤ 1 ∧
      (∀ i, ⟪make u v t g,g • u+v i⟫=(2*z i-s)/N) ∧
      (∀ i, ⟪(1/2 : ℝ) • ((∑ j : ι, (g • u+v j))+N • make u v t g),g • u+v i⟫=z i) ∧
      N*g^2/2 ≤ ⟪(1/2 : ℝ) • ((∑ j : ι, (g • u+v j))+N • make u v t g),make u v t g⟫ ∧
      (∀ i, |d i| ≤ 2/N) ∧
      ∀ i, ⟪make u v t g-∑ j, d j • (g • u+v j),g • u+v i⟫=0 := by
  have hr' : 0 < Fintype.card ι := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hr
  have hrp : (0:ℝ) < Fintype.card ι := by linarith
  have hNp : 0 < N := by linarith
  have hsp : 0 < s := by nlinarith only [hρ, mul_nonneg hrp.le (sq_nonneg g)]
  have hσ : σ < 1 := by linarith only [hsp, hs]
  have hD0 : 0 ≤ D := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (z j))).trans hz
  set r := (Fintype.card ι : ℝ) with hrdef
  set ρ := s-r*g^2 with hρdef
  set L := level s g N z with hLdef
  have hLρ : L*ρ = g^2+(s-2*mean z)/N := div_mul_cancel₀ _ hρ.ne'
  let c := fun i => 2*(z i-mean z)/N
  obtain ⟨x, hx, hxb⟩ := solve hG.linked hσ c
  have hcb (i : ι) : |c i| ≤ 4*D/N := by
    dsimp only [c]
    rw [abs_div, abs_of_pos hNp, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ hNp.le
    linarith [centered_abs hr hz i]
  have hxs (i : ι) : |x i| ≤ 4*D/N/s := by
    have := hxb _ hcb i
    rwa [← hs] at this
  have hN1 : 4*D/N ≤ 4*D := div_le_self (by positivity) hN
  have hxs' (i : ι) : |x i| ≤ 4*D/s := (hxs i).trans (div_le_div_of_nonneg_right hN1 hsp.le)
  have hcsum : ∑ i, c i = 0 := by
    dsimp only [c]
    rw [← Finset.sum_div, ← Finset.mul_sum, centered_sum hr', mul_zero, zero_div]
  have hxsum : ∑ i, x i = 0 := by
    have h1 : ∑ i, c i = ∑ j, x j * (1-σ) := by
      simp_rw [← hx]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hG.sum]
    rw [hcsum, ← Finset.sum_mul, ← hs] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hsp.ne'
  let t := fun i => L-x i
  have htsum : ∑ i, t i = r*L := by
    dsimp only [t]
    rw [Finset.sum_sub_distrib, hxsum]
    simp [hrdef]
  let y := fun i => g • u+v i
  let h := make u v t g
  have hor (k : ι) : ⟪v k,u⟫ = 0 := (real_inner_comm _ _).trans (ho k)
  have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hY (j i : ι) : ⟪y j,y i⟫ = G j i := by
    simp only [y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ho, hor, hv, huu]
    ring
  have hhu : ⟪h,u⟫ = g := by
    simp only [h, make, inner_sub_left, sum_inner, real_inner_smul_left, hor, huu]
    simp
  have hhv (i : ι) : ⟪h,v i⟫ = -(L*s-c i)+g^2*(r*L) := by
    simp only [h, make, inner_sub_left, sum_inner, real_inner_smul_left, ho, hv]
    have h1 : ∑ j, t j*(G j i-g^2) = (L*s-c i)-g^2*(r*L) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, htsum]
      have h2 : ∑ j, t j*G j i = L*s-c i := by
        dsimp only [t]
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, row_sum hG i, hx i, hs]
      rw [h2]; ring
    rw [h1]; ring
  have hcz (i : ι) : c i-(s-2*mean z)/N = (2*z i-s)/N := by dsimp only [c]; field_simp; ring
  have hcross (i : ι) : ⟪h,y i⟫ = (2*z i-s)/N := by
    change ⟪h,g • u+v i⟫ = _
    rw [inner_add_right, real_inner_smul_right, hhu, hhv, ← hcz]
    have : L*s-g^2*(r*L) = L*ρ := by rw [hρdef]; ring
    linarith [hLρ]
  let Q := ∑ i, x i*c i
  have hQ0 : 0 ≤ Q := by
    have h1 : Q = ⟪∑ j, x j • y j,∑ i, x i • y i⟫ := by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right, sum_inner, ← hx i]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_left, hY]
    rw [h1]
    exact real_inner_self_nonneg
  have hcl1 : ∑ i, |c i| ≤ 4*D/N := by
    have hm := mean_bound hz
    rw [← hrdef, le_div_iff₀ hrp] at hm
    have h1 : ∑ i, |z i-mean z| ≤ 2*D := by
      calc
        _ ≤ ∑ i, (|z i|+|mean z|) := Finset.sum_le_sum fun i _ => abs_sub _ _
        _ = (∑ i, |z i|)+r * |mean z| := by rw [Finset.sum_add_distrib]; simp [hrdef]
        _ ≤ _ := by linarith
    have h2 (i : ι) : |c i| = 2*|z i-mean z|/N := by
      dsimp only [c]
      rw [abs_div, abs_of_pos hNp, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    simp_rw [h2]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ hNp.le
    linarith
  have hQ : Q ≤ 16*D^2/s := by
    calc
      Q ≤ ∑ i, 4*D/s*|c i| := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ |x i*c i| := le_abs_self _
          _ = |x i| * |c i| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right (hxs' i) (abs_nonneg _)
      _ = 4*D/s*∑ i, |c i| := by rw [Finset.mul_sum]
      _ ≤ 4*D/s*(4*D) := mul_le_mul_of_nonneg_left (hcl1.trans hN1) (by positivity)
      _ = _ := by ring
  have hnorm : ‖h‖^2 = g^2+r*L^2*ρ+Q := by
    have h1 : ‖h‖^2 = g*⟪h,u⟫-∑ i, t i*⟪h,v i⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have e : h = g • u-∑ i, t i • v i := rfl
      calc
        ⟪h,h⟫ = ⟪h,g • u-∑ i, t i • v i⟫ := congrArg (fun w => ⟪h,w⟫) e
        _ = _ := by
          rw [inner_sub_right, real_inner_smul_right, inner_sum]
          simp_rw [real_inner_smul_right]
    have h2 (i : ι) : t i*⟪h,v i⟫ = -((L-x i)*(L*ρ-c i)) := by
      rw [hhv]
      dsimp only [t]
      rw [hρdef]; ring
    rw [h1, hhu]
    simp_rw [h2]
    rw [Finset.sum_neg_distrib]
    have h3 : ∑ i, (L-x i)*(L*ρ-c i) = r*L^2*ρ+Q := by
      have h4 (i : ι) : (L-x i)*(L*ρ-c i) = L^2*ρ-L*c i-L*ρ*x i+x i*c i := by ring
      have s1 : ∑ i, L*c i = 0 := by rw [← Finset.mul_sum, hcsum, mul_zero]
      have s2 : ∑ i, L*ρ*x i = 0 := by rw [← Finset.mul_sum, hxsum, mul_zero]
      have s3 : ∑ _i : ι, L^2*ρ = r*(L^2*ρ) := by simp [hrdef]
      change _ = r*L^2*ρ+∑ i, x i*c i
      simp_rw [h4]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, s1, s2, s3]
      ring
    rw [h3]; ring
  obtain ⟨hlo, hhi⟩ := level_bounds hr hN hρ hD hz
  rw [← hrdef, ← hρdef, ← hLdef] at hlo hhi
  have hq0 : 0 ≤ L := (div_nonneg (sq_nonneg g) hρ.le).trans hlo
  have hρ1 : ρ ≤ 1 := by
    obtain ⟨i0⟩ := Fintype.card_pos_iff.mp hr'
    have hσ0 : 0 ≤ σ := by
      rw [← off_sum hG i0]
      exact Finset.sum_nonneg fun i _ => abs_nonneg _
    rw [hρdef]
    nlinarith only [mul_nonneg hrp.le (sq_nonneg g), hσ0, hs]
  have hmain : r*L^2*ρ ≤ r*(g^2+(s+2*D)/N)^2/ρ := by
    have hsq := pow_le_pow_left₀ hq0 hhi 2
    rw [div_pow] at hsq
    calc
      _ ≤ r*((g^2+(s+2*D)/N)^2/ρ^2)*ρ := by gcongr
      _ = _ := by field_simp
  have hle : ‖h‖ ≤ 1 := by
    have : ‖h‖^2 ≤ 1 := by rw [hnorm]; linarith only [hmain, hfit, hQ]
    nlinarith only [norm_nonneg h, this]
  have htpos (i : ι) : 0 ≤ t i := by
    have hρs : ρ ≤ s := by rw [hρdef]; nlinarith only [mul_nonneg hrp.le (sq_nonneg g)]
    have hgl : g^2/s ≤ g^2/ρ := div_le_div_of_nonneg_left (sq_nonneg g) hρ hρs
    have h4 : 4*D/s ≤ g^2/s := div_le_div_of_nonneg_right (by linarith only [hDg, hD0]) hsp.le
    have := (abs_le.mp (hxs' i)).2
    dsimp only [t]
    linarith only [this, hlo, hgl, h4]
  have hrows (i : ι) : ⟪∑ j : ι,y j,y i⟫ = s := by
    rw [sum_inner]
    simp_rw [hY]
    rw [row_sum hG i, hs]
  let c' := fun i => (2*z i-s)/N
  obtain ⟨d, hd, hdb⟩ := solve hG.linked hσ c'
  have hc'b (i : ι) : |c' i| ≤ (2*D+s)/N := by
    dsimp only [c']
    rw [abs_div, abs_of_pos hNp]
    apply div_le_div_of_nonneg_right _ hNp.le
    have hzi : |z i| ≤ D :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)).trans hz
    rw [abs_le] at hzi ⊢
    constructor <;> linarith
  refine ⟨t, d, htpos, hle, hcross, fun i => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · change ⟪(1/2 : ℝ) • ((∑ j : ι, y j)+N • h),y i⟫ = z i
    rw [real_inner_smul_left, inner_add_left, hrows, real_inner_smul_left, hcross]
    field_simp; ring
  · change N*g^2/2 ≤ ⟪(1/2 : ℝ) • ((∑ j : ι, y j)+N • h),h⟫
    have hsumh : ⟪∑ j : ι,y j,h⟫ = ∑ j, (2*z j-s)/N := by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm]; exact hcross j
    have hm := abs_le.mp (mean_abs hr hz)
    have hω : 0 ≤ (s-2*mean z)/N := div_nonneg (by linarith) hNp.le
    have hNω : N*((s-2*mean z)/N) = s-2*mean z := by field_simp
    have hsumz : (∑ j, (2*z j-s)/N) = -(r*((s-2*mean z)/N)) := by
      have hmz : (∑ j, z j) = r*mean z := by
        unfold mean; rw [← hrdef]; field_simp
      have hconst : ∑ _j : ι, s = r*s := by simp [hrdef]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hmz, hconst]
      field_simp; ring
    have hkey : r*((s-2*mean z)/N) ≤ N*(r*L^2*ρ) := by
      set ω := (s-2*mean z)/N with hωdef
      have h1 : L^2*ρ*ρ = (g^2+ω)^2 := by rw [← hLρ]; ring
      have hNg : g^2 ≤ N*g^2 := by nlinarith only [hN, sq_nonneg g]
      have hrg : 0 ≤ r*g^2 := mul_nonneg hrp.le (sq_nonneg g)
      have hρle : ρ ≤ N*ω+2*N*g^2 := by
        have e : ρ = s-r*g^2 := hρdef
        linarith only [hNω, e, hm.2, hDg, hNg, hrg, sq_nonneg g]
      have h2 : ω*ρ ≤ N*(g^2+ω)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hρle hω, mul_nonneg hNp.le (sq_nonneg (g^2))]
      have h3 : ω ≤ N*(L^2*ρ) := by
        rw [← mul_le_mul_iff_left₀ hρ]
        calc
          _ ≤ N*(g^2+ω)^2 := h2
          _ = _ := by rw [← h1]; ring
      nlinarith only [mul_le_mul_of_nonneg_left h3 hrp.le]
    rw [real_inner_smul_left, inner_add_left, hsumh, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hnorm, hsumz]
    nlinarith only [hkey, mul_nonneg hNp.le hQ0]
  · have := hdb _ hc'b i
    rw [← hs] at this
    apply this.trans
    rw [div_div, div_le_div_iff₀ (mul_pos hNp hsp) hNp]
    nlinarith only [hD, hsp, hNp, mul_pos hNp hsp, mul_nonneg hNp.le (sub_nonneg.mpr hD)]
  · change ⟪h-∑ j, d j • y j,y i⟫ = 0
    rw [inner_sub_left, sum_inner, hcross]
    simp_rw [real_inner_smul_left, hY]
    rw [hd i, sub_self]

lemma weighted_helper {G : ι → ι → ℝ} {f σ g D ρ V : ℝ} (hG : Linked G f σ) (hσ : σ < 1)
    (hDσ : 2*D ≤ 1-σ) (hg1 : g^2 < 1)
    (hlow1 : ∀ i j, i ≠ j → -(1-2*g^2) ≤ G j i)
    (s t0 : ι → ℝ) (hs : ∀ i, ∑ j, G j i = s i) (hs1 : ∀ i, s i ≤ 1)
    (hρ : 0 < ρ) (hρle : ∀ i, ρ ≤ s i-(Fintype.card ι : ℝ)*g^2)
    (u : E) (v : ι → E) (z : ι → ℝ)
    (hu : ‖u‖=1) (ho : ∀ j, ⟪u,v j⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=G j i-g^2)
    (hzp : ∀ i, 0 ≤ z i) (hz : (∑ i, |z i|) ≤ D) (hsD : ∀ i, 2*D ≤ s i)
    (hbase : ∀ i, ∑ j, t0 j*(G j i-g^2) = g^2+s i)
    (ht0 : ∀ i, 2*D/ρ ≤ t0 i)
    (hfit : g^2+∑ i, (t0 i+2*D/ρ)*(g^2+s i) ≤ 1)
    (hbig : 2*(V+6*D)+∑ i, s i ≤ g^2+∑ i, (t0 i-2*D/ρ)*(g^2+s i-2*D)) :
    ∃ t d : ι → ℝ, (∀ i, 0 ≤ t i) ∧ ‖make u v t g‖ ≤ 1 ∧
      (∀ i, |⟪make u v t g,g • u+v i⟫| ≤ 1) ∧
      (∀ i, ⟪(1/2 : ℝ) • ((∑ j : ι, (g • u+v j))+make u v t g),g • u+v i⟫=z i) ∧
      V+6*D ≤ ⟪(1/2 : ℝ) • ((∑ j : ι, (g • u+v j))+make u v t g),make u v t g⟫ ∧
      (∀ i, |d i| ≤ 2) ∧
      ∀ i, ⟪make u v t g-∑ j, d j • (g • u+v j),g • u+v i⟫=0 := by
  have hD0 : 0 ≤ D := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (z j))).trans hz
  have hzD (i : ι) : z i ≤ D := by
    have := (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)).trans hz
    rwa [abs_of_nonneg (hzp i)] at this
  have hk : 0 < 1-g^2 := by linarith only [hg1]
  set r := (Fintype.card ι : ℝ) with hrdef
  let G' : ι → ι → ℝ := fun j i => (G j i-g^2)/(1-g^2)
  have hrow (j : ι) : ∑ i, G j i = s j := by
    simp_rw [hG.symm j _]; exact hs j
  have hG' : Linked G' 0 (1-ρ/(1-g^2)) :=
    { diag := fun i => by dsimp only [G']; rw [hG.diag]; exact div_self hk.ne'
      symm := fun i j => by dsimp only [G']; rw [hG.symm i j]
      low := fun i j h => by
        dsimp only [G']
        rw [neg_zero]
        apply div_nonpos_of_nonpos_of_nonneg _ hk.le
        linarith only [hG.low i j h,hG.pos,sq_nonneg g]
      bound := fun i j => by
        dsimp only [G']
        rw [abs_div,abs_of_pos hk,div_le_one hk,abs_le]
        by_cases h : i=j
        · subst h; rw [hG.diag]; constructor <;> linarith only [hk]
        · constructor
          · linarith only [hlow1 i j h]
          · linarith only [hG.low i j h,hG.pos,sq_nonneg g]
      sum := fun j => by
        dsimp only [G']
        rw [← Finset.sum_div,Finset.sum_sub_distrib,hrow j]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [sub_sub_cancel]
        exact div_le_div_of_nonneg_right (hρle j) hk.le
      pos := le_rfl
      cap := by linarith only [div_pos hρ hk] }
  have hσ' : 1-ρ/(1-g^2) < 1 := by linarith only [div_pos hρ hk]
  obtain ⟨x,hx,hxb⟩ := solve hG' hσ' (fun i => -(2*z i)/(1-g^2))
  have hxeq (i : ι) : ∑ j, x j*(G j i-g^2) = -(2*z i) := by
    have := hx i
    dsimp only [G'] at this
    simp_rw [← mul_div_assoc] at this
    rw [← Finset.sum_div] at this
    exact (div_left_inj' hk.ne').mp this
  have hxabs (i : ι) : |x i| ≤ 2*D/ρ := by
    have h1 := hxb (2*D/(1-g^2)) (fun k => by
      rw [abs_div,abs_of_pos hk,abs_neg,abs_of_nonneg (by linarith only [hzp k])]
      exact div_le_div_of_nonneg_right (by linarith only [hzD k]) hk.le) i
    have hk' := hk.ne'
    have hρ' := hρ.ne'
    have e : 2*D/(1-g^2)/(1-(1-ρ/(1-g^2))) = 2*D/ρ := by
      rw [show 1-(1-ρ/(1-g^2)) = ρ/(1-g^2) by ring]
      field_simp
    rwa [e] at h1
  let t := fun i => t0 i+x i
  have htlo (i : ι) : t0 i-2*D/ρ ≤ t i := by
    dsimp only [t]; linarith only [(abs_le.mp (hxabs i)).1]
  have hthi (i : ι) : t i ≤ t0 i+2*D/ρ := by
    dsimp only [t]; linarith only [(abs_le.mp (hxabs i)).2]
  have htpos (i : ι) : 0 ≤ t i := le_trans (by linarith only [ht0 i]) (htlo i)
  have hkey (i : ι) : ∑ j, t j*(G j i-g^2) = g^2+s i-2*z i := by
    dsimp only [t]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,hbase,hxeq]; ring
  let y := fun i => g • u+v i
  let h := make u v t g
  have hor (k : ι) : ⟪v k,u⟫ = 0 := (real_inner_comm _ _).trans (ho k)
  have huu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hY (j i : ι) : ⟪y j,y i⟫ = G j i := by
    simp only [y, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      ho, hor, hv, huu]
    ring
  have hhu : ⟪h,u⟫ = g := by
    simp only [h, make, inner_sub_left, sum_inner, real_inner_smul_left, hor, huu]
    simp
  have hhv (i : ι) : ⟪h,v i⟫ = -(g^2+s i-2*z i) := by
    simp only [h, make, inner_sub_left, sum_inner, real_inner_smul_left, ho, hv]
    rw [hkey]; ring
  have hcross (i : ι) : ⟪h,y i⟫ = 2*z i-s i := by
    change ⟪h,g • u+v i⟫ = _
    rw [inner_add_right, real_inner_smul_right, hhu, hhv]; ring
  have hnorm : ‖h‖^2 = g^2+∑ i, t i*(g^2+s i-2*z i) := by
    have h1 : ‖h‖^2 = g*⟪h,u⟫-∑ i, t i*⟪h,v i⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      have e : h = g • u-∑ i, t i • v i := rfl
      calc
        ⟪h,h⟫ = ⟪h,g • u-∑ i, t i • v i⟫ := congrArg (fun w => ⟪h,w⟫) e
        _ = _ := by
          rw [inner_sub_right, real_inner_smul_right, inner_sum]
          simp_rw [real_inner_smul_right]
    rw [h1,hhu]
    simp_rw [hhv,mul_neg]
    rw [Finset.sum_neg_distrib]; ring
  have hc0 (i : ι) : 0 ≤ g^2+s i := by linarith only [hsD i,hD0,sq_nonneg g]
  have hup : ‖h‖^2 ≤ 1 := by
    rw [hnorm]
    refine le_trans (add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _) hfit
    calc t i*(g^2+s i-2*z i) ≤ t i*(g^2+s i) :=
          mul_le_mul_of_nonneg_left (by linarith only [hzp i]) (htpos i)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hthi i) (hc0 i)
  have hdown : g^2+∑ i, (t0 i-2*D/ρ)*(g^2+s i-2*D) ≤ ‖h‖^2 := by
    rw [hnorm]
    refine add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
    exact mul_le_mul (htlo i) (by linarith only [hzD i]) (by linarith only [hsD i,sq_nonneg g])
      (htpos i)
  have hle : ‖h‖ ≤ 1 := by nlinarith only [norm_nonneg h, hup]
  have hrows (i : ι) : ⟪∑ j : ι,y j,y i⟫ = s i := by
    rw [sum_inner]
    simp_rw [hY]
    exact hs i
  obtain ⟨q,hq,hqb⟩ := solve hG hσ (fun i => 2*z i)
  have hqabs (i : ι) : |q i| ≤ 1 := by
    have h1 := hqb (2*D) (fun k => by
      rw [abs_of_nonneg (by linarith only [hzp k])]; linarith only [hzD k]) i
    have hpos : 0 < 1-σ := by linarith only [hσ]
    exact h1.trans ((div_le_one hpos).mpr hDσ)
  refine ⟨t,fun i => q i-1,htpos,hle,fun i => ?_,fun i => ?_,?_,fun i => ?_,fun i => ?_⟩
  · change |⟪h,y i⟫| ≤ 1
    rw [hcross,abs_le]
    constructor <;> linarith only [hs1 i,hzp i,hzD i,hsD i]
  · change ⟪(1/2 : ℝ) • ((∑ j : ι, y j)+h),y i⟫ = z i
    rw [real_inner_smul_left, inner_add_left, hrows, hcross]
    ring
  · change V+6*D ≤ ⟪(1/2 : ℝ) • ((∑ j : ι, y j)+h),h⟫
    have hsumh : ⟪∑ j : ι,y j,h⟫ = ∑ j, (2*z j-s j) := by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm]; exact hcross j
    have hge : -(∑ j, s j) ≤ ∑ j, (2*z j-s j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => by linarith only [hzp j]
    rw [real_inner_smul_left, inner_add_left, hsumh, real_inner_self_eq_norm_sq]
    linarith only [hge,hdown,hbig]
  · have := abs_le.mp (hqabs i)
    rw [abs_le]; constructor <;> linarith only [this.1,this.2]
  · change ⟪h-∑ j, (q j-1) • y j,y i⟫ = 0
    rw [inner_sub_left, sum_inner, hcross]
    simp_rw [real_inner_smul_left, hY, sub_mul, one_mul]
    rw [Finset.sum_sub_distrib, hq i, hs i]; ring

end LongTails.Proofs.SeparableLogisticRingHelper
