import LongTails.Proofs.SampleAsyncOracle
import LongTails.Proofs.SampleAsyncPrice

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
open scoped RealInnerProductSpace
noncomputable section

namespace LongTails.Proofs.SampleAsync

open LongTails.Proofs.AbcChain LongTails.Proofs.AbcHardFunction LongTails.Proofs.AbcHardGeometry
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcHardExecution
open LongTails.Proofs.FiniteSumNondualLowerComponents LongTails.Proofs.SmoothConvexFiniteGeometry

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace


variable {p : Params} {M n H : ℕ}

lemma choose_scale (hv : spec.valid p) (hm : 0 < M) (hsize : M ≤ H)
    (hk : ((n:ℝ)+1) * (2^22 * p.ε^2) ≤ min (p.L*p.Δ) (p.G^2))
    (hvar : ((H:ℝ)-1) * (2^20 * p.ε^2) ≤ p.σ^2)
    (hcap : (H:ℝ)^2 * (2^23 * p.ε^2) ≤ (M:ℝ)*p.G^2) :
    ∃ S : Scale, Fits p M n H S ∧ (S.a/S.lam)^2 * M = 1024*p.ε^2 := by
  have hL := hv.1
  have hε := hv.2.2.2.2
  have hM : 0 < (M:ℝ) := by positivity
  have hH : (M:ℝ) ≤ H := by exact_mod_cast hsize
  let r := 32*p.ε/Real.sqrt M
  let l := 1025*r/p.L
  have hr : 0 < r := by unfold r; positivity
  have hl : 0 < l := by unfold l; positivity
  let S : Scale := ⟨r*l,l,by positivity,hl⟩
  have ha : S.a/S.lam = r := mul_div_cancel_right₀ _ hl.ne'
  have he : r^2 * M = 1024*p.ε^2 := by
    unfold r
    rw [div_pow, Real.sq_sqrt hM.le]
    field_simp
    ring
  refine ⟨S,⟨hsize,?_,?_,?_,?_,?_⟩,by rw [ha,he]⟩
  · change 1025 * (r*l) / l^2 ≤ p.L
    apply le_of_eq
    unfold l
    field_simp
  · have hh := hk.trans (min_le_left _ _)
    change r*l * _ ≤ _
    unfold l
    field_simp
    nlinarith [congrArg (fun z : ℝ => z*((n:ℝ)+1)) he,
      mul_nonneg (sq_nonneg p.ε) (show 0 ≤ (n:ℝ)+1 by positivity)]
  · have hh := hk.trans (min_le_right _ _)
    rw [ha,← mul_assoc,he]
    nlinarith [mul_nonneg (sq_nonneg p.ε) (show 0 ≤ (n:ℝ)+1 by positivity)]
  · rw [ha]
    have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hm
    have h₂ : (M:ℝ) ≤ (H:ℝ)^2 := by nlinarith
    have hh : r^2 * (H:ℝ)^2 * 8192 ≤ p.G^2 := by
      apply le_of_mul_le_mul_right _ hM
      calc
        _ = (r^2 * M) * (H:ℝ)^2 * 8192 := by ring
        _ ≤ _ := by rw [he]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg r),
      mul_nonneg (sq_nonneg r) (sq_nonneg (H:ℝ))]
  · rw [ha,← mul_assoc,he]
    have h₁ : (1:ℝ) ≤ M := by exact_mod_cast hm
    nlinarith [mul_nonneg (sub_nonneg.mpr (h₁.trans hH)) (sq_nonneg p.ε)]

def links (p : Params) : ℕ :=
  ⌊min (p.L*p.Δ) (p.G^2) / (2^22 * p.ε^2)⌋₊

def rare (p : Params) : ℕ :=
  1 + ⌊min (p.σ^2 / (2^20 * p.ε^2)) (p.G / (8192*p.ε))⌋₊

def many (p : Params) : ℕ :=
  1 + ⌊min (p.σ^2 / (2^20 * p.ε^2)) (p.G^2 / (2^24*p.ε^2))⌋₊

def factor (p : Params) := max (p.W.val * rare p) (many p)

lemma links_range (hv : spec.valid p) :
    (links p:ℝ) * (2^22 * p.ε^2) ≤ min (p.L*p.Δ) (p.G^2) := by
  have hε := hv.2.2.2.2
  have hL := hv.1
  have hΔ := hv.2.1
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

lemma rare_range (hv : spec.valid p) (hk : 16 ≤ links p) :
    ((rare p:ℝ)-1) * (2^20 * p.ε^2) ≤ p.σ^2 ∧
    (rare p:ℝ)^2 * (2^23 * p.ε^2) ≤ p.G^2 := by
  have hε := hv.2.2.2.2
  have hG := hv.2.2.2.1
  have hh : (16 : ℝ) ≤ links p := by exact_mod_cast hk
  have hg := (links_range hv).trans (min_le_right _ _)
  have he : 8192*p.ε ≤ p.G := by
    apply le_of_sq_le_sq _ hG.le
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg p.ε)]
  have ha : (rare p:ℝ)-1 ≤ min (p.σ^2 / (2^20 * p.ε^2)) (p.G / (8192*p.ε)) := by
    unfold rare
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
    exact Nat.floor_le (by positivity)
  have hb := (le_div_iff₀ (by positivity)).mp (ha.trans (min_le_right _ _))
  refine ⟨(le_div_iff₀ (by positivity)).mp (ha.trans (min_le_left _ _)),?_⟩
  have hp : (rare p:ℝ)*p.ε ≤ (2/8192)*p.G := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity) hp 2, sq_nonneg p.G]

lemma many_range (hv : spec.valid p) (hk : 16 ≤ links p) :
    ((many p:ℝ)-1) * (2^20 * p.ε^2) ≤ p.σ^2 ∧
    (many p:ℝ)^2 * (2^23 * p.ε^2) ≤ (many p:ℝ)*p.G^2 := by
  have hε := hv.2.2.2.2
  have hh : (16 : ℝ) ≤ links p := by exact_mod_cast hk
  have hg := (links_range hv).trans (min_le_right _ _)
  have ha : (many p:ℝ)-1 ≤ min (p.σ^2 / (2^20 * p.ε^2)) (p.G^2 / (2^24*p.ε^2)) := by
    unfold many
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
    exact Nat.floor_le (by positivity)
  have hb := (le_div_iff₀ (by positivity)).mp (ha.trans (min_le_right _ _))
  refine ⟨(le_div_iff₀ (by positivity)).mp (ha.trans (min_le_left _ _)),?_⟩
  rw [sq (many p:ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg p.ε)]

end LongTails.Proofs.SampleAsync
