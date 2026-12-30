import LongTails.Algorithms.LogisticTargetLoss
import LongTails.Proofs.LogisticTargetDistance
import LongTails.Proofs.SeparableLogisticCriticalGeometry
import LongTails.Proofs.LogisticMissCounting

open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticBinomialCount
open LongTails.Proofs.LogisticMissCounting
open LongTails.Proofs.LogisticTargetDistance
open scoped RealInnerProductSpace

namespace LongTails.Proofs.LogisticTargetMisses

noncomputable def rankCount (p : Params) : ℕ :=
  let κ := (p.R/p.γ)^2
  let K := ⌊Real.log (4*κ/p.ε)/Real.log 2⌋₊+1
  ⌈4*p.n*κ⌉₊+(∑ i ∈ Finset.range (⌊κ⌋₊+2), K.choose i)+1

noncomputable def rankStep (p : Params) : ℝ :=
  32*(p.R/p.γ)^2*rankCount p/p.ε^2/p.R^2

noncomputable def sampleCount (p : Params) : ℕ :=
  let κ := (p.R/p.γ)^2
  let K := ⌊Real.log (4*κ/p.ε)/Real.log (1+1/(2*κ))⌋₊+1
  let J := ⌊Real.log (4*κ)/Real.log (1+1/(2*κ))⌋₊+1
  ⌈4*p.n*κ⌉₊+J*(2*∑ i ∈ Finset.range ((p.n : ℕ)-2+1), K.choose i)+2

noncomputable def sampleRate (p : Params) : ℝ :=
  256*((p.R/p.γ)^2)^3*sampleCount p/p.ε^3/p.R^2

variable {p : Params}

lemma lt_growth {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    a < b^(⌊Real.log a/Real.log b⌋₊+1) := by
  have h := Nat.lt_floor_add_one (Real.log a/Real.log b)
  rw [div_lt_iff₀ (Real.log_pos hb)] at h
  rw [← Real.log_lt_log_iff ha (by positivity), Real.log_pow]
  exact_mod_cast h

lemma few_rows (hε : 0 < p.ε) (hu : p.ε < 1) (fine : (p.n : ℝ) < 1/Real.sqrt p.ε) :
    (p.n : ℝ)*p.ε/2 ≤ 1/2 := by
  have root := Real.sqrt_pos.mpr hε
  have small : Real.sqrt p.ε ≤ 1 := Real.sqrt_le_one.mpr hu.le
  have h := (lt_div_iff₀ root).mp fine
  have sq : Real.sqrt p.ε^2 = p.ε := Real.sq_sqrt hε.le
  nlinarith only [h, small, sq, root, mul_le_mul_of_nonneg_right h.le root.le]

lemma weight_before (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1)
    (hm : (p.n : ℝ)*p.ε/2 ≤ 1/2) {h : ℝ} (hh : 4/p.ε ≤ h) (N : ℕ)
    (miss : ∀ t < N, p.ε < loss D.val ((step D.val (h/p.R^2))^[t] 0)) :
    (∀ t < N, (p.n : ℝ)*p.ε/2 ≤ ∑ i, weight (row D.val) (h/p.n) t i) ∧
      total (row D.val) (h/p.n) N ≤ 2*p.n*(p.R/p.γ)^2 := by
  have hR := radius_pos D hγ
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hp : 0 < h := (by positivity : 0 < 4/p.ε).trans_le hh
  let x := row D.val
  have hr (i) : signed D.val i = p.R • x i := by simp [x, row, smul_smul, hR.ne']
  have heta : h/p.n*(p.n : ℝ)/p.R^2 = h/p.R^2 := by field_simp
  have same (t : ℕ) : ∑ i, weight x (h/p.n) t i =
      (p.n : ℝ)*SeparableLogisticComparator.mass D.val ((step D.val (h/p.R^2))^[t] 0) := by
    rw [← heta, SeparableLogisticNormalization.path_scaled D.val x hR.ne' hr,
      SeparableLogisticComparator.mass]
    simp_rw [SeparableLogisticNormalization.score_scaled D.val x hR.ne' hr]
    unfold weight; field_simp
  constructor
  · intro t ht
    have h := mass_lower D.val _ (miss t ht)
    rw [min_eq_right hm] at h
    exact h.trans_eq (same t).symm
  · let l := Real.log (1/p.ε)
    have hl₀ : 0 ≤ l := Real.log_nonneg ((one_le_div hε).mpr hu.le)
    have hl : l/h ≤ 1/4 := by
      rw [div_le_iff₀ hp]
      have := Real.log_le_sub_one_of_pos (show 0 < 1/p.ε by positivity)
      rw [show 4/p.ε = 4*(1/p.ε) by ring] at hh
      linarith only [this, hh]
    have bound := weight_bound D hγ hp hl₀ N fun t ht => (term_log hε).trans (miss t ht).le
    have sum : total x (h/p.n) N =
        (p.n : ℝ)*∑ t ∈ Finset.range N,
          SeparableLogisticComparator.mass D.val ((step D.val (h/p.R^2))^[t] 0) := by
      rw [Finset.mul_sum]; simp_rw [← same]
      unfold total coeff; rw [Finset.sum_comm]
    rw [sum]
    have ratio : (1+l/h)^2 ≤ 2 := by nlinarith only [hl, div_nonneg hl₀ hp.le]
    calc
      _ ≤ (p.n : ℝ)*((p.R/p.γ)^2*(1+l/h)^2) := mul_le_mul_of_nonneg_left bound hn.le
      _ ≤ (p.n : ℝ)*((p.R/p.γ)^2*2) := by gcongr
      _ = _ := by ring

lemma row_separator (D : Instance p) (hγ : 0 < p.γ) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ/p.R ≤ ⟪u, row D.val i⟫ := by
  obtain ⟨u, hu, hs⟩ := max_separator D
  refine ⟨u, hu, fun i => ?_⟩
  rw [row, real_inner_smul_right, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hs i) (inv_nonneg.mpr (radius_pos D hγ).le)

lemma rank_hit_of (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1)
    (hm' : (p.n : ℝ)*p.ε/2 ≤ 1/2) (hκ : 1 ≤ (p.R/p.γ)^2) {h : ℝ}
    (hh : 32*(p.R/p.γ)^2*rankCount p/p.ε^2 ≤ h) :
    ∃ j ≤ rankCount p, loss D.val ((step D.val (h/p.R^2))^[j] 0) ≤ p.ε := by
  have hR := radius_pos D hγ
  have hn : 1 ≤ (p.n : ℝ) := by exact_mod_cast p.n.pos
  let κ := (p.R/p.γ)^2
  have hk : 0 < κ := by positivity
  let N := rankCount p
  let m := (p.n : ℝ)*p.ε/2
  let h₀ := 32*κ*N/p.ε^2
  let B := h/p.n
  let K := ⌊Real.log (4*κ/p.ε)/Real.log 2⌋₊+1
  let d := ⌊κ⌋₊+1
  let V := volume K d
  have hN : N = ⌈4*(p.n : ℝ)*κ⌉₊+V+1 := rfl
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm : 0 < m := by positivity
  have hp₀ : 0 < h₀ := by positivity
  have hp : 0 < h := hp₀.trans_le hh
  have hB : 0 < B := by positivity
  by_contra! miss
  have big : 4/p.ε ≤ h := by
    refine le_trans ?_ hh
    change 4/p.ε ≤ h₀
    dsimp only [h₀]
    rw [div_le_div_iff₀ hε (by positivity)]
    have hkN : 1 ≤ κ*N := one_le_mul_of_one_le_of_one_le hκ hN1
    nlinarith only [mul_le_mul_of_nonneg_right hkN hε.le, mul_le_mul_of_nonneg_left hu.le hε.le, hε]
  obtain ⟨hmass, htotal⟩ := weight_before D hγ hε hu hm' big N fun t ht => miss t ht.le
  obtain ⟨u, hu₁, hs⟩ := row_separator D hγ
  let x := row D.val
  have hx := row_norm D hR
  change total x B N ≤ 2*p.n*κ at htotal
  have top : 2*(p.n : ℝ)*κ < 2^K*m := by
    have h := lt_growth (show 0 < 4*κ/p.ε by positivity) (by norm_num : (1:ℝ) < 2)
    have e : 2*(p.n : ℝ)*κ = 4*κ/p.ε*m := by dsimp only [m]; field_simp; ring
    rw [e]; exact mul_lt_mul_of_pos_right h hm
  let δ := 1/(4*κ)
  have room : ‖(p.R/p.γ) • u‖^2 < (1-δ)*((d:ℝ)+1) := by
    rw [norm_smul,hu₁,mul_one,Real.norm_eq_abs,sq_abs]
    change κ < _
    have fl := Nat.lt_floor_add_one κ
    have pos : 0 < 1-δ := by
      unfold δ
      rw [sub_pos,div_lt_one (by positivity)]
      change 1 ≤ κ at hκ
      linarith
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (show κ+1 ≤ (d:ℝ)+1 by
      dsimp only [d]; push_cast; linarith) pos.le)
    change 1 ≤ κ at hκ
    unfold δ
    field_simp
    linarith
  have sep (i) : 1 ≤ ⟪(p.R/p.γ) • u,x i⟫ := by
    rw [real_inner_smul_left]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hs i) (by positivity : 0 ≤ p.R/p.γ))
    field_simp
    exact le_rfl
  have work : 2*(Fintype.card (Fin p.n):ℝ)*N/B ≤ δ*m^2 := by
    rw [Fintype.card_fin]
    have e : 2*(p.n:ℝ)*N/(h₀/p.n) = δ*m^2 := by
      dsimp only [h₀,δ,m]; field_simp; ring
    rw [← e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (div_le_div_of_nonneg_right hh (by positivity))
  have small := direction_count x hB hm (by unfold δ; positivity : 0 ≤ δ) hx hmass
    (htotal.trans_lt top) work _ sep room
  change (N:ℝ) ≤ 2*total x B N + V at small
  have e : (N : ℝ) = ⌈4*(p.n : ℝ)*κ⌉₊+V+1 := by exact_mod_cast hN
  linarith only [small,htotal,e,Nat.le_ceil (4*(p.n : ℝ)*κ)]

lemma rank_hit (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1)
    (hm' : (p.n : ℝ)*p.ε/2 ≤ 1/2) (hκ : 1 ≤ (p.R/p.γ)^2) :
    0 < rankStep p ∧ ∃ j ≤ rankCount p, loss D.val ((step D.val (rankStep p))^[j] 0) ≤ p.ε := by
  have hR := radius_pos D hγ
  have hN : (1:ℝ) ≤ rankCount p := by exact_mod_cast (show 1 ≤ rankCount p from Nat.le_add_left 1 _)
  exact ⟨by unfold rankStep; positivity, rank_hit_of D hγ hε hu hm' hκ le_rfl⟩

lemma sample_hit (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1)
    (hm' : (p.n : ℝ)*p.ε/2 ≤ 1/2) (hκ : 1 ≤ (p.R/p.γ)^2) :
    0 < sampleRate p ∧
      ∃ j ≤ sampleCount p, loss D.val ((step D.val (sampleRate p))^[j] 0) ≤ p.ε := by
  have hR := radius_pos D hγ
  have hn : 1 ≤ (p.n : ℝ) := by exact_mod_cast p.n.pos
  let κ := (p.R/p.γ)^2
  have hk : 0 < κ := by positivity
  let N := sampleCount p
  let m := (p.n : ℝ)*p.ε/2
  let h := 256*κ^3*N/p.ε^3
  let B := h/p.n
  let K := ⌊Real.log (4*κ/p.ε)/Real.log (1+1/(2*κ))⌋₊+1
  let J := ⌊Real.log (4*κ)/Real.log (1+1/(2*κ))⌋₊+1
  let V := volume K ((p.n:ℕ)-2)
  let θ := m^2/(8*κ^2*p.n^2*N)
  have hN : N = ⌈4*(p.n : ℝ)*κ⌉₊+J*(2*V)+2 := rfl
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm : 0 < m := by positivity
  have hp : 0 < h := by positivity
  have hB : 0 < B := by positivity
  have hθ : 0 < θ := by positivity
  refine ⟨by change 0 < h/p.R^2; positivity, ?_⟩
  by_contra! miss
  have hkN : 1 ≤ κ^3*N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) hN1
  have big : 4/p.ε ≤ h := by
    dsimp only [h]
    rw [div_le_div_iff₀ hε (by positivity)]
    have e2 : p.ε^2 ≤ 1 := pow_le_one₀ hε.le hu.le
    nlinarith only [mul_le_mul_of_nonneg_right hkN hε.le, mul_le_mul_of_nonneg_left e2 hε.le, hε]
  obtain ⟨hmass, htotal⟩ := weight_before D hγ hε hu hm' big N fun t ht => miss t ht.le
  obtain ⟨u, hu₁, hs⟩ := row_separator D hγ
  let x := row D.val
  have hx := row_norm D hR
  have hg : 0 < p.γ/p.R := by positivity
  have hg2 : (p.γ/p.R)^2 = 1/κ := by dsimp only [κ]; field_simp
  change total x B N ≤ 2*p.n*κ at htotal
  have top : 2*(p.n : ℝ)*κ < (1+(p.γ/p.R)^2/2)^K*m := by
    have h := lt_growth (show 0 < 4*κ/p.ε by positivity) (show 1 < 1+1/(2*κ) by
      linarith only [show 0 < 1/(2*κ) by positivity])
    have e : 2*(p.n : ℝ)*κ = 4*κ/p.ε*m := by dsimp only [m]; field_simp; ring
    rw [e,hg2,show 1/κ/2 = 1/(2*κ) by field_simp]
    exact mul_lt_mul_of_pos_right h hm
  have cap : 1/(B*θ) ≤ (p.γ/p.R)^2*m/4 := by
    rw [hg2]; apply le_of_eq
    dsimp only [B,h,θ,m]; field_simp; ring
  have rest : total x B N*((Fintype.card (Fin p.n):ℝ)*N*θ) ≤ (p.γ/p.R)^2*m^2/4 := by
    rw [Fintype.card_fin,hg2]
    calc
      _ ≤ 2*p.n*κ*((p.n : ℝ)*N*θ) := mul_le_mul_of_nonneg_right htotal (by positivity)
      _ = _ := by dsimp only [θ]; field_simp; ring
  have rate : (p.γ/p.R)^2/2 ≤ 1 := by
    rw [hg2]
    have le := one_div_le_one_div_of_le zero_lt_one hκ
    change 1/κ ≤ _ at le
    linarith
  have w0 : ∑ i, weight x B 0 i = (p.n : ℝ)/2 := by
    rw [Finset.sum_congr rfl fun i _ => show weight x B 0 i = 2⁻¹ by
      simp [weight, point, Real.sigmoid_zero]]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have root : total x B N < (1+(p.γ/p.R)^2/2)^J*∑ i, weight x B 0 i := by
    have h := lt_growth (show 0 < 4*κ by positivity) (show 1 < 1+1/(2*κ) by
      linarith only [show 0 < 1/(2*κ) by positivity])
    rw [w0, hg2, show 1/κ/2 = 1/(2*κ) by field_simp]
    calc total x B N ≤ 2*p.n*κ := htotal
      _ = 4*κ*((p.n : ℝ)/2) := by ring
      _ < _ := mul_lt_mul_of_pos_right h (by positivity)
  have small := row_count x u hx hu₁ hs hg rate hB hθ hm hmass cap rest (htotal.trans_lt top) root
  rw [Fintype.card_fin] at small
  change (N:ℝ) ≤ 2*total x B N + ((J*(2*V)+1 : ℕ) : ℝ) at small
  have e : (N : ℝ) = ⌈4*(p.n : ℝ)*κ⌉₊+J*(2*V)+2 := by exact_mod_cast hN
  push_cast at small
  linarith only [small,htotal,e,Nat.le_ceil (4*(p.n : ℝ)*κ)]

end LongTails.Proofs.LogisticTargetMisses
