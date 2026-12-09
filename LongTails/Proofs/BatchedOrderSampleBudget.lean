import LongTails.Algorithms.BatchedOrderTuning
import LongTails.Proofs.BatchedOrderLowerBudget

open LongTails.Setups.BatchedOrderConvex
open LongTails.Algorithms.BatchedOrderTuning

namespace LongTails.Proofs.BatchedOrderSampleBudget

lemma batch_bounds {B : ℕ} (hB : 0 < B) {G γ a : ℝ} (hG : 0 ≤ G) (hg : 0 < γ) (ha : 0 < a)
    (hcap : 4096*G ≤ γ*(B : ℝ)^a) :
    let X := max 1 (4096*G/γ)
    let E := max (2 : ℝ) a⁻¹
    let S := X^E
    let b := min B ⌈S⌉₊
    0 < b ∧ b ≤ B ∧ 4096 * max G (γ/4096) ≤ γ*(b : ℝ)^a ∧
      (b : ℝ) ≤ 2*S ∧ G^2 ≤ S*γ^2 := by
  let X := max 1 (4096*G/γ)
  let E := max (2:ℝ) a⁻¹
  let S := X^E
  let b := min B ⌈S⌉₊
  have hx : 1 ≤ X := le_max_left _ _
  have hx0 : 0 < X := zero_lt_one.trans_le hx
  have he : 2 ≤ E := le_max_left _ _
  have hS : 1 ≤ S := Real.one_le_rpow hx (by linarith)
  have hb : 0 < b := lt_min hB (Nat.ceil_pos.mpr (zero_lt_one.trans_le hS))
  have hX : X ≤ (B : ℝ)^a :=
    max_le (Real.one_le_rpow (by exact_mod_cast hB) ha.le) ((div_le_iff₀ hg).mpr (by linarith))
  have hb1 : X^a⁻¹ ≤ (b : ℝ) := by
    dsimp [b]
    rw [Nat.cast_min]
    exact le_min ((Real.rpow_inv_le_iff_of_pos hx0.le (Nat.cast_nonneg _) ha).mpr hX)
      ((Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)).trans (Nat.le_ceil S))
  have hb2 := (Real.rpow_inv_le_iff_of_pos hx0.le (Nat.cast_nonneg b) ha).mp hb1
  have hγG : 4096*G ≤ X*γ := (div_le_iff₀ hg).mp (le_max_right _ _)
  have hGX : G^2 ≤ X^2*γ^2 := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ hG (by linarith) _
  refine ⟨hb,min_le_left _ _,?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hb2 hg.le
    rcases le_total G (γ/4096) with hle | hle
    · rw [max_eq_right hle]
      nlinarith only [h,mul_le_mul_of_nonneg_right hx hg.le]
    · rw [max_eq_left hle]
      linarith
  · have hbc : (b : ℝ) ≤ ⌈S⌉₊ := by exact_mod_cast min_le_right B ⌈S⌉₊
    linarith [(Nat.ceil_lt_add_one (zero_le_one.trans hS)).le]
  · exact hGX.trans (mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le hx he) (sq_nonneg γ))

lemma repeats_bounds {n M : ℕ} (hn : 0 < n) (hM : 0 < M) {γ G δ S : ℝ} (hg : 0 < γ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hS : 1 ≤ S)
    (hs : (n : ℝ) ≤ 2*S) (hgs : G^2 ≤ S*γ^2) :
    let K := max G (γ/4096)
    let w := max 1 (G^2/(n*γ^2))
    let ℓ := Real.log (2*M/δ)
    let m := ⌈2048*w*ℓ⌉₊
    0 < m ∧ Real.exp (-2*m*(min 1 (Real.sqrt n*γ/K)/64)^2) ≤ δ/(2*M) ∧
      n*m ≤ ⌈8192*S*ℓ⌉₊ := by
  let K := max G (γ/4096)
  let w := max 1 (G^2/(n*γ^2))
  let ℓ := Real.log (2*M/δ)
  let m := ⌈2048*w*ℓ⌉₊
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hw : 1 ≤ w := le_max_left _ _
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hK : 0 < K := lt_of_lt_of_le (div_pos hg (by norm_num)) (le_max_right _ _)
  have harg : (2:ℝ) ≤ 2*M/δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hlog : 1/2 ≤ ℓ := by
    have h := Real.log_le_log (by norm_num) harg
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h₂
    linarith
  have hlog0 : 0 < ℓ := by linarith
  have hm : 0 < m := Nat.ceil_pos.mpr (mul_pos (by linarith) hlog0)
  have hD : 0 < (n : ℝ)*γ^2 := mul_pos hn0 (sq_pos_of_pos hg)
  have hg' : G^2 ≤ w * (n*γ^2) := (div_le_iff₀ hD).mp (le_max_right _ _)
  have hK' : K^2 ≤ w * (n*γ^2) := by
    rcases le_total G (γ/4096) with h | h
    · rw [show K = γ/4096 from max_eq_right h]
      have h₁ := mul_le_mul_of_nonneg_right hn' (sq_nonneg γ)
      nlinarith only [h₁,mul_le_mul_of_nonneg_right hw hD.le,sq_nonneg γ]
    · rwa [show K = G from max_eq_left h]
  let u := min 1 (Real.sqrt n*γ/K)
  have hu : 0 ≤ u := le_min zero_le_one (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hg.le) hK.le)
  have hmargin : 1 ≤ w*u^2 := by
    rcases le_total 1 (Real.sqrt n*γ/K) with h | h
    · simpa [u,min_eq_left h] using hw
    · rw [show u = Real.sqrt n*γ/K from min_eq_right h,div_pow,mul_pow,Real.sq_sqrt hn0.le,← mul_div_assoc,
        le_div_iff₀ (sq_pos_of_pos hK),one_mul]
      exact hK'
  refine ⟨hm,?_,?_⟩
  · have hceil := Nat.le_ceil (2048*w*ℓ)
    change 2048*w*ℓ ≤ (m : ℝ) at hceil
    have ha : -2*(m : ℝ)*(u/64)^2 ≤ -ℓ := by
      nlinarith only [mul_le_mul_of_nonneg_right hceil (sq_nonneg u),
        mul_le_mul_of_nonneg_right hmargin hlog0.le]
    have he : Real.exp (-ℓ) = δ/(2*M) := by
      rw [Real.exp_neg,Real.exp_log (zero_lt_two.trans_le harg),inv_div]
    exact (Real.exp_le_exp.mpr ha).trans_eq he
  · have hnw : (n : ℝ)*w ≤ 2*S := by
      rcases le_total (G^2/(n*γ^2)) 1 with h | h
      · simpa [w,max_eq_left h] using hs
      · rw [show w = G^2/(n*γ^2) from max_eq_right h]
        have he : (n : ℝ)*(G^2/(n*γ^2)) = G^2/γ^2 := by field_simp
        rw [he, div_le_iff₀ (sq_pos_of_pos hg)]
        nlinarith [mul_nonneg (by linarith : 0 ≤ S) (sq_nonneg γ)]
    have hmul := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ 2048*w*ℓ by positivity)).le hn0.le
    have hnS : (n : ℝ)*(m : ℝ) ≤ 8192*S*ℓ := by
      nlinarith only [hmul,hs,mul_le_mul_of_nonneg_right hnw hlog0.le,
        mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ S)]
    change n*m ≤ ⌈8192*S*ℓ⌉₊
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    exact hnS.trans (Nat.le_ceil _)

lemma calibration (p : Params) (hp : regular p)
    (hcap : 2^28*p.G*p.R ≤ p.ε*(p.B:ℝ)^(1-(p.r:ℝ)))
    (hκ : 1 ≤ distortion p) (hM : 0 < decisions p) :
    let n := batchSize p
    let m := repeats p
    let γ := tolerance p
    let K := max p.G (γ/4096)
    0 < n ∧ n ≤ p.B ∧ 4096*K ≤ γ*(n:ℝ)^(1-p.q.toReal⁻¹) ∧ 0 < m ∧
      Real.exp (-2*m*(min 1 (Real.sqrt n*γ/K)/64)^2) ≤ risk p ∧
      n*m ≤ ⌈8192*scale p^exponent p*Real.log (2*decisions p/p.δ)⌉₊ := by
  obtain ⟨_,hR,_,hG,hq,hB,hε,hδ,hδ1⟩ := hp
  have hR' : (0 : ℝ) < p.R := hR
  have hk : 0 < distortion p := zero_lt_one.trans_le hκ
  have hg : 0 < tolerance p := div_pos hε (by positivity)
  have hqr : p.q.toReal⁻¹ = p.r := by simp [Params.q]
  have ha : 0 < 1-(p.r:ℝ) := by simpa [Params.q] using BatchedOrderLowerBudget.exponent_pos hq
  have hx : 4096*p.G/tolerance p = 2^27*distortion p*p.G*p.R/p.ε := by
    unfold tolerance
    field_simp
    ring
  have hbase : 2^27*distortion p*p.G*p.R ≤ p.ε*(p.B:ℝ)^(1-(p.r:ℝ)) := by
    by_cases h : axisCase p
    · simpa [distortion,h] using (show 2^27*Real.sqrt p.d*p.G*p.R ≤ _ from h)
    · simpa [distortion,h,pow_succ (2 : ℝ) 27] using hcap
  have hcs : 4096*p.G ≤ tolerance p*(p.B:ℝ)^(1-(p.r:ℝ)) := by
    rw [mul_comm (tolerance p)]
    apply (div_le_iff₀ hg).mp
    rw [hx]
    exact (div_le_iff₀ hε).mpr (hbase.trans_eq (mul_comm _ _))
  have hb := batch_bounds hB hG hg ha hcs
  rw [hx] at hb
  change 0 < batchSize p ∧ batchSize p ≤ p.B ∧ _ ∧ (batchSize p:ℝ) ≤ 2*scale p^exponent p ∧ _ at hb
  have hS : 1 ≤ scale p ^ exponent p := Real.one_le_rpow (le_max_left _ _) ((by norm_num : (0:ℝ)≤2).trans (le_max_left _ _))
  have hr := repeats_bounds hb.1 hM hg hδ hδ1.le hS hb.2.2.2.1 hb.2.2.2.2
  exact ⟨hb.1,hb.2.1,hqr ▸ hb.2.2.1,hr⟩

end LongTails.Proofs.BatchedOrderSampleBudget
