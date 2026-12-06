import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

namespace GaussNewton.Upper

theorem coarse_phase (q : ℕ → ℝ) (hn : ∀ k, 0 ≤ q k) {a b : ℝ} (hb : 0 < b)
    (h : ∀ k, a ≤ q k → q (k+1) ≤ q k-b) : ∃ K : ℕ, q K < a ∧ K*b ≤ q 0 := by
  have htel (k : ℕ) : (∀ i < k, a ≤ q i) → q k ≤ q 0-k*b := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hall
      have hh := ih (fun i hi ↦ hall i (Nat.lt_succ_of_lt hi))
      push_cast
      linarith [h k (hall k (Nat.lt_succ_self _))]
  have hex : ∃ K, q K < a := by
    by_contra! hbad
    obtain ⟨n,hnat⟩ := exists_nat_gt (q 0 / b)
    have hh := htel n (fun i _ ↦ hbad i)
    linarith [(div_lt_iff₀ hb).mp hnat, hn n]
  classical
  let K := Nat.find hex
  have hall (i : ℕ) (hi : i < K) : a ≤ q i := le_of_not_gt (Nat.find_min hex hi)
  refine ⟨K,Nat.find_spec hex,?_⟩
  linarith [htel K hall, hn K]

private theorem log_phase (v : ℕ → ℝ) {p e : ℝ} (hp : 1 < p) (he : 0 < e) (he2 : e ≤ 1/2)
    (hv : ∀ k, 0 ≤ v k) (h0 : v 0 ≤ 1/2) (hstep : ∀ k, v (k+1) ≤ (v k)^p) :
    ∃ j : ℕ, (j : ℝ) ≤ Real.logb p (Real.logb 2 (1/e))+1 ∧ v j ≤ e := by
  let ell := Real.logb 2 (1/e)
  have hell : 1 ≤ ell := by
    change 1 ≤ Real.logb 2 (1/e)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact (le_div_iff₀ he).mpr (by linarith)
  let j := ⌈Real.logb p ell⌉₊
  have hj := Nat.ceil_lt_add_one (Real.logb_nonneg hp hell)
  have hpow : ell ≤ p^j := by
    have hh := (Real.logb_le_iff_le_rpow hp (zero_lt_one.trans_le hell)).mp (Nat.le_ceil _)
    simpa [j, Real.rpow_natCast] using hh
  have hiter (n : ℕ) : v n ≤ (1/2 : ℝ)^(p^n : ℝ) := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      apply (hstep n).trans ((Real.rpow_le_rpow (hv _) ih (by linarith)).trans_eq ?_)
      rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 1/2),pow_succ]
  refine ⟨j,hj.le,(hiter j).trans ?_⟩
  have hpp := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity : 0<1/e)).mp hpow
  rw [one_div, Real.inv_rpow (by norm_num)]
  exact (inv_le_comm₀ (by positivity) he).2 (by simpa [one_div] using hpp)

private theorem warm_four (q : ℕ → ℝ) (K : ℕ) {a : ℝ} (hm : Antitone q) (ha : q K ≤ a)
    (h : ∀ k, q k ≤ a → q (k+1) ≤ 3/4 * q k) : q (K+4) ≤ (3/4 : ℝ)^4*a := by
  have h1 := h K ha
  have h2 := h (K+1) ((hm (by omega : K ≤ K+1)).trans ha)
  have h3 := h (K+2) ((hm (by omega : K ≤ K+2)).trans ha)
  have h4 := h (K+3) ((hm (by omega : K ≤ K+3)).trans ha)
  linarith

theorem norm_pl_budget (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) (hm : Antitone q) {e : ℝ}
    (he : 0 < e) (he2 : e ≤ 1/2) (hcoarse : ∀ k, 1/2 ≤ q k → q (k+1) ≤ q k-1/4)
    (hlocal : ∀ k, q k ≤ 1/2 → q (k+1) ≤ q k^2) (N : ℕ)
    (hN : 4*q 0+Real.logb 2 (Real.logb 2 (1/e))+1 ≤ N) : q N ≤ e := by
  obtain ⟨K,hK,hc⟩ := coarse_phase q hq (by norm_num) hcoarse
  have hsub (k : ℕ) := (hm (Nat.le_add_right K k)).trans hK.le
  obtain ⟨j,hj,hacc⟩ := log_phase (fun k ↦ q (K+k)) (p := 2) (by norm_num) he he2
    (fun k ↦ hq _) (by simpa using hK.le) (fun k ↦ by
      simpa [← Nat.add_assoc, Real.rpow_two] using hlocal (K+k) (hsub k))
  apply (hm (show K+j ≤ N by exact_mod_cast (by linarith : (K:ℝ)+j ≤ N))).trans hacc

theorem norm_nd_budget (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) (hm : Antitone q) {e : ℝ}
    (he : 0 < e) (he2 : e ≤ 1/2) (hcoarse : ∀ k, 1 ≤ q k → q (k+1) ≤ q k-1/2)
    (hlocal : ∀ k, q k ≤ 1 → q (k+1) ≤ q k^2/2) (N : ℕ)
    (hN : 2*q 0+Real.logb 2 (Real.logb 2 (1/e))+2 ≤ N) : q N ≤ e := by
  obtain ⟨K,hK,hc⟩ := coarse_phase q hq (by norm_num) hcoarse
  have hsub (k : ℕ) := (hm (Nat.le_add_right K k)).trans hK.le
  obtain ⟨j,hj,hacc⟩ := log_phase (fun k ↦ q (K+k)/2) (p := 2) (by norm_num) he he2
    (fun k ↦ div_nonneg (hq _) (by norm_num)) (by simp; linarith) (fun k ↦ by
      rw [← Nat.add_assoc, Real.rpow_two]; linarith [hlocal (K+k) (hsub k)])
  have hl := hlocal (K+j) (hsub j)
  have hf : q (K+j+1) ≤ e := by
    nlinarith [mul_nonneg (hq (K+j)) (sub_nonneg.mpr (hsub j))]
  exact (hm (show K+j+1 ≤ N by exact_mod_cast (by linarith : (K:ℝ)+j+1 ≤ N))).trans hf

theorem three_nd_budget (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) (hm : Antitone q) {e : ℝ}
    (he : 0 < e) (he2 : e ≤ 1/2) (hglobal : ∀ k, q k/(2*(q k+1)) ≤ q k-q (k+1))
    (hlocal : ∀ k, q k ≤ 1 → q (k+1) ≤ (3/2)*q k^2) (N : ℕ)
    (hN : 4*q 0+Real.logb 2 (Real.logb 2 (1/e))+5 ≤ N) : q N ≤ e := by
  have hg (k : ℕ) := (div_le_iff₀ (by have := hq k; positivity : 0 < 2*(q k+1))).mp (hglobal k)
  have hcoarse (k : ℕ) (hk : 1 ≤ q k) : q (k+1) ≤ q k-1/4 := by
    by_contra! hbad
    have h := mul_lt_mul_of_pos_right (show q k-q (k+1) < 1/4 by linarith)
      (by have := hq k; positivity : 0 < 2*(q k+1))
    linarith [hg k]
  obtain ⟨K,hK,hc⟩ := coarse_phase q hq (by norm_num) hcoarse
  have hsub (k : ℕ) := (hm (Nat.le_add_right K k)).trans hK.le
  have hw := warm_four q K hm hK.le (fun k hk ↦ by
    have hf := hg k
    have hdrop := sub_nonneg.mpr (hm (Nat.le_succ k))
    nlinarith [mul_nonneg hdrop (sub_nonneg.mpr hk)])
  obtain ⟨j,hj,hacc⟩ := log_phase (fun k ↦ 3/2*q (K+4+k)) (p := 2) (by norm_num) he he2
    (fun k ↦ by have := hq (K+4+k); positivity) (by simp; linarith) (fun k ↦ by
      rw [← Nat.add_assoc, Real.rpow_two]
      have h := hlocal (K+4+k) ((hm (by omega : K ≤ K+4+k)).trans hK.le)
      linarith)
  apply (hm (show K+4+j ≤ N by exact_mod_cast (by linarith : (K:ℝ)+4+j ≤ N))).trans
  linarith [hq (K+4+j)]

theorem three_pl_budget (q : ℕ → ℝ) (hq : ∀ k, 0 ≤ q k) (hm : Antitone q) {e : ℝ}
    (he : 0 < e) (he2 : e ≤ 1/2) (hglobal : ∀ k, q k/(2*(2*q k+1)) ≤ q k-q (k+1))
    (hlocal : ∀ k, q k ≤ 1 → q (k+1) ≤ 7/4*q k*Real.sqrt (q k)) (N : ℕ)
    (hN : 8*q 0+Real.logb (3/2) (Real.logb 2 (1/e))+5 ≤ N) : q N ≤ e := by
  have hg (k : ℕ) := (div_le_iff₀ (by have := hq k; positivity : 0 < 2*(2*q k+1))).mp (hglobal k)
  have hcoarse (k : ℕ) (hk : 1/2 ≤ q k) : q (k+1) ≤ q k-1/8 := by
    by_contra! hbad
    have h := mul_lt_mul_of_pos_right (show q k-q (k+1) < 1/8 by linarith)
      (by have := hq k; positivity : 0 < 2*(2*q k+1))
    linarith [hg k]
  obtain ⟨K,hK,hc⟩ := coarse_phase q hq (by norm_num) hcoarse
  have hw := warm_four q K hm hK.le (fun k hk ↦ by
    have hf := hg k
    have hdrop := sub_nonneg.mpr (hm (Nat.le_succ k))
    nlinarith [mul_nonneg hdrop (sub_nonneg.mpr hk)])
  obtain ⟨j,hj,hacc⟩ := log_phase (fun k ↦ 49/16*q (K+4+k)) (p := 3/2) (by norm_num) he he2
    (fun k ↦ by have := hq (K+4+k); positivity) (by simp; linarith) (fun k ↦ by
      let r := q (K+4+k)
      have hr : 0 ≤ r := hq _
      have hs : 0 ≤ 49/16*r := by positivity
      have hid : (49/16*r)^(3/2 : ℝ) = (49/16*r)*(7/4*Real.sqrt r) := by
        rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add' hs (by norm_num),Real.rpow_one,
          ← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num)]
        norm_num
      change 49/16*q (K+4+(k+1)) ≤ (49/16*r)^(3/2 : ℝ)
      rw [← Nat.add_assoc, hid]
      have h := hlocal (K+4+k) ((hm (by omega : K ≤ K+4+k)).trans (by linarith))
      change q (K+4+k+1) ≤ 7/4*r*Real.sqrt r at h
      linarith)
  apply (hm (show K+4+j ≤ N by exact_mod_cast (by linarith : (K:ℝ)+4+j ≤ N))).trans
  linarith [hq (K+4+j)]

theorem linear_phase (g : ℕ → ℝ) {B A e : ℝ} (hB : 0 < B) (hA : 0 < A)
    (he : 0 < e) (h0 : g 0 ≤ A) (hn : ∀ k, 0 ≤ g k)
    (hstep : ∀ k, g (k+1) ≤ (1-1/B)*g k) (N : ℕ) (hN : B*Real.log (A/e) ≤ N) :
    g N ≤ e := by
  have hiter (k : ℕ) : g k ≤ Real.exp (-(k:ℝ)/B)*A := by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have hfac : 1-1/B ≤ Real.exp (-1/B) := by simpa [neg_div,sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(1/B))
      calc
        _ ≤ Real.exp (-1/B)*g k := (hstep k).trans (mul_le_mul_of_nonneg_right hfac (hn k))
        _ ≤ Real.exp (-1/B)*(Real.exp (-(k:ℝ)/B)*A) := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc,← Real.exp_add]; push_cast; ring_nf
  have hlog : -(N:ℝ)/B ≤ -Real.log (A/e) := by
    have hh := (le_div_iff₀ hB).2 (by linarith : Real.log (A/e)*B ≤ N)
    simpa [neg_div] using neg_le_neg hh
  apply (hiter N).trans
  calc
    _ ≤ Real.exp (-Real.log (A/e))*A := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hlog) hA.le
    _ = e := by rw [Real.exp_neg,Real.exp_log (div_pos hA he)]; field_simp

theorem positive_floor_budget (g : ℕ → ℝ) {L μ c e : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (hc : 0 < c) (he : 0 < e) (hn : ∀ k, 0 ≤ g k)
    (hstep : ∀ k, g (k+1) ≤ (1-μ/(16*L*(g k+c)+2*μ))*g k) (N : ℕ) :
    ((0 < g 0 ∧ (2+16*L*(g 0+c)/μ)*Real.log (g 0/e) ≤ N) → g N ≤ e) ∧
    (36*L*g 0/μ + (18+32*L*c/μ)*max (Real.log (max c (μ/L)/e)) 0 ≤ N → g N ≤ e) := by
  let den (k : ℕ) := 16*L*(g k+c)+2*μ
  have hden (k : ℕ) : 0 < den k := by dsimp [den]; have := hn k; positivity
  have hm : Antitone g := antitone_nat_of_succ_le fun k ↦ by
    have hh := mul_nonneg (div_nonneg hμ.le (hden k).le) (hn k)
    change 0 ≤ μ/(16*L*(g k+c)+2*μ)*g k at hh
    linarith [hstep k]
  have hlinear (k : ℕ) {B : ℝ} (hB : 0 < B) (hbound : den k ≤ B*μ) :
      g (k+1) ≤ (1-1/B)*g k := by
    have hrat : 1/B ≤ μ/den k := (div_le_div_iff₀ hB (hden k)).mpr (by linarith)
    have hh := mul_le_mul_of_nonneg_right hrat (hn k)
    change 1/B*g k ≤ μ/(16*L*(g k+c)+2*μ)*g k at hh
    linarith [hstep k]
  constructor
  · rintro ⟨hg,hN⟩
    apply linear_phase g (B := 2+16*L*(g 0+c)/μ) (by positivity) hg he le_rfl hn _ N hN
    intro k
    apply hlinear _ (by positivity)
    dsimp [den]
    have hmul := mul_le_mul_of_nonneg_left (hm (Nat.zero_le k)) hL.le
    have heq : (2+16*L*(g 0+c)/μ)*μ = 2*μ+16*L*(g 0+c) := by field_simp
    rw [heq]; linarith
  · intro hN
    let a := max c (μ/L-c)
    let b := μ/(36*L)
    have hb : 0 < b := div_pos hμ (by positivity)
    have hcoarse (k : ℕ) (hk : a ≤ g k) : g (k+1) ≤ g k-b := by
      have hc1 := (le_max_left c (μ/L-c)).trans hk
      have hc2 := (le_max_right c (μ/L-c)).trans hk
      have hμb : μ ≤ (g k+c)*L := (div_le_iff₀ hL).1 (by linarith)
      have hratio : μ/(36*L) ≤ μ*g k/den k := by
        rw [div_le_div_iff₀ (by positivity) (hden k)]
        dsimp [den]
        apply (mul_le_mul_iff_right₀ hμ).mpr
          (by nlinarith [mul_le_mul_of_nonneg_left hc1 hL.le] : 16*L*(g k+c)+2*μ ≤ g k*(36*L)) |>.trans_eq ?_
        ring
      change g (k+1) ≤ g k-μ/(36*L)
      have hh : μ*g k/den k = μ/(16*L*(g k+c)+2*μ)*g k := by dsimp [den]; ring
      rw [hh] at hratio
      linarith [hstep k]
    obtain ⟨K,hK,hKb⟩ := coarse_phase g hn hb hcoarse
    have hkN : (K:ℝ) ≤ 36*L*g 0/μ := by
      change (K:ℝ)*(μ/(36*L)) ≤ g 0 at hKb
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hKb
      apply (le_div_iff₀ hμ).mpr (by linarith)
    let B := 18+32*L*c/μ
    let A := max c (μ/L)
    have hB : 0 < B := by dsimp [B]; positivity
    have hA : 0 < A := hc.trans_le (le_max_left _ _)
    have haA : a ≤ A := max_le (le_max_left _ _) ((sub_le_self _ hc.le).trans (le_max_right _ _))
    have hNK : K ≤ N := by
      have hh := mul_nonneg hB.le (le_max_right (Real.log (A/e)) 0)
      exact_mod_cast (by linarith : (K:ℝ) ≤ N)
    let j := N-K
    have hj : K+j=N := Nat.add_sub_of_le hNK
    rw [← hj]
    refine linear_phase (fun i ↦ g (K+i)) hB hA he (by simpa using hK.le.trans haA)
      (fun i ↦ hn _) ?_ j ?_
    · intro i
      rw [← Nat.add_assoc]
      apply hlinear _ hB
      have hgk : g (K+i) ≤ a := (hm (Nat.le_add_right _ _)).trans hK.le
      have hcap : g (K+i)+c ≤ 2*c+μ/L := by
        have hle : a ≤ c+μ/L := max_le (le_add_of_nonneg_right (div_nonneg hμ.le hL.le)) (by linarith)
        linarith
      have heq : B*μ = 18*μ+32*L*c := by dsimp [B]; field_simp
      have hmul := mul_le_mul_of_nonneg_left hcap hL.le
      rw [heq]
      dsimp [den]
      have hcancel : L*(μ/L)=μ := by field_simp
      linarith
    · have hh := mul_le_mul_of_nonneg_left (le_max_left (Real.log (A/e)) 0) hB.le
      have hj' : (K:ℝ)+j = N := by exact_mod_cast hj
      change 36*L*g 0/μ+B*max (Real.log (A/e)) 0 ≤ N at hN
      linarith

end GaussNewton.Upper
