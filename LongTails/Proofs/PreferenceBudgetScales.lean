import LongTails.Proofs.PreferenceSearchCosts

open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch

namespace LongTails.Proofs.PreferenceBudgetScales

lemma rounded {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  have h := Nat.ceil_lt_add_one (zero_le_one.trans hx)
  linarith

lemma log_large {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) : 1 ≤ Real.log (16/δ) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  apply (le_div_iff₀ hδ).mpr
  linarith only [Real.exp_one_lt_three,mul_le_mul_of_nonneg_left hδ' (Real.exp_pos 1).le]

lemma trial_count {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (j : ℕ) :
    ((trials δ j+1:ℕ):ℝ) ≤ 1024*Real.log (128*((j:ℝ)+1)*(j+2)/δ) := by
  let b := 128*((j:ℝ)+1)*(j+2)/δ
  have hb : 16/δ ≤ b := div_le_div_of_nonneg_right (by nlinarith only [Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)]) hδ.le
  have hlog := (log_large hδ hδ').trans (Real.log_le_log (by positivity) hb)
  have h := Nat.ceil_lt_add_one (by linarith only [hlog] : 0 ≤ 512*Real.log b)
  change ((⌈512*Real.log b⌉₊+1:ℕ):ℝ) ≤ 1024*Real.log b
  push_cast
  linarith

lemma count_ratio {q : ℕ} (hq : 2 ≤ q) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    (scoutCount q j:ℝ)/((2:ℝ)^j*b)^(2*q) ≤ 8192/(2^j*b^(2*q)) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [scoutCount,Nat.cast_pow,Nat.cast_ofNat,mul_pow,pow_add (2:ℝ) ((q+1)*j) 13,← pow_mul]
  have hle : (q+1)*j + j ≤ j*(2*q) := by
    have h := Nat.mul_le_mul_right j (show q+1+1 ≤ 2*q by omega)
    rw [Nat.add_mul,one_mul,Nat.mul_comm (2*q)] at h
    exact h
  have hh := pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) hle
  rw [pow_add] at hh
  norm_num at *
  nlinarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hb.le (2*q))]

lemma scout_log (q j : ℕ) (hq : 1 ≤ q) : Real.log (2048*(scoutCount q j:ℝ)) ≤ 24*q*((j:ℝ)+1) := by
  have hid : 2048*(scoutCount q j:ℝ) = (2:ℝ)^((q+1)*j+24) := by
    change 2048*(((2:ℕ)^((q+1)*j+13):ℕ):ℝ) = _
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_add]
    ring
  rw [hid,Real.log_pow]
  push_cast
  have hL := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  nlinarith only [mul_le_mul_of_nonneg_left hL (show 0 ≤ ((q:ℝ)+1)*j+24 by positivity),
    mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg (α := ℝ) j),hq',Nat.cast_nonneg (α := ℝ) j]

lemma scan_stage_cost (p : Params) {ε δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hk : 0 < p.k) (hc : 0 < p.c)
    (j : ℕ) (hb : 0 < firstHeight p.d ε) (hsmall : p.c*(levelHeight p.d ε j)^(p.k+1) ≤ 1) :
    ((scanStage p ε δ j).calls:ℝ) ≤
      (2:ℝ)^40*(p.k+1:ℝ)*Real.log (128/δ)/(p.c^2*(firstHeight p.d ε)^(2*(p.k+1)))*
        (((j:ℝ)+1)^2/2^j) := by
  let q := p.k+1
  let u := levelHeight p.d ε j
  let b := firstHeight p.d ε
  let M := scoutCount q j
  let y := p.c*u^q
  have hu : 0 < u := mul_pos (pow_pos (by norm_num) _) hb
  have hy : 0 < y := mul_pos hc (pow_pos hu _)
  have hq : 2 ≤ q := by dsimp [q]; omega
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (Nat.one_le_pow _ _ (by decide : 0<2))
  have hlog : 1 ≤ Real.log (2048*(M:ℝ)) := (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith only [Real.exp_one_lt_three,hm])
  have hys : y^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hy.le hsmall 2
  have hn := rounded (show 1 ≤ 32*Real.log (2048*(M:ℝ))/y^2 from
    (le_div_iff₀ (sq_pos_of_pos hy)).mpr (by linarith only [hys,hlog]))
  rw [scanStage,PreferenceSearchCosts.scanLevel_calls]
  push_cast
  let Z := Real.log (128/δ)
  have hZ : 0 < Z := zero_lt_one.trans_le ((log_large hδ hδ').trans (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by norm_num : (16:ℝ)≤128) hδ.le)))
  have hg := (trial_count hδ hδ' j).trans (mul_le_mul_of_nonneg_left (PreferenceSearchCosts.level_log hδ hδ' j) (by norm_num : (0:ℝ)≤1024))
  have hsc := scout_log q j (by omega)
  have hns : (⌈32*Real.log (2048*(M:ℝ))/y^2⌉₊:ℝ) ≤ 1536*q*((j:ℝ)+1)/y^2 := by
    refine hn.trans ?_
    rw [mul_div_assoc',div_le_div_iff_of_pos_right (sq_pos_of_pos hy)]
    linarith only [hsc]
  have hden : y^2 = p.c^2*u^(2*q) := by dsimp [y]; rw [mul_pow,← pow_mul,Nat.mul_comm]
  have hraw := mul_le_mul (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg M)) hns (Nat.cast_nonneg _) (by positivity)
  change (trials δ j+1:ℝ)*M*(⌈32*Real.log (2048*(M:ℝ))/y^2⌉₊:ℝ) ≤ _
  push_cast at hraw
  refine hraw.trans ?_
  have hratio := count_ratio hq j hb
  change (M:ℝ)/u^(2*q) ≤ 8192/(2^j*b^(2*q)) at hratio
  have he : 1024*(4*((j:ℝ)+1)*Z)*(M:ℝ)*(1536*q*((j:ℝ)+1)/y^2) =
      (4096*1536*(q:ℝ)*Z*((j:ℝ)+1)^2/p.c^2)*((M:ℝ)/u^(2*q)) := by rw [hden]; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left hratio (by positivity : 0≤4096*1536*(q:ℝ)*Z*((j:ℝ)+1)^2/p.c^2)).trans ?_
  change _ ≤ (2:ℝ)^40*(p.k+1:ℝ)*Z/(p.c^2*b^(2*q))*(((j:ℝ)+1)^2/2^j)
  have h' : 4096*1536*(8192:ℝ) ≤ 2^40 := by norm_num
  dsimp only [q] at *
  push_cast
  field_simp
  exact div_le_div_of_nonneg_right h' (pow_nonneg hb.le _)

end LongTails.Proofs.PreferenceBudgetScales
