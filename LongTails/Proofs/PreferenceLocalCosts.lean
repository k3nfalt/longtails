import LongTails.Proofs.PreferenceBudgetScales
import LongTails.Proofs.PreferenceReferenceDrift

open LongTails.Setups.FlatPreferenceConvex LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Proofs.PreferenceBudgetScales LongTails.Proofs.PreferenceSearchCosts

namespace LongTails.Proofs.PreferenceLocalCosts

noncomputable def multiplier (p : Params) : ℝ := (2:ℝ)^(p.k+1+20)*(1+p.C/p.c)*forecast p

noncomputable def growthCost (p : Params) (ε : ℝ) : ℝ :=
  (multiplier p*8192^(p.k-1))^2*(p.d:ℝ)^(p.k+1)/(p.c*ε^(p.k+1))^2

noncomputable def descentCost (p : Params) (ε : ℝ) : ℝ :=
  (((2:ℝ)^(p.k+1+20)*(1+p.C/p.c)*shrink p*(8*forecast p)^(p.k-1)*p.d)/(p.c*ε^(p.k+1)))^2

noncomputable def levels (p : Params) := Nat.clog 2 ⌈128*Real.sqrt p.d⌉₊ + 1
noncomputable def weight (p : Params) : ℝ := if p.k=1 then levels p+1 else 1

lemma multiplier_large {p : Params} (hc : 0 < p.c) (hC : p.c ≤ p.C) (hk : 0<p.k) :
    (2:ℝ)^52*(p.k+1:ℕ) ≤ multiplier p := by
  let q := p.k+1
  let K := 1+p.C/p.c
  have hK : 1 ≤ K := by unfold K; linarith only [div_nonneg (hc.le.trans hC) hc.le]
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 20≤q+20 by omega)
  have hf := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤65536) (show 2≤q by dsimp [q]; omega)
  have h := mul_le_mul hp hf (by norm_num : (0:ℝ) ≤ 65536^2) (by positivity : 0 ≤ (2:ℝ)^(q+20))
  have h3 := one_le_pow₀ hK (n := 3)
  change _ ≤ (2:ℝ)^(q+20)*K*(65536^q*(q:ℝ)*K^2)
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  calc
    _ = (2^20*65536^2:ℝ)*(q:ℝ) := by ring
    _ ≤ (2^(q+20)*65536^q)*(q:ℝ) := mul_le_mul_of_nonneg_right h hq
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2:ℝ)^(q+20)*65536^q*q by positivity)]

lemma growth_eq (p : Params) (hk : 0<p.k) (ε : ℝ) :
    growthCost p ε = (multiplier p*p.d/(p.c*ε^2*(firstHeight p.d ε)^(p.k-1)))^2 := by
  let v := p.k-1
  have hq : p.k+1 = v+2 := by dsimp [v]; omega
  have hd : 0 ≤ (p.d:ℝ) := Nat.cast_nonneg _
  have hdv : (Real.sqrt (p.d:ℝ)^v)^2 = (p.d:ℝ)^v := by rw [← pow_mul,Nat.mul_comm v,pow_mul,Real.sq_sqrt hd]
  unfold growthCost firstHeight
  rw [hq]
  change (multiplier p * 8192^v)^2 * (p.d:ℝ)^(v+2)/(p.c*ε^(v+2))^2 =
    (multiplier p*p.d/(p.c*ε^2*(ε/(8192*Real.sqrt p.d))^v))^2
  simp only [mul_pow,pow_add,div_eq_mul_inv,mul_inv_rev]
  ring_nf
  rw [← Real.sq_sqrt hd]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _),inv_inv]
  ring

lemma scan_cost {p : Params} (hk : 0<p.k) (hc : 0<p.c) (hC : p.c≤p.C)
    {G ε δ : ℝ} (hε : 0<ε) (hG : ε ≤ G) (hδ : 0<δ) (hδ' : δ≤1)
    (hwin : p.c*(2*G)^(p.k+1) ≤ 1) :
    ((scan p G ε δ).calls:ℝ) ≤ growthCost p ε*Real.log (128/δ) := by
  let b := firstHeight p.d ε
  let q := p.k+1
  let J := Nat.clog 2 ⌈G/b⌉₊
  let Z := Real.log (128/δ)
  have hd : 1 ≤ (p.d:ℝ) := by exact_mod_cast NeZero.pos p.d
  have hs := Real.one_le_sqrt.mpr hd
  have hb : 0 < b := by dsimp [b,firstHeight]; positivity
  have hbg : b ≤ G := (div_le_self hε.le (by linarith only [hs] : 1 ≤ 8192*Real.sqrt p.d)).trans hG
  have hlow := (one_le_div hb).mpr hbg
  have htop := (dyadic_cover hlow).2
  have hZ : 0 ≤ Z := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  let C := (2:ℝ)^40*(p.k+1:ℝ)*Z/(p.c^2*b^(2*q))
  have hcoef : 0 ≤ C := by dsimp [C]; positivity
  change ((Block.iterate (scanStage p ε δ) (J+1)).calls:ℝ) ≤ _
  rw [iterate_calls,Nat.cast_sum]
  have hstep (j) (hj : j ∈ Finset.range (J+1)) := scan_stage_cost p hδ hδ' hk hc j hb (by
    have hle : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hu : levelHeight p.d ε j ≤ 2*G := by
      apply (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hle).trans htop) hb.le).trans
      change 2*(G/b)*b ≤ 2*G
      field_simp
      rfl
    have hn : 0 ≤ levelHeight p.d ε j := mul_nonneg (pow_nonneg (by norm_num) _) hb.le
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu _) hc.le).trans hwin)
  refine (Finset.sum_le_sum hstep).trans ?_
  change ∑ j ∈ Finset.range (J+1), C*((((j:ℝ)+1)^2)/2^j) ≤ _
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (powers_with_linear_weight (J+1)) hcoef).trans ?_
  rw [growth_eq p hk ε]
  let v := p.k-1
  have hq : q=v+2 := by dsimp [q,v]; omega
  have hM := multiplier_large hc hC hk
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.k)
  have hM' : (2:ℝ)^96*(q:ℝ) ≤ (multiplier p)^2 := by
    change (2:ℝ)^52*(q:ℝ) ≤ _ at hM
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (2:ℝ)^52*(q:ℝ)) hM 2
    nlinarith only [h,mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg (α := ℝ) q),hq1]
  have he : ε^4 = 8192^4*(p.d:ℝ)^2*b^4 := by
    have he' : ε = b*(8192*Real.sqrt p.d) := (div_mul_cancel₀ _ (by positivity : 8192*Real.sqrt (p.d:ℝ) ≠ 0)).symm
    calc
      ε^4 = (b*(8192*Real.sqrt p.d))^4 := congrArg (·^4) he'
      _ = _ := by rw [mul_pow,mul_pow,show Real.sqrt (p.d:ℝ)^4 = (p.d:ℝ)^2 by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (zero_le_one.trans hd)]]; ring
  dsimp only [C]
  change _ ≤ (multiplier p*p.d/(p.c*ε^2*b^v))^2*Z
  rw [div_pow,mul_pow (p.c*ε^2),mul_pow p.c,← pow_mul ε,he,hq,show 2*(v+2)= 2*v+4 by omega,pow_add,← pow_mul b,Nat.mul_comm v 2]
  push_cast at *
  field_simp
  dsimp [q] at hM'
  push_cast at hM'
  nlinarith only [mul_le_mul_of_nonneg_right hM' hZ,mul_nonneg (show 0 ≤ (p.k:ℝ)+1 by positivity) hZ]

lemma growth_heights (p : Params) {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : i < levels p) :
    0 < levelHeight p.d ε i ∧ levelHeight p.d ε i ≤ ε ∧ ε ≤ 8192*Real.sqrt p.d*levelHeight p.d ε i := by
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast NeZero.pos p.d
  have hs := Real.one_le_sqrt.mpr hd
  let b := firstHeight p.d ε
  have hb : 0 < b := by dsimp [b,firstHeight]; positivity
  have hsl := (dyadic_cover (by linarith only [hs] : 1 ≤ 128*Real.sqrt p.d)).2
  have hle : i ≤ Nat.clog 2 ⌈128*Real.sqrt p.d⌉₊ := Nat.le_of_lt_succ hi
  have hi' := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hle).trans hsl
  have hid : 8192*Real.sqrt p.d*b = ε := mul_div_cancel₀ _ (by positivity)
  change 0 < 2^i*b ∧ 2^i*b ≤ ε ∧ ε ≤ 8192*Real.sqrt p.d*(2^i*b)
  exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_right hi' hb.le,hid,mul_nonneg (zero_le_one.trans hs) hb.le],
    by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := i)) (mul_nonneg (by positivity : 0≤8192*Real.sqrt p.d) hb.le),hid]⟩

lemma growth_stage_cost {p : Params} (hk : 0<p.k) (hc : 0<p.c) (hC : p.c≤p.C)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) (hδ' : δ≤1) (hs : p.c*ε^(p.k+1) ≤ 1)
    (i : ℕ) (hi : i < levels p) :
    ((growthStage p ε δ i).calls:ℝ) ≤
      4096*Real.log (128*((i:ℝ)+1)*(i+2)/δ)*growthCost p ε/2^(2*(p.k-1)*i) := by
  let q := p.k+1
  let v := p.k-1
  let u := levelHeight p.d ε i
  let b := firstHeight p.d ε
  let A := multiplier p
  let d := (p.d:ℝ)
  let D := A*d/(p.c*ε^2*u^v)
  have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast NeZero.pos p.d
  have hd' := zero_lt_one.trans_le hd
  have hq : q=v+2 := by dsimp [q,v]; omega
  obtain ⟨hu,hue,heu⟩ := growth_heights p hε hi
  change 0 < u at hu
  change u ≤ ε at hue
  change ε ≤ 8192*Real.sqrt d*u at heu
  have hA := multiplier_large hc hC hk
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.k)
  have hlarge : 16*(8192:ℝ)^2 ≤ A := by
    change (2:ℝ)^52*(q:ℝ) ≤ A at hA
    linarith only [hA,hq1]
  have hAp : 1 ≤ A := by linarith only [hlarge]
  have hden : 0 < p.c*ε^2*u^v := by positivity
  have hD : 1 ≤ D := by
    apply (one_le_div hden).mpr
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hue v) (show 0≤p.c*ε^2 by positivity)
    have he : p.c*ε^2*ε^v = p.c*ε^q := by rw [hq,pow_add]; ring
    rw [he] at h₁
    exact (h₁.trans hs).trans (one_le_mul_of_one_le_of_one_le hAp hd)
  have htest : 256/(p.c*(2*u)^q)^2 ≤ D^2 := by
    have huq : (2*u)^q ≥ u^q := pow_le_pow_left₀ hu.le (by linarith) _
    have hsq := pow_le_pow_left₀ hε.le heu 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hd'.le] at hsq
    have hbound : 16*ε^2*u^v ≤ A*d*(2*u)^q := by
      have h₁ := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 16*u^v by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ d*u^q by positivity)
      have h₃ := mul_le_mul_of_nonneg_left huq (show 0≤A*d by positivity)
      rw [hq,pow_add] at h₂
      rw [show u^q=u^v*u^2 by rw [hq,pow_add]] at h₃
      linarith only [h₁,h₂,h₃]
    have hy : 0 < p.c*(2*u)^q := by positivity
    have hh : 16/(p.c*(2*u)^q) ≤ D := (div_le_div_iff₀ hy hden).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hbound hc.le])
    simpa only [div_pow,show (16:ℝ)^2=256 by norm_num] using pow_le_pow_left₀ (div_nonneg (by norm_num) hy.le) hh 2
  have hD2 : 1 ≤ D^2 := one_le_pow₀ hD
  have hN := rounded hD2
  have hT := Nat.ceil_mono htest
  have hT' : (⌈256/(p.c*(2*u)^q)^2⌉₊:ℝ) ≤ 2*D^2 := ((Nat.cast_le (α := ℝ)).mpr hT).trans hN
  rw [growthStage,growthLevel_calls]
  change (((trials δ i+1)*(⌈D^2⌉₊+⌈256/(p.c*(2*u)^q)^2⌉₊):ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_add ⌈D^2⌉₊]
  have h := mul_le_mul (trial_count hδ hδ' i) (add_le_add hN hT') (by positivity) (by
    have he := trial_count hδ hδ' i
    exact (Nat.cast_nonneg (trials δ i+1)).trans he)
  refine h.trans_eq ?_
  have he : D^2 = growthCost p ε / 2^(2*v*i) := by
    rw [growth_eq p hk ε]
    change (A*d/(p.c*ε^2*(2^i*b)^v))^2 = (A*d/(p.c*ε^2*b^v))^2/2^(2*v*i)
    rw [mul_pow (2^i:ℝ) b,show 2*v*i=i*v*2 by ring,pow_mul,pow_mul]
    ring
  rw [he]
  ring

lemma growth_cost {p : Params} (hk : 0<p.k) (hc : 0<p.c) (hC : p.c≤p.C)
    {ε δ : ℝ} (hε : 0<ε) (hδ : 0<δ) (hδ' : δ≤1) (hs : p.c*ε^(p.k+1) ≤ 1) :
    ((grow p ε δ).calls:ℝ) ≤ (2:ℝ)^18*growthCost p ε*weight p*(Real.log (128/δ)+Real.log (weight p)) := by
  let Z := Real.log (128/δ)
  let C := growthCost p ε
  let J := levels p
  have hC0 : 0 ≤ C := by dsimp only [C,growthCost]; positivity
  have hZ : 1 ≤ Z := (log_large hδ hδ').trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ.le))
  change ((Block.iterate _ J).calls:ℝ) ≤ _
  rw [iterate_calls,Nat.cast_sum]
  refine (Finset.sum_le_sum (fun j hj => growth_stage_cost hk hc hC hε hδ hδ' hs j (Finset.mem_range.mp hj))).trans ?_
  by_cases H : p.k=1
  · let U := (J:ℝ)+1
    have hU : 1 ≤ U := by dsimp only [U]; linarith only [Nat.cast_nonneg (α := ℝ) J]
    have hU0 := zero_lt_one.trans_le hU
    have hu := Real.log_nonneg hU
    have hw : weight p=U := by simp only [weight,H,ite_true,U,J]
    have hle (i : ℕ) (hi : i ∈ Finset.range J) : Real.log (128*((i:ℝ)+1)*(i+2)/δ) ≤ Z+2*Real.log U := by
      have hi' : (i:ℝ)+1 ≤ J := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have ha : (i:ℝ)+1 ≤ U := by dsimp [U]; linarith
      have hb : (i:ℝ)+2 ≤ U := by dsimp [U]; linarith
      rw [show 128*((i:ℝ)+1)*(i+2)/δ = (128/δ)*(((i:ℝ)+1)*(i+2)) by ring,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
      linarith only [Real.log_le_log (by positivity : 0<(i:ℝ)+1) ha,Real.log_le_log (by positivity : 0<(i:ℝ)+2) hb]
    rw [hw]
    simp only [H,Nat.sub_self,Nat.mul_zero,Nat.zero_mul,pow_zero,div_one]
    have hh := Finset.sum_le_sum (s := Finset.range J) (fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle i hi) (by norm_num : (0:ℝ)≤4096)) hC0)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
    refine hh.trans ?_
    change (J:ℝ)*_ ≤ (2:ℝ)^18*C*U*(Z+Real.log U)
    dsimp [U]
    nlinarith only [mul_nonneg hC0 (mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (zero_le_one.trans hZ)),mul_nonneg hC0 (zero_le_one.trans hZ),
      mul_nonneg hC0 (mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hu),mul_nonneg hC0 hu]
  · have hw : weight p = 1 := ite_eq_right H
    rw [hw,Real.log_one,add_zero,mul_one]
    have hh (j : ℕ) : 4096*Real.log (128*((j:ℝ)+1)*(j+2)/δ)*C/2^(2*(p.k-1)*j) ≤
        (16384*C*Z)*(((j:ℝ)+1)^2/2^j) := by
      have he : j ≤ 2*(p.k-1)*j := by
        have h := Nat.mul_le_mul_right j (show 1≤2*(p.k-1) by omega); simpa using h
      have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) he
      have hl := level_log hδ hδ' j
      have hb : 0 ≤ Real.log (128*((j:ℝ)+1)*(j+2)/δ) := Real.log_nonneg ((one_le_div hδ).mpr (by nlinarith only [hδ',Nat.cast_nonneg (α := ℝ) j,sq_nonneg (j:ℝ)]))
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (2:ℝ)^j) hp).trans ?_
      rw [← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^j)]
      change Real.log (128*((j:ℝ)+1)*(j+2)/δ) ≤ 4*((j:ℝ)+1)*Z at hl
      nlinarith only [mul_le_mul_of_nonneg_right hl hC0,mul_nonneg (mul_nonneg hC0 (zero_le_one.trans hZ)) (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (by positivity : 0≤(j:ℝ)+1))]
    refine (Finset.sum_le_sum (fun j _ => hh j)).trans ?_
    rw [← Finset.mul_sum]
    have hb := mul_le_mul_of_nonneg_left (powers_with_linear_weight J) (show 0≤16384*C*Z by positivity)
    nlinarith only [hb,mul_nonneg hC0 (zero_le_one.trans hZ)]


noncomputable def postAmplitude (p : Params) := (2:ℝ)^(p.k+1+20)*(1+p.C/p.c)*shrink p*(8*forecast p)^(p.k-1)

lemma post_amplitude {p : Params} (hc : 0<p.c) (hC : p.c≤p.C) :
    (4:ℝ)^(p.k+1) ≤ postAmplitude p := by
  let q := p.k+1
  let K := 1+p.C/p.c
  let F := forecast p
  have hK : 1 ≤ K := by dsimp [K]; linarith only [div_nonneg (hc.le.trans hC) hc.le]
  have hF : 1 ≤ F := PreferenceReferenceDrift.forecast_one hc hC
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p.k)
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4) (by linarith only [hF] : 4≤512*F) q
  have hpos : (0:ℝ) ≤ (512*F)^q := by positivity
  have h8 : 1 ≤ (8*F)^(p.k-1) := one_le_pow₀ (by linarith only [hF])
  have haux := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := q+20)) (one_le_pow₀ hK (n := 3))) (one_le_mul_of_one_le_of_one_le hq h8)
  change _ ≤ (2:ℝ)^(q+20)*K*(256*(512*F)^q*(q:ℝ)*K^2)*(8*F)^(p.k-1)
  nlinarith only [hpow,mul_le_mul_of_nonneg_right haux hpos,hpos]

lemma final_cost {p : Params} (hc : 0<p.c) (hC : p.c≤p.C) {ε δ : ℝ} (hε : 0<ε)
    (hδ : 0<δ) (hδ' : δ≤1) (hs : p.c*ε^(p.k+1) ≤ 1) :
    ((post p ε δ).calls:ℝ) + ⌈128*Real.log (16/δ)/(p.c*(ε/4)^(p.k+1))^2⌉₊ ≤
      512*descentCost p ε*Real.log (128/δ) := by
  let q := p.k+1
  let P := postAmplitude p
  let Y := p.c*ε^q
  let T := Real.log (16/δ)
  have hT : 1 ≤ T := log_large hδ hδ'
  have hZ : T ≤ Real.log (128/δ) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast NeZero.pos p.d
  have hY : 0 < Y := mul_pos hc (pow_pos hε _)
  have hP : (4:ℝ)^q ≤ P := post_amplitude hc hC
  have hP' := (one_le_pow₀ (by norm_num : (1:ℝ)≤4) (n := q)).trans hP
  have hpd : P ≤ P*p.d := le_mul_of_one_le_right (zero_le_one.trans hP') hd
  have hR : 1 ≤ P*p.d/Y := (one_le_div hY).mpr (hs.trans (hP'.trans hpd))
  let X := (P*p.d/Y)^2
  have hX : 1 ≤ X := one_le_pow₀ hR
  have hpost := rounded (one_le_mul_of_one_le_of_one_le hX hT)
  have htest : 128*T/(p.c*(ε/4)^q)^2 = 128*T*((4:ℝ)^q/Y)^2 := by
    dsimp only [Y]; rw [div_pow]; ring_nf; simp
  have h1 : 1 ≤ (4:ℝ)^q/Y := (one_le_div hY).mpr (hs.trans (one_le_pow₀ (by norm_num) (n := q)))
  have h2 : 1 ≤ 128*T*((4:ℝ)^q/Y)^2 := one_le_mul_of_one_le_of_one_le
    (by linarith only [hT]) (one_le_pow₀ h1)
  have hsmall := pow_le_pow_left₀ (div_nonneg (pow_nonneg (by norm_num) _) hY.le) (div_le_div_of_nonneg_right (hP.trans hpd) hY.le) 2
  rw [post,descent_calls]
  change (⌈X*T⌉₊:ℝ)+(⌈128*T/(p.c*(ε/4)^q)^2⌉₊:ℝ) ≤ 512*X*Real.log (128/δ)
  rw [htest]
  change ((4:ℝ)^q/Y)^2 ≤ X at hsmall
  nlinarith only [hpost,rounded h2,mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans hT),
    mul_le_mul_of_nonneg_left hZ (zero_le_one.trans hX),mul_nonneg (zero_le_one.trans hX) (zero_le_one.trans hT)]

lemma local_cost {p : Params} (hk : 0<p.k) (hc : 0<p.c) (hC : p.c≤p.C)
    {G ε δ : ℝ} (hε : 0<ε) (hG : ε ≤ G) (hδ : 0<δ) (hδ' : δ≤1)
    (hwin : p.c*(2*G)^(p.k+1) ≤ 1) :
    ((localSearch p G ε δ).calls:ℝ) ≤ (2:ℝ)^20 * (
      growthCost p ε * weight p*(Real.log (128/δ)+Real.log (weight p)) + descentCost p ε*Real.log (128/δ)) := by
  have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (show ε≤2*G by linarith) (p.k+1)) hc.le).trans hwin
  have hs := scan_cost hk hc hC hε hG hδ hδ' hwin
  have hg := growth_cost hk hc hC hε hδ hδ' he
  have hp := final_cost hc hC hε hδ hδ' he
  have hW : 1 ≤ weight p := by unfold weight; split <;> simp
  have hlog := Real.log_nonneg hW
  have hZ := (log_large hδ hδ').trans (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num : (16:ℝ)≤128) hδ.le))
  have hG0 : 0 ≤ growthCost p ε := by unfold growthCost; positivity
  have hP0 : 0 ≤ descentCost p ε := sq_nonneg _
  have hmain : growthCost p ε * Real.log (128/δ) ≤ growthCost p ε*weight p*(Real.log (128/δ)+Real.log (weight p)) :=
    mul_le_mul (le_mul_of_one_le_right hG0 hW) (le_add_of_nonneg_right hlog)
      (zero_le_one.trans hZ) (mul_nonneg hG0 (zero_le_one.trans hW))
  change (((repeatedScore (d := p.d) _).calls+((post p ε δ).calls+((grow p ε δ).calls+(scan p G ε δ).calls)):ℕ):ℝ) ≤ _
  rw [score_calls]
  push_cast
  linarith only [hs,hg,hp,hmain,
    mul_nonneg hP0 (zero_le_one.trans hZ),mul_nonneg (mul_nonneg hG0 (zero_le_one.trans hW)) (add_nonneg (zero_le_one.trans hZ) hlog)]


end LongTails.Proofs.PreferenceLocalCosts
