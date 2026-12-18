import LongTails.Proofs.LogisticNeighborWeights

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Real (log log_le_sub_one_of_pos log_le_log_iff log_le_log log_mul log_div log_pow log_exp log_one
  log_sqrt exp exp_log exp_pos exp_add sqrt sqrt_le_sqrt sqrt_nonneg sqrt_one sq_sqrt)

private lemma exp_room {L : ℝ} (hL : 128 ≤ L) :
    (5*L)^2 ≤ exp (L/2) ∧ 8192*10^9*sqrt L ≤ exp (L/2) := by
  have lp : 0 < L := by linarith
  have ll : log L ≤ L/5 := by
    have h := log_le_sub_one_of_pos (show 0 < L/16 by positivity)
    rw [log_div lp.ne' (by norm_num)] at h
    linarith only [hL,h,log_le_sub_one_of_pos (by norm_num : 0 < (16:ℝ))]
  constructor
  · apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_pow, log_mul (by norm_num) lp.ne', log_exp]
    norm_num only [Nat.cast_ofNat]
    linarith only [hL,ll,log_le_sub_one_of_pos (by norm_num : 0 < (5:ℝ))]
  · apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    have hm := log_le_log (by positivity : (0:ℝ) < 8192*10^9)
      (by norm_num : (8192:ℝ)*10^9 ≤ 2^43)
    rw [log_pow] at hm
    rw [log_mul (by positivity) (by positivity), log_sqrt lp.le, log_exp]
    norm_num only [Nat.cast_ofNat] at hm
    linarith only [hL,ll,hm,log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]

private lemma threshold {H L h : ℝ} (hH : 0 < H) (hlog : L = log H)
    (hL : 128 ≤ L) (hh : H*sqrt L < h) :
    4096*log h ≤ 8192*h*sqrt L/H ∧
    (8192*h*sqrt L/H)*exp (L/2) ≤ h/10^9 := by
  have lp : 0 < L := by linarith
  have hp : 0 < h := lt_trans (by positivity) hh
  have hr : 1 ≤ sqrt L := by simpa only [sqrt_one] using sqrt_le_sqrt (by linarith : 1 ≤ L)
  constructor
  · have hq : sqrt L ≤ h/H := (le_div_iff₀ hH).mpr (by linarith only [hh])
    have h₁ := mul_le_mul_of_nonneg_right hq (sqrt_nonneg L)
    rw [← sq, sq_sqrt lp.le] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hr (div_pos hp hH).le
    have h₃ := log_le_sub_one_of_pos (div_pos hp hH)
    rw [log_div hp.ne' hH.ne', ← hlog] at h₃
    rw [show 8192*h*sqrt L/H = 8192*(h/H*sqrt L) by ring]
    linarith only [h₁,h₂,h₃]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hH]
    have h₂ := mul_le_mul_of_nonneg_right (exp_room hL).2 (exp_pos (L/2)).le
    rw [← exp_add, add_halves, hlog, exp_log hH] at h₂
    rw [← hlog] at h₂
    linarith only [mul_le_mul_of_nonneg_left h₂ hp.le]

private lemma final_level {d : ℕ} {H L h : ℝ} (hH : 0 < H) (hlog : L = log H)
    (hL : 128 ≤ L) (hp : 0 < h) (hd : 4*L ≤ (d:ℝ)) :
    3*(h/10^9)*(2/3:ℝ)^d ≤ 8192*h*sqrt L/H := by
  have hpow : (2/3:ℝ)^d * H ≤ 1 := by
    apply (log_le_log_iff (by positivity) (by norm_num)).mp
    rw [log_mul (by positivity) hH.ne', log_pow, ← hlog, log_one]
    linarith only [hL,hd,mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)) (Nat.cast_nonneg d)]
  have hr : 1 ≤ sqrt L := by simpa only [sqrt_one] using sqrt_le_sqrt (by linarith : 1 ≤ L)
  apply (le_div_iff₀ hH).mpr
  linarith only [hp,mul_le_mul_of_nonneg_left hr hp.le,mul_le_mul_of_nonneg_left hpow hp.le]

private lemma cap_limit {i : ℕ} {h B D p μ : ℝ}
    (hp : 0 < h) (hd : D = h/10^9) (hB : B ≤ D*(21*p)^2)
    (hgeo : (9/10:ℝ)^i ≤ 21*p) (hμ : p/64 ≤ μ) :
    3*D*(2/3:ℝ)^i + 3*B ≤ h*p*μ/100 := by
  have pp : 0 ≤ p := by linarith only [hgeo,show 0 ≤ (9/10:ℝ)^i by positivity]
  have hd' : 0 < D := hd.symm ▸ (by positivity : 0 < h/10^9)
  have hpow : (2/3:ℝ)^i ≤ (21*p)^2 := by
    apply (pow_le_pow_left₀ (by norm_num : 0 ≤ (2/3:ℝ))
      (by norm_num : (2/3:ℝ) ≤ (9/10)^2) i).trans
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hgeo _
  have hdelay := mul_le_mul_of_nonneg_left hpow hd'.le
  subst D
  linarith only [hB,hdelay,mul_le_mul_of_nonneg_left hμ (mul_nonneg hp.le pp),
    mul_nonneg hp.le (sq_nonneg p)]

private lemma end_scale {H L κ h B c : ℝ}
    (hH : 0 < H) (hlog : L = log H) (hk : 0 < κ) (hkH : κ ≤ H)
    (hB : 0 < B) (hsmall : B * exp (L/2) ≤ h/10^9) (hc : c ≤ 3) :
    B^2*c ≤ (h/1000)^2 * (4/κ) := by
  have h₁ := pow_le_pow_left₀ (mul_nonneg hB.le (exp_pos _).le) hsmall 2
  rw [mul_pow, sq (exp _), ← exp_add, add_halves, hlog, exp_log hH] at h₁
  have h₂ := (mul_le_mul_of_nonneg_left hkH (sq_nonneg B)).trans h₁
  rw [← mul_div_assoc, le_div_iff₀ hk]
  linarith only [h₂, mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg B) hk.le),
    sq_nonneg h]

private lemma cap_room {L B D p : ℝ} (hL : 128 ≤ L) (hB : 0 < B)
    (hsmall : B * exp (L/2) ≤ D) (hmin : 1/(105*L) ≤ p) :
    B ≤ D*(21*p)^2 := by
  have lp : 0 < L := by linarith
  have one : 1 ≤ (5*L)*(21*p) := by
    linarith only [(div_le_iff₀ (by positivity : 0 < 105*L)).mp hmin]
  have big : 1 ≤ exp (L/2)*(21*p)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (exp_room hL).1 (sq_nonneg _))
    rw [← mul_pow]
    exact one_le_pow₀ one
  apply le_trans _ (mul_le_mul_of_nonneg_right hsmall (sq_nonneg (21*p)))
  rw [mul_assoc]
  exact le_mul_of_one_le_right hB.le big

lemma make_chain {n : ℕ} {H L κ h : ℝ} (hH : 0 < H) (hlog : L = Real.log H)
    (hL : 128 ≤ L) (hn : 512*L ≤ (n:ℝ)) (hk : 2^32 * L ≤ κ) (hkH : κ ≤ H)
    (hh : H * Real.sqrt L < h) :
    ∃ d : ℕ, ∃ C : Chain d, ∃ copies : Site d → ℕ, ∃ b : ℕ,
      C.h = h ∧ C.s = 4/κ ∧ C.B = 8192*h*Real.sqrt L/H ∧
      (∀ i, 0 < copies i) ∧ (∑ i, copies i)+b+1 = n ∧
      (∀ i, C.μ i = (copies i:ℝ)/(n:ℝ)) ∧
      19/20 ≤ (b:ℝ)/(n:ℝ) ∧ (b:ℝ)/(n:ℝ) ≤ 1 ∧
      (d:ℝ) ≤ 5*L ∧ (∀ i, 1/(105*L) ≤ C.π i) ∧ C.B * Real.exp (L/2) ≤ C.D := by
  have lp : 0 < L := by linarith only [hL]
  have kp : 0 < κ := by linarith only [hk,hL]
  have hr : 1 ≤ sqrt L := by simpa only [sqrt_one] using sqrt_le_sqrt (by linarith : 1 ≤ L)
  have hHh : H ≤ h := (le_mul_of_one_le_right hH.le hr).trans hh.le
  have hp : 0 < h := hH.trans_le hHh
  let d := ⌈4*L⌉₊
  let s := 4/κ
  let B := 8192*h*sqrt L/H
  let D := h/10^9
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have hdepth : (d:ℝ)+1 ≤ 5*L := by
    dsimp only [d]
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ 4*L by positivity), hL]
  have sp : 0 < s := by dsimp only [s]; positivity
  have sh : 1 ≤ s*h := by
    unfold s
    rw [div_mul_eq_mul_div, le_div_iff₀ kp]
    linarith only [hHh,hkH,hp]
  have bp : 1 ≤ B := by
    apply (le_div_iff₀ hH).mpr
    linarith only [hHh,hp,mul_le_mul_of_nonneg_left hr hp.le]
  have bpos : 0 < B := zero_lt_one.trans_le bp
  obtain ⟨bmin,bexp⟩ := threshold hH hlog hL hh
  change B * exp (L/2) ≤ D at bexp
  have bsmall : B ≤ D/1024 := by
    have hh₁ : 1024 ≤ exp (L/2) := by
      apply le_trans _ (exp_room hL).1
      nlinarith only [hL]
    linarith only [bexp,mul_le_mul_of_nonneg_left hh₁ bpos.le]
  obtain ⟨π, pos, sum, first, last, base, geo, adj⟩ := weights d
  have minπ (i) : 1/(105*L) ≤ π i := by
    exact (one_div_le_one_div_of_le (by positivity)
      (by linarith only [hdepth])).trans (base i)
  have small (i) : s ≤ π i/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    apply le_trans _ (minπ i)
    unfold s
    rw [div_mul_eq_mul_div, div_le_div_iff₀ kp (by positivity)]
    linarith only [hk,hL]
  obtain ⟨a,c,cle,ceq,al,au,bal,split⟩ := chain_diagonal hd sp π pos small adj
  obtain ⟨copies,b,cp,card,bl,bu,lo,hi,total⟩ := chain_copies hL hn hdepth π pos sum minπ
  have cap (i) := cap_limit hp (show D = h/10^9 from rfl)
    (cap_room hL bpos bexp (minπ i)) (geo i) (lo i)
  have visits : 64 * D ≤ h^2 * (s*B) := by
    have one : 1 ≤ s*h*B := one_le_mul_of_one_le_of_one_le sh bp
    dsimp only [D]
    linarith only [hp,mul_le_mul_of_nonneg_left one hp.le]
  let C : Chain d := {
    h := h, B := B, D := D, s := s, c := c, π := π
    μ := fun i => (copies i:ℝ)/(n:ℝ)
    a := a, depth := hd
    h_min := by linarith only [hL,hk,hkH,hHh]
    b_min := bmin, b_pos := bpos, b_small := bsmall
    d_eq := rfl, s_pos := sp, s_min := sh
    s_le := by apply (div_le_iff₀ kp).mpr; linarith only [hk,hL]
    c_le := cle, c_eq := ceq, norm_lower := al, norm_upper := au
    pos := pos, sum := sum, first := first, last := last
    lo := lo, hi := hi, total := total
    balance := bal, split := split, cap := cap
    end_cap := final_level hH hlog hL hp (Nat.le_ceil _)
    small_end := end_scale hH hlog kp hkH bpos bexp cle
    visits := visits }
  exact ⟨d,C,copies,b,rfl,rfl,rfl,cp,card,fun _ => rfl,bl,bu,
    by linarith only [hdepth],minπ,bexp⟩

end LongTails.Proofs.LogisticNeighbor
