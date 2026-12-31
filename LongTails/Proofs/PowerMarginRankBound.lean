import LongTails.Proofs.PowerMarginChordBound
import LongTails.Proofs.PowerMarginLink

open Real LongTails.Algorithms.PowerMarginParameters LongTails.Algorithms.PowerMarginPolicy
open LongTails.Setups.PowerMarginConvex

namespace LongTails.Proofs.PowerMarginRankBound

open PowerMarginChordBound PowerMarginLink PowerMarginScales

lemma estimate {x y s t : ℝ} (hy : 1 ≤ y) (hl : log x ≤ 64*y)
    (hs : 0 < s) (ht : s ≤ 1) (hu : s/4 ≤ t) :
    (⌈8*log x/t^2⌉₊:ℝ) ≤ 16384*y/s^2 := by
  refine le_trans (Nat.cast_le.mpr (Nat.ceil_mono (b := 8192*y/s^2) ?_)) ?_
  · rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg s),
      mul_le_mul_of_nonneg_left (show s^2 ≤ 16*t^2 by nlinarith) (by linarith : 0 ≤ y)]
  · have ha := ceil_le_twice (x := 8192*y/s^2) ((one_le_div (by positivity)).mpr (by nlinarith))
    exact ha.trans (le_of_eq (by ring))

lemma logs {Q r G a : ℝ} {M : ℕ} (hQ : 256 ≤ Q) (hG : a ≤ G) (ha : 0 < a)
    (hq : G/a ≤ Q) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (hm : Q ≤ (2:ℝ)^M) (hm' : (2:ℝ)^M ≤ 2*Q) :
    (M+1:ℝ) ≤ 4*log Q ∧ log (24*(M+1:ℝ)*2^M) ≤ 64*log Q ∧
    log (4*(262144*((M+1:ℝ)*4^M)+1)*G/(r*a)) ≤ 64*log (Q/r) := by
  have hl := Real.log_two_gt_d9
  have hQ₀ : 0 < Q := by linarith
  have hr₀ := hr.1
  have h₀ : 1 ≤ log Q := by
    rw [← exp_le_exp,exp_log hQ₀]
    linarith [Real.exp_one_lt_d9]
  have h₁ : (M+1:ℝ) ≤ 4*log Q := by
    have hh := log_le_log (by positivity) hm'
    rw [log_pow,log_mul (by norm_num) hQ₀.ne'] at hh
    nlinarith only [hh,h₀,hl,Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg M)]
  have h₂ : (M+1:ℝ) ≤ 2^M := by exact_mod_cast Nat.lt_two_pow_self (n := M)
  have h₃ : 4*(262144*((M+1:ℝ)*4^M)+1) ≤ 2^21*(2^M:ℝ)^3 := by
    rw [show (4:ℝ)^M = (2^M:ℝ)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg ((2:ℝ)^M)),
      one_le_pow₀ (n := 3) (show (1:ℝ) ≤ 2^M by linarith)]
  have h₄ : Q ≤ Q/r := (le_div_iff₀ hr₀).mpr (mul_le_of_le_one_right hQ₀.le hr.2)
  refine ⟨h₁,?_,?_⟩
  · refine le_trans (log_le_log (by positivity) (show 24*(M+1:ℝ)*2^M ≤ 2^7*Q^2 from
      (show 24*(M+1:ℝ)*2^M ≤ 24*(2*Q)*(2*Q) by gcongr; linarith).trans (by nlinarith))) ?_
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  · have hrr := log_le_log hQ₀ h₄
    apply le_trans (b := log ((2:ℝ)^24*(Q/r)^4))
    · apply log_le_log (by have := ha.trans_le hG; positivity)
      rw [show 4*(262144*((M+1:ℝ)*4^M)+1)*G/(r*a) =
        4*(262144*((M+1:ℝ)*4^M)+1)*(G/a/r) by ring]
      have hp := ha.trans_le hG
      calc
        _ ≤ 2^21*(2*(Q/r))^3*(Q/r) := by
          apply mul_le_mul _ (div_le_div_of_nonneg_right hq hr₀.le) (by positivity) (by positivity)
          exact h₃.trans (by gcongr; linarith)
        _ = _ := by ring
    · rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]

lemma total {Q r G a s t u : ℝ} {M : ℕ} (hQ : 256 ≤ Q) (hG : a ≤ G) (ha : 0 < a)
    (hq : G/a ≤ Q) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (hm : Q ≤ (2:ℝ)^M) (hm' : (2:ℝ)^M ≤ 2*Q)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioc (0:ℝ) 1) (hu : s/4 ≤ u) :
    1048576*⌈2*log (2*G/a)/r⌉₊*((M+1)*4^M)*((M+1)*⌈8*log (24*(M+1:ℝ)*2^M)/u^2⌉₊ +
      ⌈8*log (4*(↑(262144*((M+1)*4^M):ℕ)+1)*G/(r*a))/(t/4)^2⌉₊) ≤
      ⌈2^40*log (2*G/a)*Q^2*log Q/r*(4*(log Q)^2/s^2 + log (Q/r)/t^2)⌉₊ := by
  obtain ⟨hm₁,hl₁,hl₂⟩ := logs hQ hG ha hq hr hm hm'
  have hQ₀ : 0 < Q := by linarith
  have hr₀ := hr.1
  have h₀ : 1 ≤ log Q := by
    rw [← exp_le_exp,exp_log hQ₀]
    linarith [Real.exp_one_lt_d9]
  have h₁ : 1 ≤ log (Q/r) := h₀.trans
    (log_le_log hQ₀ ((le_div_iff₀ hr₀).mpr (mul_le_of_le_one_right hQ₀.le hr.2)))
  have hl : log 2 ≤ log (2*G/a) := log_le_log (by norm_num) ((le_div_iff₀ ha).mpr (by linarith))
  have h₂ : (⌈2*log (2*G/a)/r⌉₊:ℝ) ≤ 4*log (2*G/a)/r := by
    exact (ceil_le_twice (x := 2*log (2*G/a)/r)
      ((one_le_div hr₀).mpr (by linarith [Real.log_two_gt_d9,hr.2]))).trans (le_of_eq (by ring))
  have h₃ : (4:ℝ)^M ≤ (2*Q)^2 := by
    rw [show (4:ℝ)^M = (2^M:ℝ)^2 by rw [← pow_mul,mul_comm,pow_mul]; norm_num]
    gcongr
  have h₄ := estimate h₀ hl₁ hs.1 hs.2 hu
  have h₅ := estimate h₁ hl₂ ht.1 ht.2 le_rfl
  have h₆ : 0 ≤ log Q := by linarith
  have h₇ : 0 ≤ log (2*G/a) := by linarith [Real.log_two_gt_d9]
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans ?_ (Nat.le_ceil _)
  push_cast
  calc
    _ ≤ 1048576*(4*log (2*G/a)/r)*(4*log Q*(2*Q)^2)*
        (4*log Q*(16384*log Q/s^2) + 16384*log (Q/r)/t^2) := by gcongr
    _ = _ := by ring


lemma compact {p : Params} (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ) (hε : p.ε < p.G) :
    let a := p.ε/16
    let L := ⌈256 + log ((p.d:ℝ)*p.G/a)⌉₊
    let Q := 512*p.G*√p.d*L^2/a
    let r := min 1 (p.ρ/(2*p.G))
    let h := min a p.ρ/(32*√p.d)
    let s := p.κ * min (h^p.β) (Q*(h/Q)^p.β)
    let t := p.κ * (r*a)^p.β
    rankCost p ≤ ⌈2^40*log (2*p.G/a)*Q^2*log Q/r*(4*(log Q)^2/s^2 + log (Q/r)/t^2)⌉₊ := by
  intro a L Q r h s t
  obtain ⟨ψ,hψ⟩ := hf
  have hd : (1:ℝ) ≤ p.d := by exact_mod_cast (NeZero.one_le : 1 ≤ p.d)
  have hd₀ : (0:ℝ) < p.d := by linarith
  have hd' := one_le_sqrt.mpr hd
  have ha : 0 < a := by unfold a; linarith [hp.2.2.2.2.2.2]
  have hG : a ≤ p.G := by unfold a; linarith [hp.2.2.2.2.2.2]
  have hG₀ := ha.trans_le hG
  have hL := (level_size (L := L) hd ha hG rfl).1
  have hL₀ : (0:ℝ) < L := by linarith
  have hρ := hp.2.2.2.2.1.1
  have hk := hp.2.2.1
  have hb := hp.2.1.1
  let A := 128*√p.d*L
  let M := resolution p.G a L A
  have hA : 0 < A := by unfold A; positivity
  have hq : 256*(p.G/a) ≤ Q := by
    unfold Q
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      have h₁ := one_le_pow₀ (n := 2) (show (1:ℝ) ≤ L by linarith)
      nlinarith only [hG₀,mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le hd' h₁) hG₀.le]) ha.le
  have h₀ := (one_le_div ha).mpr hG
  have hQ : 256 ≤ Q := by linarith
  have hQ₀ : 0 < Q := by linarith
  have he : 4*p.G*L*A/a = Q := by unfold A Q; ring
  have hm := resolution_size (M := M) hG₀ ha hL₀ hA rfl (by linarith)
  rw [he] at hm
  have hr : 0 < r := by unfold r; positivity
  have hh : 0 < h := by unfold h; positivity
  have hs : s ∈ Set.Ioc (0:ℝ) 1 := by
    refine ⟨by unfold s; positivity,(mul_le_mul_of_nonneg_left (min_le_left _ _) hk.le).trans
      (margin_le_one hψ (t := h) ⟨hh,?_⟩)⟩
    unfold h
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hρ,hd',min_le_right a p.ρ]
  have ht : t ∈ Set.Ioc (0:ℝ) 1 := by
    refine ⟨by unfold t; positivity,margin_le_one hψ (t := r*a) ⟨by positivity,?_⟩⟩
    have hu : r ≤ p.ρ/(2*p.G) := min_le_right _ _
    nlinarith only [(le_div_iff₀ (by positivity)).mp hu,hr,hG,ha]
  let z := min a p.ρ / (p.G*A)*a/A
  have hz : z = h/Q := by
    rw [← he]
    unfold z h A
    field_simp
    ring
  apply total (M := M) (u := p.κ * min (((2:ℝ)^M*z)^p.β) (2^M*z^p.β)/4)
    hQ hG ha (by linarith) ⟨hr,min_le_left _ _⟩ hm.1 hm.2 hs ht
  unfold s
  rw [hz]
  have hw := hm.1
  have hv : h ≤ (2:ℝ)^M*(h/Q) := by
    rw [← mul_div_assoc,le_div_iff₀ hQ₀]
    nlinarith
  gcongr

end LongTails.Proofs.PowerMarginRankBound
