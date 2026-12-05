import LongTails.Proofs.SeparableLogisticModerateBridge

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticModerateHorizon
open LongTails.Proofs.SeparableLogisticModerateScale

namespace LongTails.Proofs.SeparableLogisticNestedPair
open LongTails.Proofs.SeparableLogisticModerateBridge (tuned)
lemma bounded {p : Params} {k : ℕ} (hk : 2 ≤ k) (hn : k+1=(p.n : ℕ)) {g B H : ℝ}
    (hg : 0 < g) (hneg : 1 ≤ (k:ℝ)*(1-2*g^2)) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (hB : 0 < B) (hH : B ≤ H) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (T : ℕ)
    (scale : 16*(6+Real.log ((T:ℝ)+1))*g^2 ≤ k)
    (h₁ : (p.n : ℝ)*p.ε*(2+T*Real.exp 2) < 1)
    (h₂ : (p.n : ℝ)*p.ε*(1+(1+H)*(1+T*(Real.exp 6-1))) < 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let b := Real.sqrt (1-g^2)
  let U := (T : ℝ)+1
  let Z := 6+Real.log U
  have hU : 0 < U := by dsimp [U]; positivity
  have hU' : 1 ≤ U := by dsimp [U]; linarith [(Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
  have hk₂ : 2≤(k:ℝ) := by exact_mod_cast hk
  have hsq : g^2<1/2 := by by_contra! h;nlinarith only [hneg,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : 0≤(k:ℝ)) (show 1-2*g^2≤0 by linarith only [h])]
  have hbr : b^2=1-g^2 := Real.sq_sqrt (by nlinarith)
  have hb : 1/2 ≤ b := by nlinarith [show 0 ≤ b from Real.sqrt_nonneg _]
  have hgb : g≤b := (sq_le_sq₀ hg.le (Real.sqrt_nonneg _)).mp (by linarith only [hsq,hbr])
  have hk' : 1 ≤ (k : ℝ) := by linarith
  have hlog := Real.log_nonneg hU'
  have hZ : 6 ≤ Z := by dsimp only [Z]; linarith
  by_cases hX : B*(k:ℝ) ≤ 16*Z
  · have gl : B*g^2 ≤ 1 := by
      have pr := (mul_le_mul_of_nonneg_right hX (sq_nonneg g)).trans scale
      by_contra! hn
      nlinarith only [pr,mul_lt_mul_of_pos_right hn (show 0<(k:ℝ) by positivity)]
    apply small (by omega) hn hg (by linarith : 0<b) hgb (by linarith) hR hγ hB hε he T
    apply lt_of_le_of_lt _ h₁
    gcongr
    linarith
  · have hX' : 16*Z ≤ B*k := (lt_of_not_ge hX).le
    have hC : 0 ≤ Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
    apply LongTails.Proofs.SeparableLogisticModerateBridge.tuned hk hn hg (by linarith) hgb (by linarith only [hbr]) hneg hR hγ hB hε he T
    · have ht := tail (B*k)
      have hp := Real.exp_le_exp.mpr (show -(B*k/16) ≤ -Z by linarith)
      have hE : Real.exp (-Z)=(Real.exp 6)⁻¹/U := by
        dsimp only [Z]; rw [Real.exp_neg,Real.exp_add,Real.exp_log hU]; field_simp
      rw [hE] at hp
      have h16 : 16 ≤ Real.exp 6 := by
        have h := Real.add_one_le_exp (3:ℝ)
        rw [show (6:ℝ)=3+3 by norm_num,Real.exp_add]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by linarith : 4 ≤ Real.exp 3) 2]
      have hscale : 16*((Real.exp 6)⁻¹/U) ≤ 1/U := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hU.le
        rw [← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
        exact h16
      have hshort : B*k*Real.exp (-(B*k/8)) ≤ 1/U := ht.trans
        ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans hscale)
      calc
        _ ≤ T*(1/U) := mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg T)
        _ ≤ 1 := by rw [mul_one_div,div_le_one hU]; dsimp only [U]; linarith
    · have hroom : 1+T*(Real.exp 6-1) ≤ U*Real.exp 6 := by
        dsimp only [U]; nlinarith [Real.add_one_le_exp (6:ℝ),(Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
      have hh := Real.log_le_log (by positivity : 0 < 1+(T : ℝ)*(Real.exp 6-1)) hroom
      rw [Real.log_mul hU.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
      dsimp only [Z] at hX'; linarith
    · apply lt_of_le_of_lt _ h₂
      gcongr

lemma five {p : Params} (hn : (p.n:ℕ)=5) {c g B : ℝ} (hc : 100000 ≤ c)
    (hg : 0<g) (gc : c*g^2=1) (hR : 0<p.R) (hγ : p.R*g=p.γ)
    (bp : 0<B) (bu : B≤c^16) (ep : 0<p.ε) (e0 : p.ε<Real.log 2)
    (ec : p.ε*c^20≤1) (T : ℕ) (tu : (T:ℝ)≤c^3) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  have hn' : (p.n:ℝ)=5 := by exact_mod_cast hn
  have cp : 0<c := by linarith
  have big : 1≤c := by linarith
  have gsmall : g^2≤1/8 := by
    nlinarith only [gc,mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  have e6 : Real.exp 6 ≤ 729 := by
    have ev : Real.exp 6 = (Real.exp 1)^6 := by convert Real.exp_nat_mul 1 6 using 1; norm_num
    rw [ev]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 6).trans_eq (by norm_num)
  have e2 : Real.exp 2 ≤ 729 := (Real.exp_le_exp.mpr (by norm_num)).trans e6
  have c3 := one_le_pow₀ (n:=3) big
  have c16 := one_le_pow₀ (n:=16) big
  have t0 : 0≤(T:ℝ) := Nat.cast_nonneg T
  have hlog : Real.log ((T:ℝ)+1) ≤ 1+3*(6+c/64) := by
    have lc : Real.log c ≤ 6+c/64 := by
      have u := Real.log_le_sub_one_of_pos (show 0<c/64 by positivity)
      rw [Real.log_div cp.ne' (by norm_num)] at u
      have l64 : Real.log 64≤6 := by
        rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith only [Real.log_two_lt_d9]
      linarith
    have v : (T:ℝ)+1 ≤ 2*c^3 := by linarith
    have a := Real.log_le_log (by positivity : 0<(T:ℝ)+1) v
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ cp.ne'),Real.log_pow] at a
    norm_num at a
    linarith only [a,lc,Real.log_two_lt_d9]
  apply bounded (k:=4) (H:=c^16) (g:=g) (by decide) (by omega) hg (by norm_num; linarith only [gsmall]) hR hγ bp bu ep e0 T
  · have v : 16*(6+Real.log ((T:ℝ)+1)) ≤ 4*c := by linarith only [hlog,hc]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_right v (sq_nonneg g),gc]
  · rw [hn']
    have v : 5*(2+(T:ℝ)*Real.exp 2) < c^20 := by
      have p20 : c^4 ≤ c^20 := pow_le_pow_right₀ big (by decide)
      have pr := mul_le_mul_of_nonneg_right hc (pow_nonneg cp.le 3)
      nlinarith only [mul_le_mul tu e2 (Real.exp_pos _).le (pow_nonneg cp.le _),pr,c3,p20]
    nlinarith only [mul_lt_mul_of_pos_left v ep,ec]
  · rw [hn']
    have m : 1+(T:ℝ)*(Real.exp 6-1) ≤ 730*c^3 := by
      nlinarith only [mul_le_mul tu e6 (Real.exp_pos _).le (pow_nonneg cp.le _),t0,c3]
    have m0 : 0≤1+(T:ℝ)*(Real.exp 6-1) := by
      have e : 0≤Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
      positivity
    have z : 1+c^16 ≤ 2*c^16 := by linarith
    have v : 5*(1+(1+c^16)*(1+(T:ℝ)*(Real.exp 6-1))) < c^20 := by
      have c19 := one_le_pow₀ (n:=19) big
      nlinarith only [mul_le_mul z m m0 (by positivity : 0≤2*c^16),
        mul_le_mul_of_nonneg_right hc (pow_nonneg cp.le 19),c19]
    nlinarith only [mul_lt_mul_of_pos_left v ep,ec]
end LongTails.Proofs.SeparableLogisticNestedPair
