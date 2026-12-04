import LongTails.Proofs.SeparableLogisticPlanarDuration

namespace LongTails.Proofs.SeparableLogisticPlanarScales

open LongTails.Proofs.SeparableLogisticPlanarBurn
open LongTails.Proofs.SeparableLogisticPlanarDuration
open Set

lemma scale {L : ℝ} (hL : 4096 ≤ L) :
    let d := Real.exp (-(L/4))
    let u := Real.exp (-(L/8))
    u ≤ 1/8192 ∧ d=u^2 ∧ Real.exp (-L)=d^4 := by
  have he : 8192 ≤ Real.exp (L/8) := by
    have h := Real.add_one_le_exp (L/16)
    rw [show L/8=L/16+L/16 by ring,Real.exp_add]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 256) (by linarith : 256 ≤ Real.exp (L/16)) 2]
  refine ⟨?_,?_,?_⟩
  · rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  · rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  · rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

lemma tail {L B ε : ℝ} (hL : 4096 ≤ L) (hB : 0 < B) (hε : ε ≤ Real.exp (-L))
    (hgate : 1 ≤ B*ε*L) :
    let d := Real.exp (-(L/4))
    Real.exp (-(B*(d/32))) ≤ d/100 := by
  let d := Real.exp (-(L/4))
  let u := Real.exp (-(L/8))
  obtain ⟨hu,hdu,_⟩ := scale hL
  change u ≤ 1/8192 at hu
  change d=u^2 at hdu
  have hup : 0 < u := Real.exp_pos _
  have hdp : 0 < d := Real.exp_pos _
  have hd : d ≤ 1/100 := by nlinarith only [hdu,pow_le_pow_left₀ hup.le hu 2]
  have hL' : 0 < L := by linarith
  have hv : 1 ≤ B*Real.exp (-L)*L := hgate.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε hB.le) hL'.le)
  rw [Real.exp_neg,← div_eq_mul_inv] at hv
  have hv' : Real.exp L ≤ B*L := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (Real.exp_pos _),one_mul] at hv
    exact hv
  have hdL : Real.exp L*d=Real.exp (3*L/4) := by
    dsimp only [d]; rw [← Real.exp_add]; congr 1; ring
  have h₁ := mul_le_mul_of_nonneg_right hv' hdp.le
  rw [hdL] at h₁
  have h₂ : (L/4)^3 ≤ Real.exp (3*L/4) := by
    rw [show 3*L/4=3*(L/4) by ring,show (3:ℝ)=(3:ℕ) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (L/4)]) 3
  have hs : L/2 ≤ B*(d/32) := by
    have h₃ := mul_le_mul_of_nonneg_right hL (sq_nonneg L)
    apply le_of_mul_le_mul_right (a:=L) _ hL'
    nlinarith only [h₁,h₂,h₃,sq_nonneg L]
  have hsq : Real.exp (-(L/2))=d*d := by dsimp only [d]; rw [← Real.exp_add]; congr 1; ring
  change _ ≤ d/100
  exact (Real.exp_le_exp.mpr (neg_le_neg hs)).trans (hsq ▸
    (by nlinarith only [mul_le_mul_of_nonneg_left hd hdp.le] : d*d ≤ d/100))

lemma phase {L G ε B : ℝ} (hL : 4096 ≤ L) (hG : 0 < G) (hG' : G ≤ Real.exp (-L))
    (_hε : 0 < ε) (hε' : ε ≤ Real.exp (-L)) (hB : 0 < B) (hgate : 1 ≤ B*ε*L)
    (J : ℕ) (hJ : (J:ℝ) ≤ L/(65536*G)) :
    ∃ r ∈ Icc (57/100:ℝ) (63/100),failed B G (1-G) (3*ε) (J+1) r := by
  let d := Real.exp (-(L/4))
  let u := Real.exp (-(L/8))
  obtain ⟨hu,hdu,hroot⟩ := scale hL
  change u ≤ 1/8192 at hu
  change d=u^2 at hdu
  change Real.exp (-L)=d^4 at hroot
  rw [hroot] at hG' hε'
  have hup : 0 < u := Real.exp_pos _
  have hd : 0 < d := Real.exp_pos _
  have hd' : d ≤ 1/8192 := by nlinarith only [hdu,pow_le_pow_left₀ hup.le hu 2]
  have hroom : d^4 ≤ d/100 := by
    have h₁ := pow_le_pow_left₀ hd.le hd' 3
    nlinarith only [mul_le_mul_of_nonneg_right h₁ hd.le,hd]
  let k := ⌈d/G⌉₊
  have hk₀ : d ≤ (k:ℝ)*G := (div_le_iff₀ hG).mp (Nat.le_ceil (d/G))
  have hk : (k:ℝ)*G ≤ d+G := by
    have h := Nat.ceil_lt_add_one (div_nonneg hd.le hG.le)
    nlinarith only [mul_lt_mul_of_pos_right h hG,div_mul_cancel₀ d hG.ne']
  let C := 2*(7+3*(k:ℝ))*G
  have hC : C ≤ 30*d := by dsimp only [C]; nlinarith only [hk,hroom,hG',hd]
  have hG₁ : G ≤ 1/100 := by linarith
  have hv : 99/100 ≤ 1-G := by linarith
  have hv' : 1-G ≤ 1 := by linarith
  have hε₀ : 3*ε ≤ d/10 := by linarith
  have he' : Real.exp (-(B*(d/32))) ≤ d/100 := by
    apply tail hL hB _ hgate
    rwa [hroot]
  have hinit := start hd (by linarith) hB hG.le he' hv hv' hε₀ k
    (by push_cast; nlinarith only [hk₀,hG]) (hC.trans (by linarith))
  have hpow : (1+9*G)^J ≤ Real.exp (L/8) := by
    have hz := pow_le_pow_left₀ (by positivity : 0 ≤ 1+9*G) (by linarith only [Real.add_one_le_exp (9*G)] : 1+9*G ≤ Real.exp (9*G)) J
    rw [← Real.exp_nat_mul] at hz
    apply hz.trans (Real.exp_le_exp.mpr _)
    have := (le_div_iff₀ (by positivity)).mp hJ
    linarith
  have hfinal : (1+9*G)^J*C ≤ 1/200 := by
    have hmul := mul_le_mul hpow hC (show 0 ≤ C by dsimp only [C]; positivity) (Real.exp_pos _).le
    have heq : Real.exp (L/8)*d=u := by dsimp only [d,u]; rw [← Real.exp_add]; congr 1; ring
    linarith only [hmul,heq,hu]
  obtain ⟨r,hr,hf⟩ := iterate hd hB hG.le hG₁ he' hv hv' hε₀ (7+3*k)
    (show 0 ≤ C by dsimp only [C]; positivity) hinit J hfinal
  exact ⟨r,hr,fun j hj => hf j (by omega)⟩

end LongTails.Proofs.SeparableLogisticPlanarScales
