import LongTails.Proofs.SeparableLogisticThermalSteps
import LongTails.Proofs.SeparableLogisticThermalFallback
import LongTails.Proofs.SeparableLogisticThermalAccuracy

namespace LongTails.Proofs.SeparableLogisticThermalProfile

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

lemma hard {p:Params} (I:Instance p) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:p.ε<log 2)
    (hn:4≤(p.n:ℕ)) {η:ℝ} (hp:0<η) (T:ℕ)
    (price:let c:=(p.R/p.γ)^2;let H:=1/sqrt p.ε
      T≤⌊min (c*min c H) (H^4)/exp (10^34)⌋₊):
    ∃ D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0):=by
  by_cases z:T=0
  · subst T;exact ⟨I,by simpa only [Function.iterate_zero,id_eq,loss_zero] using eu⟩
  let c:=(p.R/p.γ)^2
  let H:=1/sqrt p.ε
  let A:=min c H
  let C:=min c (A^3)
  let Y:=min (c*A) (H^4)
  have cp:0<c:=sq_pos_of_pos (div_pos rp gp)
  have hh:0<H:=one_div_pos.mpr (sqrt_pos.mpr ep)
  have ap:0<A:=lt_min cp hh
  have Cpos:0<C:=lt_min cp (pow_pos ap 3)
  have hsq:1/p.ε=H^2:=by dsimp only [H];rw [div_pow,one_pow,sq_sqrt ep.le]
  have cap:(T:ℝ)≤Y/exp (10^34) := (Nat.cast_le.mpr price).trans (Nat.floor_le (div_nonneg
    (le_min (mul_nonneg cp.le ap.le) (pow_nonneg hh.le 4)) (exp_pos _).le))
  have one:(1:ℝ)≤T:=by exact_mod_cast Nat.pos_of_ne_zero z
  have y1:1≤Y:=by
    have b:1≤exp (10^34):=one_le_exp (by positivity)
    exact b.trans (by simpa only [one_mul] using (le_div_iff₀ (exp_pos _)).mp (one.trans cap))
  have ca:A≤c:=min_le_left ..
  have ah:A≤H:=min_le_right ..
  have c1:1≤c:=by
    by_contra! bad
    have b:=mul_lt_mul_of_pos_left (ca.trans_lt bad) cp
    have y:Y≤c*A:=min_le_left ..
    nlinarith only [y1,y,b,bad]
  have H1:1≤H:=by
    change 1≤1/sqrt p.ε
    apply (le_div_iff₀ (sqrt_pos.mpr ep)).mpr
    have le:sqrt p.ε≤1:=(sq_le_sq₀ (sqrt_nonneg _) (by norm_num)).mp
      (by rw [sq_sqrt ep.le,one_pow];linarith only [eu,log_two_lt_d9])
    simpa only [one_mul] using le
  have A1:1≤A:=le_min c1 H1
  have cube:A≤A^3:=by nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) A1) ap.le]
  have hY:Y≤C*A:=by
    dsimp only [C]
    rw [min_mul_of_nonneg _ _ ap.le]
    refine le_min (min_le_left ..) ?_
    by_cases side:H≤c
    · have a:A=H:=min_eq_right side
      have y:Y≤H^4:=min_le_right ..
      rw [←a] at y;nlinarith only [y]
    · have a:A=c:=min_eq_left (le_of_not_ge side)
      have y:Y≤c*A:=min_le_left ..
      exact y.trans (mul_le_mul_of_nonneg_right (a ▸ cube) ap.le)
  let q:Params:={p with ε:=1/A^2}
  have qep:0<q.ε:=one_div_pos.mpr (sq_pos_of_pos ap)
  have sc:q.ε*A^2=1:=div_mul_cancel₀ _ (sq_pos_of_pos ap).ne'
  have w:p.ε≤q.ε:=by
    change p.ε≤1/A^2
    apply (le_div_iff₀ (sq_pos_of_pos ap)).mpr
    have z:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le ah 2) ep.le
    rw [←hsq] at z
    convert z using 1; field_simp
  have bill: (T:ℝ)≤C*A/exp (10^34):=cap.trans (div_le_div_of_nonneg_right hY (exp_pos _).le)
  have hard:∃D:Instance q,q.ε<loss D.val ((stoppedStep D.val η)^[T] 0):=by
    by_cases deep:10^11*exp (2*10^31)≤log A
    · exact SeparableLogisticThermalSteps.hard (p:=q) rp gp qep hn (show C≤c from min_le_left ..) sc ap deep
        (le_min ca cube) (min_le_right ..) hp T (Nat.pos_of_ne_zero z) bill
    let original:Instance q:=⟨⟨I.val.x,I.val.positive⟩,I.property.1,I.property.2⟩
    exact SeparableLogisticThermalFallback.hard original rp gp qep hn (show C≤c from min_le_left ..) sc ap (le_of_not_ge deep)
      (le_min ca cube) (min_le_right ..) hp T (Nat.pos_of_ne_zero z) bill
  obtain ⟨D,fail⟩:=hard
  exact SeparableLogisticThermalAccuracy.lower w T D fail

end LongTails.Proofs.SeparableLogisticThermalProfile
