import LongTails.Proofs.SeparableLogisticHighWindow
import LongTails.Proofs.SeparableLogisticVariablePadding

namespace LongTails.Proofs.SeparableLogisticPaddedHighWindow

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real
open SeparableLogisticHighWindow (divisor)

lemma padded {p : Params} (rp : 0 < p.R) (gp : 0 < p.γ) (ep : 0 < p.ε)
    (hn : 4 ≤ (p.n : ℕ)) {η : ℝ} (rate : 0 < η) (t : ℕ) :
    let c := (p.R / p.γ)^2
    let H := 1 / sqrt p.ε
    let C := c/2
    let h := H/2
    33/4+1/10^6 ≤ C → 3 ≤ h →
    t ≤ ⌊c * min H (c * (1 + log (max 1 (H/c)))) / (4*divisor C h)⌋₊ →
    ∃ D : Instance p, p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  intro c H C h big window price
  have hh : 0 < H := one_div_pos.mpr (sqrt_pos.mpr ep)
  have cp : 0 < c := sq_pos_of_pos (div_pos rp gp)
  have hp : 0 < h := half_pos hh
  have hb : 2 ≤ h := by linarith only [window]
  have C1 : 1 ≤ C := by linarith only [big]
  have Cz := zero_lt_one.trans_le C1
  apply SeparableLogisticVariablePadding.realize 3 (by decide) (by change 3 < (p.n : ℕ); omega)
    rp gp ep C C1 (by change c/2+1 ≤ c; change 1 ≤ c/2 at C1; linarith only [C1]) η rate t
  dsimp only
  intro I α al _
  let q : Params := ⟨3, 4*p.ε, p.R/sqrt C, p.R⟩
  have qg : 0 < q.γ := div_pos rp (sqrt_pos.mpr Cz)
  have qe : 0 < q.ε := mul_pos (by norm_num) ep
  have qc : (q.R/q.γ)^2 = C := by
    change (p.R/(p.R/sqrt C))^2=C
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ rp.ne', sq_sqrt Cz.le]
  have qh : 1/sqrt q.ε = h := by
    change 1/sqrt (4*p.ε) = (1/sqrt p.ε)/2
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show sqrt 4 = 2 by norm_num]
    ring
  have frac : h/C = H/c := by dsimp only [h,C]; field_simp
  have cut : q.ε < log 2 := by
    have scale : p.ε*H^2=1 := by dsimp only [H]; rw [div_pow,one_pow,sq_sqrt ep.le]; field_simp
    have four : 4 ≤ H := by change 2 ≤ H/2 at hb; linarith only [hb]
    have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) four 2
    change 4*p.ε < log 2
    nlinarith only [scale,mul_le_mul_of_nonneg_left sq ep.le,log_two_gt_d9]
  let D₀ : Instance q := ⟨⟨I.val.x,I.val.positive⟩, I.property.1, I.property.2⟩
  have bill := SeparableLogisticHighWindow.core D₀ rp qg qe cut rfl
    (show 0<α by linarith only [al,rate]) t
  dsimp only at bill
  rw [qc,qh,frac] at bill
  let Z := 1+log (max 1 (H/c))
  have factor : min h (C*Z) = (min H (c*Z))/2 := by
    change min (H/2) (c/2*Z) = (min H (c*Z))/2
    rw [show c/2*Z=c*Z/2 by ring, min_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
  have cost : t ≤ ⌊C*min h (C*Z)/divisor C h⌋₊ := by
    rw [factor]
    convert price using 2
    change c/2*(min H (c*Z)/2)/divisor C h=c*min H (c*Z)/(4*divisor C h)
    ring
  obtain ⟨D,fail⟩ := bill big window cost
  exact SeparableLogisticThermalAccuracy.lower (p:=⟨3,2*p.ε,p.R/sqrt C,p.R⟩)
    (e:=4*p.ε) (by change 2*p.ε ≤ 4*p.ε; linarith only [ep]) t D fail

noncomputable def count (p : Params) :=
  let c := (p.R/p.γ)^2
  let H := 1/sqrt p.ε
  let d : ℝ := if (p.n:ℕ)=3 then 1 else 2
  let u := c/d
  let h := H/d
  if 3 ≤ (p.n:ℕ) ∧ 33/4+1/10^6 ≤ u ∧ 3 ≤ h then
    ⌊c*min H (c*(1+log (max 1 (H/c))))/(d^2*divisor u h)⌋₊ else 0

lemma hard {p : Params} (I : Instance p) (rp : 0 < p.R) (gp : 0 < p.γ) (ep : 0 < p.ε)
    (eu : p.ε < log 2) {η : ℝ} (rate : 0 < η) (t : ℕ) (le : t ≤ count p) :
    ∃ D : Instance p, p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  unfold count at le
  by_cases three : (p.n:ℕ)=3
  · simp only [ite_eq_left three,div_one,one_pow,one_mul] at le
    split at le
    next h => exact SeparableLogisticHighWindow.core I rp gp ep eu three rate t h.2.1 h.2.2 le
    next => obtain rfl : t=0 := Nat.eq_zero_of_le_zero le; exact ⟨I,by simpa only [Function.iterate_zero,id_eq,loss_zero] using eu⟩
  · simp only [ite_eq_right three,show (2:ℝ)^2=4 by norm_num] at le
    split at le
    next h => exact padded rp gp ep (by omega : 4≤(p.n:ℕ)) rate t h.2.1 h.2.2 le
    next => obtain rfl : t=0 := Nat.eq_zero_of_le_zero le; exact ⟨I,by simpa only [Function.iterate_zero,id_eq,loss_zero] using eu⟩

end LongTails.Proofs.SeparableLogisticPaddedHighWindow
