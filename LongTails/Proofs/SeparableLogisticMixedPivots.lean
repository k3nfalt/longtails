import LongTails.Proofs.SeparableLogisticMixedStages

namespace LongTails.Proofs.SeparableLogisticMixedPivots

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedPerturbation
open SeparableLogisticMixedGates SeparableLogisticMixedSensitivity
open SeparableLogisticMixedStages

inductive Gate (P : ℕ)
  | third
  | initial
  | pair (i : Fin P) (first : Bool)
deriving Fintype, DecidableEq

noncomputable def mass {P : ℕ} (f : Frame) (u : State) (l : Tape) : Gate P → ℝ
  | .third => f.pulse u l.pivot₃
  | .initial => u.x-1+f.a+f.b*(f.pulse u l.pivot₃)-l.pivot₁
  | .pair i first =>
    let q := after f u l i
    let v := f.score₂ q-l.pair₂ i
    if first then q.x+f.a*v-l.pair₁ i else v

noncomputable def lower (δ : ℝ) (P : ℕ) := ((1-δ)^2)^P*δ/3

lemma range {δ τ : ℝ} {P N : ℕ} (T : Timing δ τ P N) {f : Frame} (C : Box f δ)
    {p : State} (Q : Near p δ τ) {l : Tape} (hl : l.small τ) (g : Gate P) :
    mass f p l g ∈ Set.Icc (lower δ P) (5/8:ℝ) := by
  have α : 0≤1-δ := by linarith only [C.tiny]
  have αu : (1-δ)^2 ≤ 1 := by
    nlinarith only [mul_nonneg C.pos.le (by linarith only [C.tiny] : 0≤2-δ)]
  have small : (lower δ P) ≤ 1/8 := by
    dsimp only [lower]
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ (sq_nonneg _) αu (n:=P)) C.pos.le,C.tiny]
  have tl : τ≤δ/100 := by linarith only [T.small,C.pos]
  have base := C.reset_bounds Q tl hl
  cases g with
  | third => exact ⟨small.trans ((by norm_num : (1:ℝ)/8≤2/5).trans base.1.1),base.1.2.trans (by norm_num)⟩
  | initial => exact ⟨small.trans ((by norm_num : (1:ℝ)/8≤3/8).trans base.2.1.1),base.2.1.2⟩
  | pair i first =>
    let a := (f.a^2)^(i:ℕ)*δ
    have lim := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (sq_nonneg (1-δ)) αu i.isLt.le) C.pos.le
    have tail : 100*τ≤a := by dsimp only [a];rw [C.angle];exact T.floor.trans lim
    have cut : lower δ P≤a/3 := by dsimp only [lower,a];rw [C.angle];linarith only [lim]
    have bound := C.pair_bounds Q hl tl i tail
    have pp : 0≤a := mul_nonneg (pow_nonneg (sq_nonneg f.a) _) C.pos.le
    cases first
    · exact ⟨cut.trans ((show a/3 ≤ a/2 by linarith only [pp]).trans bound.1.1),
        bound.1.2.trans (by linarith only [C.tiny])⟩
    · exact ⟨cut.trans bound.2.1.1,bound.2.1.2.trans (by linarith only [C.tiny])⟩


lemma lip {δ τ D : ℝ} {P : ℕ} {f g : Frame} (C : Box f δ) (C' : Box g δ)
    (dp : 0≤D) (dc : ShapeDist f g δ D) {p q : State} (Q : Near p δ τ) (Q' : Near q δ τ)
    {l l' : Tape} (hτ : τ≤δ/100) (hl : l.small τ) (hl' : l'.small τ)
    (dl : l.distLe l' (τ*D)) (dx : |p.x-q.x|≤τ*D) (dy : |p.y-q.y|≤δ/4096*D)
    (dh : |p.h-q.h|≤2*D) (G : Gate P) :
    |mass f p l G-mass g q l' G| ≤ 128*D := by
  obtain ⟨dt,_,dr⟩ := reset_lip C C' dp dc Q Q' hτ hl hl' dl dx dy dh
  have ab : |f.b|≤1 := abs_le.mpr ⟨by linarith only [C.first.1],C.first.2⟩
  have aa : |f.a|≤1 := abs_le.mpr ⟨by linarith only [C.angle,C.tiny],by linarith only [C.angle,C.pos]⟩
  have sq : f.a^2≤1 := by
    have := mul_self_le_mul_self (abs_nonneg f.a) aa
    simpa only [← sq,sq_abs,one_pow] using this
  have tiny := mul_le_mul_of_nonneg_right C.tiny dp
  have tau := mul_le_mul_of_nonneg_right hτ dp
  cases G with
  | third => exact dt.trans (by linarith only [dp])
  | initial =>
    have child := (C'.reset_bounds Q' hτ hl').1
    have at' : |g.pulse q l'.pivot₃|≤1 := abs_le.mpr ⟨by linarith only [child.1],by linarith only [child.2]⟩
    have bt := prod_bound ab at' dc.first dt
    have d0 : |(p.x-1+f.a)-(q.x-1+g.a)|≤τ*D := by convert dx using 1;rw [dc.angle];congr 1;ring
    have d1 := sub_diff (sum_diff d0 bt) dl.2.1
    have dδ : δ^2≤δ := by nlinarith only [mul_nonneg C.pos.le (by linarith only [C.tiny] : 0≤1-δ)]
    change _ ≤ 128*D
    exact d1.trans (by nlinarith only [tau,tiny,mul_le_mul_of_nonneg_right dδ dp,dp])
  | pair i first =>
    let a := after f p l i
    let b := after g q l' i
    let ρ := (f.a^2)^(i:ℕ)
    let y := (f.reset p l.pivot₃ l.pivot₁).y-(g.reset q l'.pivot₃ l'.pivot₁).y
    have diff := decay_dist f g p q l l' dl aa dc.angle i
    change |(a.y-b.y)-ρ*y|≤2*(τ*D)*(1-ρ) at diff
    have xp : |a.x-b.x|≤τ*D := x_dist f g p q l l' dl i
    have rp : 0≤ρ := pow_nonneg (sq_nonneg _) _
    have st : |ρ*y|≤67*δ*D := by
      rw [abs_mul,abs_of_nonneg rp]
      exact (mul_le_mul (pow_le_one₀ (sq_nonneg _) sq) dr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have yp : |a.y-b.y|≤67*δ*D+2*τ*D := by
      rw [show a.y-b.y=(a.y-b.y-ρ*y)+ρ*y by ring]
      apply (abs_add_le ..).trans
      nlinarith only [diff,st,mul_nonneg (mul_nonneg ((abs_nonneg _).trans hl.1) dp) rp]
    have ax : |f.a*a.x-g.a*b.x|≤τ*D := by
      rw [←dc.angle,←mul_sub,abs_mul]
      exact (mul_le_mul aa xp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    let v := f.score₂ a-l.pair₂ i
    let v' := g.score₂ b-l'.pair₂ i
    have uv : |v-v'|≤D := (sub_diff (sub_diff yp ax) (dl.2.2.1 i)).trans
      (by nlinarith only [tiny,tau,dp])
    have au : |f.a*v-g.a*v'|≤D := by
      rw [←dc.angle,←mul_sub,abs_mul]
      exact (mul_le_mul aa uv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    cases first
    · exact uv.trans (by linarith only [dp])
    · exact (sub_diff (sum_diff xp au) (dl.2.2.2 i)).trans (by linarith only [tiny,tau,dp])

end LongTails.Proofs.SeparableLogisticMixedPivots
