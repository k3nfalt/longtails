import LongTails.Proofs.SeparableLogisticMixedPivots
import LongTails.Proofs.SeparableLogisticMixedLogits

namespace LongTails.Proofs.SeparableLogisticRelativePivots

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedPerturbation
open SeparableLogisticMixedGates SeparableLogisticMixedSensitivity SeparableLogisticMixedStages
open SeparableLogisticMixedPivots SeparableLogisticBoxInverse

noncomputable def scale {P : ℕ} (δ : ℝ) : Gate P → ℝ
  | .third | .initial => 1/8
  | .pair i _ => ((1-δ)^2)^(i:ℕ)*δ/3

lemma local_range {δ τ : ℝ} {P K : ℕ} (T : Timing δ τ P K) {f : Frame} (C : Box f δ)
    {p : State} (Q : Near p δ τ) {l : Tape} (hl : l.small τ) (G : Gate P) :
    0<scale δ G ∧ mass f p l G ∈ Set.Icc (scale δ G) (1-scale δ G) := by
  have hτ : τ≤δ/100 := by linarith only [T.small,C.pos]
  have base := C.reset_bounds Q hτ hl
  have ub := (range T C Q hl G).2
  cases G with
  | third => exact ⟨by norm_num [scale],(by norm_num : (1:ℝ)/8≤2/5).trans base.1.1,ub.trans (by norm_num [scale])⟩
  | initial => exact ⟨by norm_num [scale],(by norm_num : (1:ℝ)/8≤3/8).trans base.2.1.1,ub.trans (by norm_num [scale])⟩
  | pair i first =>
    let a := (f.a^2)^(i:ℕ)*δ
    have cp : 0<1-δ := by linarith only [C.tiny]
    have αu : (1-δ)^2≤1 := by nlinarith only [mul_nonneg C.pos.le (by linarith only [C.tiny] : 0≤2-δ)]
    have lim := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sq_nonneg (1-δ)) αu i.isLt.le) C.pos.le
    have tail : 100*τ≤a := by dsimp only [a];rw [C.angle];exact T.floor.trans lim
    have ap : 0<a := by dsimp only [a];rw [C.angle];exact mul_pos (pow_pos (sq_pos_of_pos cp) _) C.pos
    have au : a≤δ := by dsimp only [a];rw [C.angle];exact mul_le_of_le_one_left C.pos.le (pow_le_one₀ (sq_nonneg _) αu)
    have eq : scale δ (.pair i first)=a/3 := by dsimp only [scale,a];rw [C.angle]
    rw [eq];refine ⟨by positivity,?_,by linarith only [ub,au,C.tiny]⟩
    have bounds := C.pair_bounds Q hl hτ i tail
    cases first
    · exact le_trans (by linarith only [ap] : a/3≤a/2) bounds.1.1
    · exact bounds.2.1.1

lemma relative {δ τ D : ℝ} {P K : ℕ} (T : Timing δ τ P K) {f g : Frame}
    (C : Box f δ) (C' : Box g δ) (dp : 0≤D) (dc : ShapeDist f g δ D) {p q : State}
    (Q : Near p δ τ) (Q' : Near q δ τ) {l l' : Tape} (hl : l.small τ) (hl' : l'.small τ)
    (dl : l.distLe l' (τ*D)) (dx : |p.x-q.x|≤τ*D) (dy : |p.y-q.y|≤δ/4096*D)
    (dh : |p.h-q.h|≤2*D) (G : Gate P) :
    |mass f p l G-mass g q l' G|≤1024*scale δ G*D := by
  have hτ : τ≤δ/100 := by linarith only [T.small,C.pos]
  have global := lip C C' dp dc Q Q' hτ hl hl' dl dx dy dh G
  cases G with
  | third => simpa only [scale,show (1024:ℝ)*(1/8)=128 by norm_num] using global
  | initial => simpa only [scale,show (1024:ℝ)*(1/8)=128 by norm_num] using global
  | pair i first =>
    obtain ⟨_,_,dr⟩ := reset_lip C C' dp dc Q Q' hτ hl hl' dl dx dy dh
    let a := after f p l i
    let b := after g q l' i
    let ρ := (f.a^2)^(i:ℕ)
    let y := (f.reset p l.pivot₃ l.pivot₁).y-(g.reset q l'.pivot₃ l'.pivot₁).y
    have aa : |f.a|≤1 := abs_le.mpr ⟨by linarith only [C.angle,C.tiny],by linarith only [C.angle,C.pos]⟩
    have αu : (1-δ)^2≤1 := by nlinarith only [mul_nonneg C.pos.le (by linarith only [C.tiny] : 0≤2-δ)]
    have rp : 0≤ρ := pow_nonneg (sq_nonneg _) _
    have lim := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sq_nonneg (1-δ)) αu i.isLt.le) C.pos.le
    have tail : 100*τ≤ρ*δ := by dsimp only [ρ];rw [C.angle];exact T.floor.trans lim
    have tau := mul_le_mul_of_nonneg_right tail dp
    have diff := decay_dist f g p q l l' dl aa dc.angle i
    change |(a.y-b.y)-ρ*y|≤2*(τ*D)*(1-ρ) at diff
    have xp : |a.x-b.x|≤τ*D := x_dist f g p q l l' dl i
    have st : |ρ*y|≤ρ*(67*δ*D) := by rw [abs_mul,abs_of_nonneg rp];exact mul_le_mul_of_nonneg_left dr rp
    have yp : |a.y-b.y|≤67*(ρ*δ*D)+2*τ*D := by
      rw [show a.y-b.y=(a.y-b.y-ρ*y)+ρ*y by ring]
      apply (abs_add_le ..).trans
      nlinarith only [diff,st,mul_nonneg (mul_nonneg T.noise.le dp) rp]
    have ax : |f.a*a.x-g.a*b.x|≤τ*D := by
      rw [←dc.angle,←mul_sub,abs_mul]
      exact (mul_le_mul aa xp (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    let v := f.score₂ a-l.pair₂ i
    let v' := g.score₂ b-l'.pair₂ i
    have uv : |v-v'|≤68*(ρ*δ*D) := (sub_diff (sub_diff yp ax) (dl.2.2.1 i)).trans
      (by nlinarith only [tau,mul_nonneg T.noise.le dp])
    have au : |f.a*v-g.a*v'|≤68*(ρ*δ*D) := by
      rw [←dc.angle,←mul_sub,abs_mul]
      exact (mul_le_mul aa uv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have eq : scale δ (.pair i first)=ρ*δ/3 := by dsimp only [scale,ρ];rw [C.angle]
    rw [eq]
    cases first
    · exact uv.trans (by nlinarith only [mul_nonneg (mul_nonneg rp C.pos.le) dp])
    · exact (sub_diff (sum_diff xp au) (dl.2.2.2 i)).trans
        (by nlinarith only [tau,mul_nonneg (mul_nonneg rp C.pos.le) dp])

lemma odds_bound {m q : ℝ} (mp : 0<m) (h : q∈Set.Icc m (1-m)) :
    |odds q|≤ -Real.log m := by
  have qp := mp.trans_le h.1
  have up : 0<1-q := by linarith only [h.2,mp]
  have q1 := Real.log_nonpos qp.le (by linarith only [h.2,mp] : q≤1)
  have u1 := Real.log_nonpos up.le (by linarith only [qp] : 1-q≤1)
  rw [odds,Real.log_div up.ne' qp.ne']
  apply abs_le.mpr
  constructor <;> linarith only [q1,u1,Real.log_le_log mp h.1,Real.log_le_log mp (by linarith only [h.2] : m≤1-q)]

end LongTails.Proofs.SeparableLogisticRelativePivots
