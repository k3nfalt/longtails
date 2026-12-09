import LongTails.Proofs.SeparableLogisticRelay.RelayLaunch
namespace LogisticUniformCollision.Balanced
open Replay Set
lemma ramp_dose {f:Frame} {B A:ℝ} (w:State) (angle:0≤f.a) (θ:0≤f.θ) (b:0<B)
    (lo:0<A) (cut:A≤U f w B):
    weights B f w 1≤1/A+(|u f w B|+|u f (realStep B f w) B|)/B:=by
  let p:=weights B f w;let x:=u f w B;let x':=u f (realStep B f w) B
  obtain ⟨g0,g1⟩:=pair f w B
  have one {z:ℝ} (h:0≤z):R (U f w B) z≤1/A:=by
    have ew:=Real.one_le_exp_iff.mpr h
    have v:0<U f w B:=Real.exp_pos _
    dsimp only [R];rw [one_div_le_one_div (by positivity) lo];nlinarith only [cut,mul_le_mul_of_nonneg_left ew v.le]
  have dx:x'=x+B*(p 0-p 1)-f.θ*(B*p 2):=by dsimp only [x',x,p,u,realStep,State.add];ring
  change p 1≤1/A+(|x|+|x'|)/B
  by_cases side:0≤x
  · have z:p 0≤1/A:=by change weights B f w 0≤_;rw [g0];exact one side
    have nc:=mul_nonneg θ (mul_nonneg b.le (Reset.probabilities B f w 2).1)
    rw [←sub_le_iff_le_add',le_div_iff₀ b]
    nlinarith only [mul_le_mul_of_nonneg_left z b.le,dx,nc,le_abs_self x,neg_le_abs x']
  · have m:0≤ -f.a*x:=mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr angle) (not_le.mp side).le
    have z:p 1≤1/A:=by change weights B f w 1≤_;rw [g1];exact one m
    exact z.trans (le_add_of_nonneg_right (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) b.le))
lemma ramp_weights {B A:ℝ} {q x:ℕ→ℝ} (b:0<B) (_ap:0<A) (j:ℕ)
    (size:∀i≤j,|x i|≤(2:ℝ)^i) (dose:∀i<j,q i≤1/A+(|x i|+|x (i+1)|)/B) :
    ∑i∈Finset.range j,q i≤(j:ℝ)/A+3*((2:ℝ)^j-1)/B:=by
  induction j with
  | zero=>simp
  | succ j ih=>
    have D:=dose j (by omega)
    have P:=ih (fun i hi=>size i (by omega)) (fun i hi=>dose i (by omega))
    have w:=add_le_add (size j (by omega)) (size (j+1) le_rfl)
    have y:=div_le_div_of_nonneg_right w b.le
    rw [Finset.sum_range_succ,Nat.cast_succ,pow_succ] at *
    exact (add_le_add P (D.trans (add_le_add (le_refl (1/A)) y))).trans (by ring_nf;exact le_rfl)
end LogisticUniformCollision.Balanced
