import LongTails.Proofs.SeparableLogisticMixedPerturbation
import LongTails.Proofs.SeparableLogisticMixedGates

namespace LongTails.Proofs.SeparableLogisticMixedSensitivity

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedPerturbation
open SeparableLogisticMixedGates

lemma sum_diff {x x' y y' A B : ℝ} (hx : |x-x'| ≤ A) (hy : |y-y'| ≤ B) :
    |(x+y)-(x'+y')| ≤ A+B := by
  rw [show (x+y)-(x'+y')=(x-x')+(y-y') by ring]
  exact (abs_add_le ..).trans (add_le_add hx hy)

lemma sub_diff {x x' y y' A B : ℝ} (hx : |x-x'| ≤ A) (hy : |y-y'| ≤ B) :
    |(x-y)-(x'-y')| ≤ A+B := by
  rw [show (x-y)-(x'-y')=(x-x')-(y-y') by ring]
  exact (abs_sub ..).trans (add_le_add hx hy)

structure ShapeDist (f g : Frame) (δ D : ℝ) : Prop where
  angle : f.a=g.a
  first : |f.b-g.b| ≤ δ^2*D
  multiple : |f.k-g.k| ≤ δ*D
  gap : |f.d-g.d| ≤ 3*δ^2*D
  diag : |f.z-g.z| ≤ 88*δ^2*D
  schur : |f.s-g.s| ≤ 54*δ^2*D

lemma reset_lip {δ τ D : ℝ} {f g : Frame} (C : Box f δ) (C' : Box g δ)
    (Dpos : 0 ≤ D) (dc : ShapeDist f g δ D) {p q : State} (_Q : Near p δ τ)
    (Q' : Near q δ τ) {l l' : Tape} (hτ : τ ≤ δ/100) (hl : l.small τ) (hl' : l'.small τ)
    (dl : l.distLe l' (τ*D)) (dx : |p.x-q.x| ≤ τ*D) (dy : |p.y-q.y| ≤ δ/4096*D)
    (dh : |p.h-q.h| ≤ 2*D) :
    let t := f.pulse p l.pivot₃
    let t' := g.pulse q l'.pivot₃
    |t-t'| ≤ 4*D ∧ |f.s*t-g.s*t'| ≤ 600*δ*D ∧
      |(f.reset p l.pivot₃ l.pivot₁).y-(g.reset q l'.pivot₃ l'.pivot₁).y| ≤ 67*δ*D := by
  intro t t'
  have gt := (C'.reset_bounds Q' hτ hl').1
  have safe : |t'| ≤ 1 := abs_le.mpr ⟨by linarith only [gt.1],by linarith only [gt.2]⟩
  have aa : |f.b| ≤ 1 := abs_le.mpr ⟨by linarith only [C.first.1],C.first.2⟩
  have kk : |f.k| ≤ 8 := abs_le.mpr ⟨by linarith only [C.multiple.1],C.multiple.2⟩
  have xy := prod_bound aa Q'.horizontal dc.first dx
  have yy := prod_bound kk Q'.vertical dc.multiple dy
  have N := sub_diff (sub_diff (sum_diff (sub_diff (sub_diff dh xy) yy) dc.first) dc.gap) dl.1
  let num (F : Frame) (P : State) (L : Tape) := F.score₃ P+F.b-F.d-L.pivot₃
  have eq : f.z*t = num f p l := by dsimp only [num,t,Frame.pulse];field_simp [show f.z≠0 by linarith only [C.diag.1]]
  have eq' : g.z*t' = num g q l' := by dsimp only [num,t',Frame.pulse];field_simp [show g.z≠0 by linarith only [C'.diag.1]]
  have delta : f.z*(t-t')=(num f p l-num g q l')-(f.z-g.z)*t' := by linear_combination eq-eq'
  have rz : |(f.z-g.z)*t'| ≤ 88*δ^2*D := by
    rw [abs_mul]
    exact (mul_le_mul dc.diag safe (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have τp := (abs_nonneg _).trans hl.1
  have δone : δ ≤ 1 := by linarith only [C.tiny]
  have square : δ^2 ≤ δ := by
    simpa only [sq,mul_one] using (mul_le_mul_of_nonneg_left δone C.pos.le)
  have sm := mul_le_mul_of_nonneg_right C.tiny Dpos
  have tm := mul_le_mul_of_nonneg_right hτ Dpos
  have sd := mul_le_mul_of_nonneg_right square Dpos
  have td := mul_le_mul_of_nonneg_right (show τ ≤ 1 by linarith only [hτ,C.tiny])
    (mul_nonneg (sq_nonneg δ) Dpos)
  have pt : |t-t'| ≤ 4*D := by
    have h := (abs_sub (num f p l-num g q l') ((f.z-g.z)*t')).trans (add_le_add N rz)
    rw [← delta,abs_mul,abs_of_pos (by linarith only [C.diag.1] : 0 < f.z)] at h
    have lo := mul_le_mul_of_nonneg_right C.diag.1 (abs_nonneg (t-t'))
    nlinarith only [sm,tm,sd,td,lo,h,Dpos]
  have sr : |f.s| ≤ 128*δ := by rw [abs_of_nonneg C.schur.1];exact C.schur.2
  have sc := prod_bound sr safe dc.schur pt
  have st := prod_bound kk safe dc.multiple pt
  have m0 := C.pos.le.trans C.m_range.1
  have dm : f.m=g.m := by dsimp only [Frame.m];rw [dc.angle]
  refine ⟨pt,by nlinarith only [sc,sd,mul_nonneg C.pos.le Dpos],?_⟩
  change |(p.y-f.m+f.k*f.m*t)-(q.y-g.m+g.k*g.m*t')| ≤ _
  rw [← dm,show (p.y-f.m+f.k*f.m*t)-(q.y-f.m+g.k*f.m*t')=
    (p.y-q.y)+f.m*(f.k*t-g.k*t') by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg m0]
  have h := mul_le_mul C.m_range.2 st (abs_nonneg _) (by positivity [C.pos] : 0 ≤ 2*δ)
  nlinarith only [dy,h,sd,mul_nonneg C.pos.le Dpos]

end LongTails.Proofs.SeparableLogisticMixedSensitivity
