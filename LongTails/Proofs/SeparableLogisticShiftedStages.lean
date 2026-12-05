import LongTails.Proofs.SeparableLogisticMixedStages
import LongTails.Proofs.SeparableLogisticShiftedShape

namespace LongTails.Proofs.SeparableLogisticShiftedStages

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedPerturbation
open SeparableLogisticMixedGates SeparableLogisticMixedSensitivity SeparableLogisticShiftedShape

open SeparableLogisticMixedStages (Timing orbit)
open SeparableLogisticShiftedScale (frame)

lemma invariants {δ r v τ : ℝ} {P N : ℕ} (S : Scale δ r v) (T : Timing δ τ P N)
    {β κ A : ℝ} (hb : |β|≤1) (hk : |κ|≤1) (hA : A∈Set.Icc (0:ℝ) (1/32))
    (ω : ℕ → Tape) (hω : ∀ j,(ω j).small τ) (j : ℕ) (hj : j≤N) :
    let f := frame δ r β κ
    let h := f.s*v+A
    let q := orbit f h P ω j
    (h-q.h) ∈ Set.Icc (0:ℝ) (128*j*δ) ∧ Near q δ τ := by
  intro f h q
  obtain ⟨C,sv⟩ := S.bounds hb hk
  have α : |f.a|≤1 := abs_le.mpr ⟨by change -1 ≤ 1-δ;linarith only [S.tiny],by change 1-δ ≤ 1;linarith only [S.pos]⟩
  have tl : τ≤δ/100 := by linarith only [T.small,S.pos]
  have count {j : ℕ} (hj : j≤N) : 128*(j:ℝ)*δ ≤ 1/100 := by
    nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj : (j:ℝ)≤N) S.pos.le,T.count]
  induction j with
  | zero =>
    exact ⟨by simp [q,orbit],⟨by simpa [q,orbit] using T.noise.le,by simp [q,orbit];positivity [S.pos],
      by change 43/100≤f.s*v+A ∧ f.s*v+A≤55/100
         constructor <;> linarith only [sv.1,sv.2,hA.1,hA.2]⟩⟩
  | succ j ih =>
    let u := orbit f h P ω j
    obtain ⟨drop,before⟩ := ih (by omega)
    change h-u.h∈_ at drop
    have bs := C.reset_bounds before tl (hω j)
    let t := f.pulse u (ω j).pivot₃
    have tp : 0≤t := by linarith only [bs.1.1]
    have tl1 : t≤1 := by linarith only [bs.1.2]
    have qh : q.h=u.h-f.s*t := height f u (ω j) P
    have step := mul_le_mul C.schur.2 tl1 tp (by positivity [S.pos] : 0≤128*δ)
    have H : h-q.h∈Set.Icc (0:ℝ) (128*((j+1:ℕ):ℝ)*δ) := by
      rw [Nat.cast_add_one,qh]
      constructor <;> nlinarith only [drop.1,drop.2,step,mul_nonneg C.schur.1 tp]
    refine ⟨H,⟨x_bound f u _ (hω j) P,?_,?_⟩⟩
    · let ρ:=(f.a^2)^P
      have ρp : 0≤ρ := pow_nonneg (sq_nonneg _) _
      have err := abs_le.mp (decay f u (ω j) (hω j) α P)
      let y0 := (f.reset u (ω j).pivot₃ (ω j).pivot₁).y
      change -(2*τ*(1-ρ)) ≤ q.y-ρ*y0 ∧ q.y-ρ*y0 ≤ 2*τ*(1-ρ) at err
      have yl : 0≤y0 := S.pos.le.trans bs.2.2.1.1
      have yu : y0≤10*δ := bs.2.2.1.2
      have top := mul_le_mul T.tail yu yl (by norm_num)
      change ρ*y0 ≤ _ at top
      exact abs_le.mpr ⟨by nlinarith only [err.1,mul_nonneg ρp yl,mul_nonneg T.noise.le ρp,T.small,S.pos],
        by nlinarith only [err.2,top,mul_nonneg T.noise.le ρp,T.small,S.pos]⟩
    · change 43/100 ≤ q.h ∧ q.h ≤ 55/100
      have free : h=f.s*v+A := rfl
      constructor <;> linarith only [H.1,H.2,count hj,free,hA.1,hA.2,sv.1,sv.2]

end LongTails.Proofs.SeparableLogisticShiftedStages
