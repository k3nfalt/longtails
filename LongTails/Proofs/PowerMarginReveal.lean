import LongTails.Proofs.PowerMarginShell
import LongTails.Proofs.PowerMarginMarks

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReveal

open EuclideanGridNet PowerMarginMatrix PowerMarginWindows PowerMarginResidual PowerMarginShell
open PowerMarginHistory PowerMarginMistakes

variable {n : ℕ}

structure State (n : ℕ) where
  z : Point n
  m : Point n
  R : Point n → Point n
  l : List (Point n × Point n)
  v : Point n → Point n

structure Valid (W : Point n →L[ℝ] Point n) (r : ℝ) (s : State n) : Prop where
  proj : Projection s.R
  away : ∀ y, ⟪s.z,s.R y⟫ = 0
  seen : ∀ a ∈ s.l, hits W r a
  sep : separated r s.l
  annihilate : ∀ a ∈ s.l, s.R a.1 = 0
  cont : Continuous s.v
  value : ∀ g y, ⟪s.v g,y⟫ = ⟪s.z,y⟫ + width n * ⟪g,s.R y⟫
  fit : ∀ g y, ⟪s.v g-s.m,s.R y⟫ = ⟪s.v g-s.m,y⟫

noncomputable def beginAt (n : ℕ) : State n := ⟨0,0,id,[],fun g => width n • g⟩

lemma valid_begin (W : Point n →L[ℝ] Point n) (r : ℝ) : Valid W r (beginAt n) := by
  refine ⟨start,?_,?_,trivial,?_,by unfold beginAt; dsimp; fun_prop,?_,fun _ _ => rfl⟩ <;>
    simp [beginAt,real_inner_smul_left]

noncomputable def move (s : State n) (x : Point n) (a : ℝ) : State n :=
  {s with m := s.m + a • unit (s.R x)}

noncomputable def reveal (s : State n) (x : Point n × Point n) (y : Point n) : State n :=
  let u := unit (s.R x.1)
  let h := width n * ⟪y,u⟫
  ⟨s.z + h • u, s.m + (h - ⟪s.m,u⟫) • u,remove s.R u,x :: s.l,
    fun g => s.v (redraw u (g,y))⟩

variable {W : Point n →L[ℝ] Point n} {r : ℝ} {s : State n}

lemma projection_le (hs : Valid W r s) (x : Point n) : ‖s.R x‖ ≤ ‖x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (s.R x)) with h|h
  · rw [← h]; exact norm_nonneg _
  have hu := unit_facts hs.proj h
  rw [← hu.2.1]
  exact (real_inner_le_norm _ _).trans (by rw [hu.1,one_mul])

lemma move_valid (hs : Valid W r s) (x : Point n) (a : ℝ) : Valid W r (move s x a) := by
  refine ⟨hs.proj,hs.away,hs.seen,hs.sep,hs.annihilate,hs.cont,hs.value,?_⟩
  intro g y
  simp only [move,← sub_sub,inner_sub_left,hs.fit,real_inner_smul_left,unit,hs.proj.identity]

lemma move_step (hs : Valid W r s) {x v g : Point n} (hx : ‖x‖ ≤ 1) (h : ‖s.R x‖ ≤ 16*r)
    {t η : ℝ} (ht : 1 ≤ t) (hr : 0 < r) (hη : 0 < η)
    (hg : ‖s.v g - v‖ ≤ η * (16*r)) (hd : 2*(t*η)*(16*r) ≤ |⟪v-s.m,x⟫|) :
    ∃ b, ‖s.v g-(move s x (shift η b)).m‖^2 + t*η^2 ≤ ‖s.v g-s.m‖^2 := by
  have hpos : 0 < t := by linarith
  have hb := (abs_real_inner_le_norm (s.v g - v) x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hg)
  rw [show s.v g - v = (s.v g-s.m) - (v-s.m) by abel,inner_sub_left,abs_sub_comm] at hb
  have hj : t*η*(16*r) ≤ |⟪s.v g-s.m,s.R x⟫| := by
    rw [hs.fit]
    linarith only [hb,hd,abs_sub_abs_le_abs_sub ⟪v-s.m,x⟫ ⟪s.v g-s.m,x⟫,
      mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ η*(16*r))]
  have hn : 0 < ‖s.R x‖ := by
    by_contra! h'
    rw [norm_eq_zero.mp (le_antisymm h' (norm_nonneg _)),inner_zero_right,abs_zero] at hj
    exact (not_lt.mpr hj (by positivity)).elim
  let d := unit (s.R x)
  have hh : t*η ≤ |⟪s.v g-s.m,d⟫| := by
    rw [show d = ‖s.R x‖⁻¹ • s.R x from rfl,real_inner_smul_right,abs_mul,
      abs_of_pos (inv_pos.mpr hn),le_inv_mul_iff₀ hn,mul_comm]
    exact le_trans (by gcongr) hj
  obtain ⟨b,hb₁,hb₂⟩ : ∃ b, (shift η b)^2 = η^2 ∧ t*η^2 ≤ shift η b * ⟪s.v g-s.m,d⟫ := by
    rcases le_abs.mp hh with h'|h'
    · exact ⟨true,rfl,by change _ ≤ η * _; nlinarith only [mul_le_mul_of_nonneg_left h' hη.le]⟩
    · exact ⟨false,neg_sq _,by change _ ≤ -η * _; nlinarith only [mul_le_mul_of_nonneg_left h' hη.le]⟩
  refine ⟨b,?_⟩
  change ‖s.v g-(s.m+shift η b • d)‖^2 + t*η^2 ≤ _
  rw [← sub_sub,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
    show ‖d‖ = 1 from (unit_facts hs.proj hn).1,mul_one,sq_abs,hb₁,real_inner_smul_right]
  nlinarith only [hb₂,mul_le_mul_of_nonneg_right ht (sq_nonneg η)]

lemma reveal_valid (hs : Valid W r s) {x : Point n × Point n} (hx : hits W r x)
    (hr : 0 < r) (hl : 16*r ≤ ‖s.R x.1‖) (y : Point n) :
    let a := reveal s x y
    Valid W r a ∧
      ‖a.z‖^2 = ‖s.z‖^2 + (width n * ⟪y,unit (s.R x.1)⟫)^2 ∧
      ∀ g, ‖a.v g-a.m‖^2 ≤ ‖a.v g-s.m‖^2 := by
  let u := unit (s.R x.1)
  let b := width n * ⟪y,u⟫
  obtain ⟨hu,he,hf,h₀⟩ := unit_facts hs.proj (show 0 < ‖s.R x.1‖ by linarith)
  have hz : ⟪s.z,u⟫ = 0 := by simp [u,unit,real_inner_smul_right,hs.away]
  have hv (g) : ⟪s.v (redraw u (g,y)),u⟫ = b := by
    have h₁ : s.R u = u := by
      apply ext_inner_left ℝ
      intro t
      rw [real_inner_comm (s.R u) t,← hs.proj.identity u t,real_inner_comm (s.R t) (s.R u),hs.proj.identity,real_inner_comm u (s.R t),hf,real_inner_comm t u]
    rw [hs.value,hz,h₁,zero_add]
    simp only [redraw,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show ‖u‖ = 1 from hu,real_inner_comm u y,real_inner_comm u g,b]
    ring
  have ho (w) (hw : w ∈ s.l) : ⟪u,w.1⟫ = 0 := by
    rw [← hf,hs.annihilate w hw,inner_zero_right]
  dsimp only [reveal]
  refine ⟨⟨remove_valid hs.proj hu hf,?_,?_,⟨hs.sep,u,hu,hl.trans he.ge,ho⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · intro t
    change ⟪s.z + b • u,remove s.R u t⟫ = 0
    simp only [remove,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hs.away,show ∀ t, ⟪u,s.R t⟫ = ⟪u,t⟫ from hf,hz,real_inner_self_eq_norm_sq,show ‖u‖ = 1 from hu]
    ring
  · simpa only [List.forall_mem_cons] using And.intro hx hs.seen
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact h₀
    · change remove s.R u w.1 = 0
      rw [remove,ho w hw,hs.annihilate w hw,zero_smul,sub_zero]
  · exact hs.cont.comp (show Continuous (fun g => redraw u (g,y)) by unfold redraw; fun_prop)
  · intro g t
    simp only [hs.value,redraw,inner_add_left,real_inner_smul_left,hf,remove,
      inner_sub_right,real_inner_smul_right,real_inner_comm g (unit (s.R x.1)),
      real_inner_comm y (unit (s.R x.1))]
    ring
  · intro g t
    let a := s.v (redraw u (g,y))
    change ⟪a-(s.m+(b-⟪s.m,u⟫) • u),remove s.R u t⟫ = ⟪a-(s.m+(b-⟪s.m,u⟫) • u),t⟫
    rw [← sub_sub,remove,inner_sub_right,inner_sub_left,hs.fit,real_inner_smul_left,hf,
      real_inner_smul_right,inner_sub_left (a-s.m) _ u,real_inner_smul_left,
      real_inner_self_eq_norm_sq,show ‖u‖ = 1 from hu,inner_sub_left a s.m u,hv,
      inner_sub_left (a-s.m), real_inner_smul_left]
    ring
  · rw [norm_add_sq_real, norm_smul,hu,Real.norm_eq_abs,mul_one,sq_abs,
      real_inner_smul_right, show ⟪s.z,unit (s.R x.1)⟫ = 0 from hz]
    ring
  · intro g
    change ‖s.v (redraw u (g,y))-(s.m+(b-⟪s.m,u⟫) • u)‖^2 ≤ ‖s.v (redraw u (g,y))-s.m‖^2
    rw [← sub_sub,norm_sub_sq_real,norm_smul,show ‖u‖ = 1 from hu,Real.norm_eq_abs,
      mul_one,sq_abs,real_inner_smul_right,inner_sub_left,hv]
    nlinarith only [sq_nonneg (b-⟪s.m,u⟫)]

end LongTails.Proofs.PowerMarginReveal
