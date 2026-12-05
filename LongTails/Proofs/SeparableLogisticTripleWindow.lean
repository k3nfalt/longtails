import LongTails.Algorithms.SeparableLogisticThreeSampleRate
import LongTails.Proofs.SeparableLogisticTripleStretch

open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTripleWindow

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTripleContacts
open SeparableLogisticTripleStretch SeparableLogisticTrajectory SeparableLogisticCoverage

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g : ℝ}

open LongTails.Algorithms.SeparableLogisticThreeSampleRate

lemma parameters {g m : ℝ} (gp : 0<g) (gu : g≤1) (mp : 0<m) (mu : m≤1) :
    let θ := threshold g m
    let B := temperature g m
    0<θ ∧ 0<B ∧ 2≤B*m ∧ θ≤g*m/64 ∧ 128*θ≤2*g^2*(g*m) ∧
    3*θ≤g^2*m/8 ∧ 1/(B*θ)≤g^2*m/4 ∧ 1/(g*(B*θ))=θ ∧
    128*(1/g^2)*θ≤1 := by
  intro θ B
  have th : 0<θ := by dsimp [θ,threshold];positivity
  have hp : 0<B := by dsimp [B,temperature];positivity [th]
  have gm : g*m≤1 := (mul_le_of_le_one_right gp.le mu).trans gu
  have thdef : θ=g^3*m/2^18 := rfl
  have th1 : θ≤1/2^18 := by rw [thdef];apply div_le_div_of_nonneg_right _ (by norm_num);exact (mul_le_of_le_one_right (pow_nonneg gp.le 3) mu).trans (pow_le_one₀ gp.le gu)
  have one : B*(g*θ*θ)=1 := by change (1/(g*θ*θ))*(g*θ*θ)=1;field_simp
  have inv : 1/(B*θ)=g*θ := by rw [div_eq_iff (mul_pos hp th).ne'];linarith only [one]
  have budget : 2≤B*m := by
    have thm : θ≤m/2^18 := by rw [thdef];apply div_le_div_of_nonneg_right _ (by norm_num);exact mul_le_of_le_one_left mp.le (pow_le_one₀ gp.le gu)
    have den : 2*(g*θ*θ)≤m := by
      have good := mul_le_mul gu th1 th.le zero_le_one
      nlinarith only [mul_le_mul_of_nonneg_right good th.le,thm,mp]
    apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos gp th) th)).mp
    nlinarith only [den,congrArg (fun v:ℝ => v*m) one]
  refine ⟨th,hp,budget,?_,?_,?_,?_,?_,?_⟩
  · rw [thdef];nlinarith only [mul_nonneg gp.le mp.le,mul_nonneg (sq_nonneg g) mp.le,mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=2) gp.le gu) (mul_nonneg gp.le mp.le)]
  · rw [thdef];nlinarith only [mul_nonneg (pow_nonneg gp.le 3) mp.le]
  · rw [thdef];nlinarith only [mul_nonneg (sq_nonneg g) mp.le,mul_le_mul_of_nonneg_right gu (mul_nonneg (sq_nonneg g) mp.le)]
  · rw [inv,thdef];nlinarith only [mul_nonneg gp.le mp.le,mul_nonneg (sq_nonneg g) mp.le,mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=2) gp.le gu) (mul_nonneg (sq_nonneg g) mp.le)]
  · rw [div_eq_iff (mul_pos gp (mul_pos hp th)).ne'];linarith only [one]
  · rw [thdef];field_simp [gp.ne'];linarith only [gm]

lemma window {z : Rows x g} (gp : 0<g) (gu : g≤1) {m : ℝ} (mp : 0<m) (mu : m≤1)
    (u : E) (hu : ‖u‖=1) (sep : ∀ i,g≤⟪u,x i⟫) (norm : ∀ i,‖x i‖≤1)
    (card : Fintype.card ι=3) (peak : ∃ i,z.l i=1) (T : ℕ)
    (fails : ∀ t<time T,m≤∑ i,weight x (temperature g m) t i) :
    Window z (temperature g m) (threshold g m) (g*m) (threshold g m) (logarithm g m) (6/g^2) T := by
  let B := temperature g m
  let θ := threshold g m
  obtain ⟨tp,bp,st,res,ghost,size,score,touchEq,light⟩ := parameters gp gu mp mu
  have Lpos : 0≤Real.log (1+2*(6/g^2)/(g*m)) := Real.log_nonneg (by
    have q : 0≤2*(6/g^2)/(g*m) := by positivity
    linarith only [q])
  have mass := total_bound x u B gp hu sep norm mp st (time T) fails
  rw [card] at mass
  norm_num only [Nat.cast_ofNat] at mass
  have cap : total x B (time T)≤6/g^2 := by linarith only [mass]
  refine ⟨gp,mul_pos gp mp,tp.le,res,ghost,by dsimp only [logarithm];linarith only [Lpos],
    by dsimp only [logarithm];linarith,fun j lo _ => z.initial_charge gp.le B peak lo,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z.ws (by norm_num : (0:ℝ)≤128)) tp.le).trans light,
    ?_,?_,?_,?_,?_⟩
  · intro j top i
    have q := real_inner_le_norm (point x B j) (z.e i)
    rw [z.unit,mul_one] at q
    exact q.trans ((norm_point_le x B norm j).trans ((total_mono x B top).trans cap))
  · intro s st
    let t := time s
    have lo : t<time T := by dsimp only [t,time];omega
    have up := z.used_mono gp.le B (show t+1≤time (s+1) by dsimp only [time,t];omega)
    have diff : z.used B (t+1)-z.used B t=∑ i,weight x B t i*z.l i := by
      simp [Rows.used,coeff,Finset.sum_range_succ,add_mul,Finset.sum_add_distrib]
    have q := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (z.len i).1
      (show 0≤weight x B t i from Real.sigmoid_nonneg _))
    rw [←Finset.sum_mul,←diff] at q
    linarith only [up,q,mul_le_mul_of_nonneg_left (fails t lo) gp.le]
  · intro j i h
    exact (z.touch_score gp bp tp j i h).trans_eq touchEq
  · intro e
    apply (pair_angle z e u hu gp.le ?_).1
    intro i
    have q := sep i
    rw [z.decomp,real_inner_smul_right] at q
    have h : 0≤⟪u,z.e i⟫ := nonneg_of_mul_nonneg_right (gp.le.trans q) (gp.trans_le (z.len i).1)
    exact q.trans (mul_le_of_le_one_left h (z.len i).2)
  · intro s st ok i thin
    let t := time s
    have feas := ok t le_rfl (by dsimp only [t,time];omega) i
    have non := no_singleton x u i t norm hu (sep i) gp gu mp bp tp (by simpa only [card,Nat.cast_ofNat] using size)
      score (by rw [z.decomp,real_inner_smul_right];exact mul_nonneg (gp.le.trans (z.len i).1) feas)
      (fails t (by dsimp only [t,time];omega)) (fails (t+1) (by dsimp only [t,time];omega))
    exact non ⟨fun _ h => thin (Finset.mem_union_left _ h),fun _ h => thin (Finset.mem_union_right _ h)⟩

end LongTails.Proofs.SeparableLogisticTripleWindow
