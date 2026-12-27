import LongTails.Proofs.MeanLogisticTuning
import LongTails.Proofs.MeanLogisticBins

open LongTails.Setups.MeanLogistic LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

def space (p : Params) (T : ℕ) (q : ℝ) := Metric.closedBall (0 : Point p) (q*reach p T)
def outer (p : Params) (T : ℕ) (q : ℝ) :=
  Metric.closedBall (0 : Point p) (q*(reach p T + extra p))
def unitCost (p : Params) (T : ℕ) (q : ℝ) := (vol p).real (outer p T q)/q

lemma shift_mem {q : ℝ} {z v : Point p} (hv : ‖v‖ ≤ q*extra p)
    (hz : z + v ∈ space p T q) : z ∈ outer p T q := by
  rw [space,Metric.mem_closedBall,dist_zero_right] at hz
  rw [outer,Metric.mem_closedBall,dist_zero_right]
  have h := norm_sub_le (z+v) v
  rw [add_sub_cancel_right] at h
  linarith

lemma sep (I : Instance p) (gp : 0 < p.γ) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ/2 ≤ ⟪u, I.val i⟫ := by
  let e : Point p := EuclideanSpace.single 0 1
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e, by simp [e]⟩⟩
  have h : p.γ/2 < margin I.val := by rw [I.property.1]; linarith
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup h
  exact ⟨u.val, u.property, fun i => hu.le.trans (ciInf_le (Finite.bddBelow_range _) i)⟩

lemma row_bound (I : Instance p) (i : Fin p.n) : ‖I.val i‖ ≤ p.R :=
  (le_ciSup (Finite.bddAbove_range _) i).trans_eq I.property.2

lemma row_min (hp : spec.valid p) (I : Instance p) (i : Fin p.n) : p.γ/2 ≤ ‖I.val i‖ := by
  obtain ⟨u,hu,h⟩ := sep I (geom hp).1
  simpa [hu] using (h i).trans (real_inner_le_norm u (I.val i))

lemma row_pos (hp : spec.valid p) (I : Instance p) (i : Fin p.n) : 0 < ‖I.val i‖ :=
  (half_pos (geom hp).1).trans_le (row_min hp I i)

def dir (x : Point p) := ‖x‖⁻¹ • x

lemma dir_norm {x : Point p} (h : 0 < ‖x‖) : ‖dir x‖ = 1 := by
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h.ne']

lemma perp {x : Point p} (h : 0 < ‖x‖) (y : Point p) :
    ⟪across (dir x) y,x⟫ = 0 := by
  have e := across_orth (dir_norm h) y
  rw [show ⟪across (dir x) y,dir x⟫ = ‖x‖⁻¹ * ⟪across (dir x) y,x⟫ from
    real_inner_smul_right _ _ _] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

lemma project {x : Point p} (h : 0 < ‖x‖) (y : Point p)
    (a : 0 < ‖across (dir x) y‖) :
    ⟪dir (across (dir x) y),y⟫ = ‖across (dir x) y‖ := by
  let z := across (dir x) y
  have e : ⟪z,y⟫ = ‖z‖^2 := by
    have b := across_inner (dir_norm h) y y
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at b
    unfold z
    rw [b,across,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      real_inner_comm (dir x) y]
  rw [show dir (across (dir x) y) = ‖z‖⁻¹ • z from rfl,real_inner_smul_left,e,
    sq,inv_mul_cancel_left₀ (show ‖z‖ ≠ 0 from a.ne')]

lemma unique_slot {N : ℕ} {i j : Fin N} {a b d : ℝ} (sep : 2*d < b)
    (hi : |a + (i.val:ℝ)*b| ≤ d) (hj : |a + (j.val:ℝ)*b| ≤ d) : i = j := by
  have h (u v : Fin N) (hu : |a + (u.val:ℝ)*b| ≤ d) (hv : |a + (v.val:ℝ)*b| ≤ d) :
      v.val ≤ u.val := by
    by_contra! bad
    have e : (u.val:ℝ) + 1 ≤ v.val := by exact_mod_cast bad
    have dp := (abs_nonneg _).trans hu
    linarith only [(abs_le.mp hu).1,(abs_le.mp hv).2,sep,
      mul_le_mul_of_nonneg_right e (by linarith : 0 ≤ b)]
  exact Fin.ext (le_antisymm (h j i hj hi) (h i j hi hj))

lemma strip (hp : spec.valid p) (I : Instance p) (i : Fin p.n) (mp : 0 < m) (T : ℕ) :
    let q := (m:ℝ)^8
    (vol p).real {v ∈ space p T q | |⟪v,I.val i⟫| ≤ H p} ≤ unitCost p T q := by
  intro q
  have ⟨gp,_,_,hh⟩ := geom hp
  obtain ⟨u,hu,h⟩ := sep I gp
  let D := (4*H p + 2)/p.γ
  have dp : 0 < D := by unfold D; positivity
  let f := fun j : Fin (m^8) => ((j.val:ℝ)*D) • u
  have qp : 0 < q := by unfold q; positivity
  unfold unitCost
  rw [le_div_iff₀ qp,mul_comm]
  conv_lhs => lhs; rw [show q = (Fintype.card (Fin (m^8)) : ℝ) by simp [q]]
  refine pack (B := outer p T q) (S := {v ∈ space p T q | |⟪v,I.val i⟫| ≤ H p})
    (finite_ball p _) ?_ f ?_ ?_
  · exact measurableSet_closedBall.inter (measurableSet_le
      (show Measurable (fun v => |⟪v,I.val i⟫|) by fun_prop) measurable_const)
  · intro z j hz
    apply shift_mem _ hz.1
    unfold q
    simp only [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (j.val:ℝ)*D),
      hu,mul_one]
    have de : D ≤ extra p := by unfold D extra; field_simp; linarith
    exact mul_le_mul (by exact_mod_cast j.isLt.le) de dp.le (by positivity)
  intro z j k hj hk
  have g : 2*H p < D * ⟪u,I.val i⟫ := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (h i) dp.le)
    unfold D
    field_simp
    linarith
  apply unique_slot (a := ⟪z,I.val i⟫) g
  · simpa only [f,inner_add_left,real_inner_smul_left,mul_assoc] using hj.2
  · simpa only [f,inner_add_left,real_inner_smul_left,mul_assoc] using hk.2

end

end LongTails.Proofs.MeanLogistic
