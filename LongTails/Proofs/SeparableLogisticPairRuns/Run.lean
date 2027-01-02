import LongTails.Proofs.SeparableLogisticPairRuns.Stage

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

noncomputable def State.mean (w : State) (a : ℝ) := w.y/(1+a)
noncomputable def State.gap (w : State) (a : ℝ) := w.v-w.mean a

lemma State.mean_eq (w : State) {a : ℝ} (ha : a ∈ Range) :
    w.mean a * (1+a) = w.y := div_mul_cancel₀ _ (by linarith only [ha.1])

lemma State.x_eq (w : State) {a : ℝ} (ha : a ∈ Range) :
    w.x a = w.mean a-a*w.gap a := by
  unfold State.x State.gap
  linarith only [w.mean_eq ha]

structure Medium (F : Plan) : Prop where
  scale : F.d * F.c = 4
  size : 10^36*F.B ≤ F.c * log F.H

namespace Plan

variable (F : Plan)

noncomputable def M := (1+F.B*F.d)*F.H/10^36
noncomputable def U (a : ℝ) (w : State) := exp (F.B*w.mean a)
noncomputable def A (a : ℝ) := (1+a)*log F.M/F.B
noncomputable def Φ (a : ℝ) (w : State) := w.y-10*F.d*|w.gap a|
noncomputable def I := Icc (-2/F.B) (100*F.L)
def Bound (j : ℕ) (a : ℝ) (w : State) :=
  F.Φ a w ≤ F.A a + (2/10)/F.B + 10*F.d*j/F.M

lemma M0 : 0 < F.M := by
  have := F.H0
  have := F.d0
  have := F.B0
  unfold M
  positivity

lemma U0 (a : ℝ) (w : State) : 0 < F.U a w := exp_pos _

lemma log_M : 3*log F.H/4 ≤ log F.M := by
  have b := mul_pos F.B0 F.d0
  have e : (1:ℝ) ≤ 1+F.B*F.d := by linarith only [b]
  have h : 2*log 10 ≤ 5 := by
    have k := log_le_log (show (0:ℝ) < 10^2 by norm_num) (show (10:ℝ)^2 ≤ 2^7 by norm_num)
    rw [log_pow,log_pow] at k
    norm_num at k
    linarith only [k,log_two_lt_d9]
  rw [M,log_div (mul_pos (by linarith only [e]) F.H0).ne' (by positivity),
    log_mul (by linarith only [e]) F.H0.ne',log_pow]
  norm_num
  linarith only [log_nonneg e,F.log_big,h]

lemma A_pos {a : ℝ} (ha : a ∈ Range) : 0 < F.A a :=
  div_pos (mul_pos (by linarith only [ha.1]) (by linarith only [F.log_M,F.log_big])) F.B0

lemma A_eq (a : ℝ) : F.A a * F.B = (1+a)*log F.M := div_mul_cancel₀ _ F.B0.ne'

lemma L_eq : F.L * F.B = log F.H := div_mul_cancel₀ _ F.B0.ne'

lemma I_mem {v : ℝ} (h : v ∈ F.I) : |v| ≤ 100*F.L := by
  have u : 2/F.B ≤ F.L := div_le_div_of_nonneg_right (by linarith only [F.log_big]) F.B0.le
  have t : -2/F.B ≤ v := h.1
  rw [neg_div] at t
  exact abs_le.mpr ⟨by linarith only [t,u,F.L0],h.2⟩

lemma window : -2/F.B ≤ 100*F.L :=
  (div_nonpos_of_nonpos_of_nonneg (by norm_num) F.B0.le).trans (by linarith only [F.L0])

lemma summands {j : ℕ} (h : j ≤ F.P) :
    10*F.d*j/F.M ≤ F.d/1000 ∧ 10*F.d*j/F.M ≤ (1/1000)/F.B := by
  have e := (Nat.cast_le.mpr h).trans F.P_le
  have hd := mul_pos F.B0 F.d0
  have m : 10^12 * (j:ℝ) ≤ F.M := by
    unfold M
    linarith only [e,mul_pos hd F.H0]
  have b : 10^12*F.B*F.d*(j:ℝ) ≤ F.M := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_left e hd.le,F.H0]
  rw [div_le_iff₀ F.M0,div_le_div_iff₀ F.M0 F.B0]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left m F.d0.le, mul_pos F.d0 F.M0]
  · linarith only [b,F.M0]

end Plan

namespace Medium

variable {F : Plan} (G : Medium F)
include G

lemma scale_H : F.d*F.H ≤ 4 := (mul_le_mul_of_nonneg_left F.high F.d0.le).trans_eq G.scale

lemma β_le : F.B*F.d ≤ 4*log F.H/10^36 := by
  have e := mul_le_mul_of_nonneg_left G.size F.d0.le
  linarith only [e,congrArg (fun x => x * log F.H) G.scale]

lemma d_log : F.d*log F.H ≤ 1/10^40 := by
  have h := Plan.log_small (x := F.H) (by linarith only [F.big])
  linarith only [G.scale_H,mul_le_mul_of_nonneg_left h F.d0.le]

lemma dL : F.d*F.L ≤ (1/10^40)/F.B := by
  rw [Plan.L, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right G.d_log F.B0.le

lemma M_step : 3*F.M ≤ F.B/10^6 := by
  unfold Plan.M
  linarith only [F.step,mul_le_mul_of_nonneg_left G.scale_H F.B0.le,F.B0]

lemma log_hi : log F.M+1 ≤ 11*log F.H/10 := by
  have e : 0 < 1+F.B*F.d := by linarith only [mul_pos F.B0 F.d0]
  rw [Plan.M,log_div (mul_pos e F.H0).ne' (by positivity),log_mul e.ne' F.H0.ne']
  have h := log_le_sub_one_of_pos e
  have j := log_nonneg (show (1:ℝ) ≤ 10^36 by norm_num)
  have k := G.β_le
  have l := F.log_big
  apply le_trans (add_le_add_left (sub_le_self _ j) _)
  have z : F.B*F.d ≤ log F.H / 100 := by linarith only [k,l]
  linarith only [h,z,l]

lemma A_le {a : ℝ} (ha : a ∈ Range) : F.A a ≤ 14*F.L/10 := by
  apply le_of_mul_le_mul_right _ F.B0
  have l : 0 < log F.M := by linarith only [F.log_M,F.log_big]
  linarith only [F.A_eq a,mul_le_mul_of_nonneg_right ha.2 l.le,G.log_hi,F.log_big,F.L_eq]

lemma target : 3/F.H^2 < 1/(1+3*F.M) := by
  have h : F.B*F.d ≤ F.H := by
    linarith only [G.β_le,Plan.log_small (x := F.H) (by linarith only [F.big]),F.H0]
  rw [div_lt_div_iff₀ (pow_pos F.H0 2) (by linarith only [F.M0])]
  unfold Plan.M
  nlinarith only [mul_le_mul_of_nonneg_right h F.H0.le,F.big]

lemma live {w : State} {a : ℝ} (ha : a ∈ Range) (h : F.U a w ≤ 3*F.M) : F.Live a w := by
  have m {x : ℝ} (e : x ≤ w.mean a) : 3/F.H^2 < wt (F.B*x) :=
    G.target.trans_le (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right ((exp_le_exp.mpr (mul_le_mul_of_nonneg_left e F.B0.le)).trans h) _))
  rcases le_total w.v (w.mean a) with g | g
  · exact Or.inl (m g)
  · right
    apply m
    unfold State.x
    linarith only [w.mean_eq ha,mul_le_mul_of_nonneg_left g (by linarith only [ha.1] : 0 ≤ a)]

end Medium

end LongTails.Proofs.SeparableLogisticPairRuns
