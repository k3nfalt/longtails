import LongTails.Proofs.PowerMarginPanelDry
import LongTails.Proofs.PowerMarginPanelVector

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Gram

noncomputable def excess (G : Grid k d) :=
  ∑ i, (dry (G i) + dry (mean G) + dry (coupled i G))

lemma term (G : Grid k d) (i : Fin k) :
    dry (G i) + dry (mean G) + dry (coupled i G) ≤ excess G :=
  single_le_sum (f:=fun j => dry (G j) + dry (mean G) + dry (coupled j G))
    (fun _ _ => add_nonneg (add_nonneg (dry_pos _) (dry_pos _)) (dry_pos _)) (mem_univ i)

lemma excess_pos (G : Grid k d) : 0 ≤ excess G :=
  sum_nonneg fun _ _ => add_nonneg (add_nonneg (dry_pos _) (dry_pos _)) (dry_pos _)

noncomputable def edge (G : Grid k d) :=
  4*√d*(log (8*k) + excess G/(8*k))

noncomputable def deviation (G : Grid k d) := 4*√k*edge G

variable [NeZero k]

lemma excess_bound (hd : 1 ≤ (d:ℝ)) :
    Integrable excess (stdGaussian (Grid k d)) ∧
    (∫ G, excess G ∂stdGaussian (Grid k d)) ≤ k*18 := by
  have hc (i : Fin k) := dry_integral (by fun_prop) (row i) hd
  have hm := dry_integral (by unfold mean axis; fun_prop) (average (k:=k)) hd
  have hp (i : Fin k) := dry_integral (by unfold coupled mean axis; fun_prop) (joint i) hd
  have ha (i : Fin k) : Integrable (fun G => dry (G i) + dry (mean G)) (stdGaussian (Grid k d)) :=
    (hc i).1.add hm.1
  have hi (i : Fin k) (_ : i ∈ univ) : Integrable
      (fun G => dry (G i) + dry (mean G) + dry (coupled i G)) (stdGaussian (Grid k d)) :=
    ((hc i).1.add hm.1).add (hp i).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold excess
  rw [integral_finsetSum _ hi]
  refine le_trans (b:=∑ _ : Fin k, (18:ℝ)) (sum_le_sum fun i _ => ?_) (by simp)
  rw [integral_add (ha i) (hp i).1,integral_add (hc i).1 hm.1]
  linarith [(hc i).2,hm.2,(hp i).2]

lemma total_int {L : ℝ} (hd : 0 < d) (hl : 1 ≤ L) (hk : (8:ℝ)*k ≤ exp L) :
    Integrable deviation (stdGaussian (Grid k d)) ∧
    (∫ G, deviation G ∂stdGaussian (Grid k d)) ≤ 64*L*√k*√d := by
  obtain ⟨hi,hh⟩ := excess_bound (k:=k) (d:=d) (by exact_mod_cast hd)
  have hp : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  refine ⟨((integrable_const _).add (hi.div_const _ ) |>.const_mul _).const_mul _,?_⟩
  unfold deviation edge
  rw [integral_const_mul,integral_const_mul,integral_add (integrable_const _) (hi.div_const _),
    integral_const,probReal_univ,one_smul,integral_div]
  have ht := (log_le_iff_le_exp (by positivity : 0 < (8:ℝ)*k)).mpr hk
  have hu : (∫ G, excess G ∂stdGaussian (Grid k d))/(8*k) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hh,hp]
  linarith only [mul_le_mul_of_nonneg_left (show log (8*k)+
    (∫ G, excess G ∂stdGaussian (Grid k d))/(8*k) ≤ 4*L by linarith)
    (show 0 ≤ √k*√d by positivity)]


lemma edge_pos (G : Grid k d) : 0 ≤ edge G := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast NeZero.pos k
  exact mul_nonneg (by positivity) (add_nonneg (log_nonneg (by linarith))
    (div_nonneg (excess_pos G) (by positivity)))

lemma dpos (G : Grid k d) : 0 ≤ deviation G :=
  mul_nonneg (by positivity) (edge_pos G)

lemma control (G : Grid k d) {v : Point d} (hv : dry v ≤ excess G) :
    |‖v‖^2-d| ≤ edge G := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  by_cases hd : d = 0
  · have hz : v = 0 := by ext i; exact False.elim (by have := i.isLt; omega)
    simpa [hz,hd] using edge_pos G
  have hp : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  refine (dry_bound hp v (log (8*k))).trans ?_
  rw [exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (div_le_div_of_nonneg_right hv (by positivity)) _) (by positivity)

lemma self_bound (G : Grid k d) (i : Fin k) : |‖G i‖^2-d| ≤ edge G :=
  control G (by linarith only [term G i,dry_pos (mean G),dry_pos (coupled i G)])

lemma row_dev (G : Grid k d) (i : Fin k) :
    |⟪axis G,G i⟫-d| ≤ deviation G := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have hr : 0 < rad k := by linarith [(rad_range (k:=k)).1]
  have hu := control G (v:=coupled i G) (by
    linarith only [term G i,dry_pos (mean G),dry_pos (G i)])
  have hv := control G (v:=mean G) (by
    linarith only [term G i,dry_pos (G i),dry_pos (coupled i G)])
  have ht := mul_le_mul_of_nonneg_left hu hr.le
  rw [←abs_of_pos hr,←abs_mul] at ht
  rw [abs_of_pos hr,coupled,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,
    inv_pow,sq_sqrt hr.le,mul_sub,←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,norm_add_sq_real,
    real_inner_comm (mean G),show ⟪mean G,G i⟫ = (√k)⁻¹*⟪axis G,G i⟫ by rw [mean,real_inner_smul_left]] at ht
  have he : |(√k)⁻¹ * ⟪axis G,G i⟫ - (√k)⁻¹*d| ≤ 4*edge G := by
    have hf := mul_le_mul_of_nonneg_right (rad_range (k:=k)).2 (edge_pos G)
    rw [abs_le,rad] at ht
    rw [rad] at hf
    obtain ⟨hh,hj⟩ := abs_le.mp hv
    obtain ⟨hu,hv⟩ := abs_le.mp (self_bound G i)
    rw [abs_le]
    constructor <;> linarith only [hh,hj,hu,hv,ht.1,ht.2,hf,edge_pos G]
  rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (√k)⁻¹),inv_mul_le_iff₀ (by positivity)] at he
  exact he.trans_eq (by unfold deviation; ring)

end Gram

end LongTails.Proofs.PowerMarginPanel
