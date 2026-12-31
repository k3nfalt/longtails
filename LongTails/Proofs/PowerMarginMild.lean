import LongTails.Proofs.PowerMarginWavelet

open MeasureTheory ProbabilityTheory Real

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginMellin PowerMarginResponse PowerMarginLogit PowerMarginSpline

def Mild {X : Type*} [TopologicalSpace X] (a : X → ℝ) :=
  Continuous a ∧ ∃ C, ∀ x, |a x| ≤ C

namespace Mild

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : X → ℝ}

lemma const (c : ℝ) : Mild (fun _ : X => c) :=
  ⟨continuous_const,|c|,fun _ => le_rfl⟩

lemma comp (hf : Mild f) {a : Y → X} (ha : Continuous a) : Mild (fun x => f (a x)) :=
  ⟨hf.1.comp ha,hf.2.choose,fun _ => hf.2.choose_spec _⟩

lemma add (hf : Mild f) (hg : Mild g) : Mild (fun x => f x + g x) :=
  ⟨hf.1.add hg.1,hf.2.choose+hg.2.choose,fun x => (abs_add_le _ _).trans
    (add_le_add (hf.2.choose_spec x) (hg.2.choose_spec x))⟩

lemma mul (hf : Mild f) (hg : Mild g) : Mild (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1,hf.2.choose*hg.2.choose,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hf.2.choose_spec x) (hg.2.choose_spec x) (abs_nonneg _)
    ((abs_nonneg _).trans (hf.2.choose_spec x))

lemma lp [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hf : Mild f) : MemLp f 2 μ :=
  MemLp.of_bound hf.1.aestronglyMeasurable hf.2.choose
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hf.2.choose_spec _)

lemma int [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hf : Mild f) : Integrable f μ := hf.lp.integrable (by norm_num)

end Mild

variable {s : ℝ}

lemma wave_mild (hs : 0 < s) : Mild (wave s) := by
  refine ⟨continuous_iff_continuousAt.mpr fun t => (wave_diff s t).continuousAt,
    1+s⁻¹,fun t => ?_⟩
  rw [wave,abs_mul,abs_of_pos (exp_pos _),exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))
  rw [add_mul,mul_add s⁻¹,inv_mul_cancel_left₀ hs.ne']; nlinarith [sq_nonneg (|t|-1),sq_abs t,
    mul_nonneg hs.le (sq_nonneg t),inv_pos.mpr hs]

lemma slope_mild (hs : 0 ≤ s) : Mild (PowerMarginMellin.slope s) :=
  ⟨continuous_iff_continuousAt.mpr fun t => (slope_diff s t).continuousAt,3,slope_size hs⟩

lemma bend_mild (hs : 0 ≤ s) : Mild (bend s) :=
  ⟨by unfold bend; fun_prop,_,bend_size hs⟩

lemma drag_mild (m : Model) : Mild (drag m) :=
  ⟨continuous_iff_continuousAt.mpr fun t => (drag_diff m t).continuousAt,1/2,fun _ => cap _⟩

lemma mag_mild (m : Model) : Mild (mag m) := by
  have hγ := m.hγ
  have hδ := m.hδ
  refine ⟨?_,m.δ*(m.γ^2)^(-m.a),fun t => ?_⟩
  · unfold mag PowerMarginRegular.scale
    exact continuous_const.mul ((by fun_prop : Continuous (fun t : ℝ => t^2+m.γ^2)).rpow_const
      (fun x => Or.inl (by positivity)))
  rw [abs_of_pos (hp _ _)]
  unfold mag PowerMarginRegular.scale
  gcongr m.δ*?_
  exact rpow_le_rpow_of_nonpos (sq_pos_of_pos hγ) (le_add_of_nonneg_left (sq_nonneg _))
    (neg_nonpos.mpr m.ha)

lemma push_mild (m : Model) : Mild (push m) := by
  have h : |(1:ℝ)| = 1 := by norm_num
  have hm := (Mild.const 12).mul (mag_mild m)
  refine ⟨?_,hm.2.choose,fun t => (push_size m _).trans ((le_abs_self _).trans
    (hm.2.choose_spec t))⟩
  exact continuous_iff_continuousAt.mpr fun t =>
    (((grade_diff m h t).mul (bit_diff m h t)).const_mul 2).continuousAt

end LongTails.Proofs.PowerMarginBand
