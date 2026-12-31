import LongTails.Proofs.PowerMarginCrops
import LongTails.Proofs.PowerMarginCurrency

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

open PowerMarginTally


open PowerMarginTriangle PowerMarginQuartic

variable {l : ℕ} {K G Q W B : ℝ}

open Set

noncomputable def major (M : Model) (s : ℝ) :=
  PowerMarginMellin.density M.a (M.γ^2) s * (40+6*s+4*s^2)

lemma major_int (M : Model) (ha : 0 < M.a) :
    IntegrableOn (major M) (Ioi 0) := by
  have hr := sq_pos_of_pos M.hγ
  have hi := PowerMarginMellin.finite ha hr
  have hj := PowerMarginMellin.finite (show 0 < M.a+1 by positivity) hr
  have hk := PowerMarginMellin.finite (show 0 < M.a+1+1 by positivity) hr
  refine (((hi.const_mul 40).add (hj.const_mul 6)).add (hk.const_mul 4)).congr
    ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => ?_))
  have hp := (mem_Ioi.mp hs).ne'
  simp only [Pi.add_apply,major,PowerMarginMellin.density]
  rw [show M.a+1+1-1 = M.a+1-1+1 by ring,rpow_add_one hp,
    show M.a+1-1 = M.a-1+1 by ring,rpow_add_one hp]
  ring

lemma cover_bend (M : Model) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    |PowerMarginMellin.density M.a (M.γ^2) s * bend s t| ≤ major M s := by
  have hd : 0 ≤ PowerMarginMellin.density M.a (M.γ^2) s := by
    unfold PowerMarginMellin.density; positivity
  rw [abs_mul,abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left (bend_size hs.le _) hd

lemma raw_mild (M : Model) (ha : 0 < M.a) : Mild (raw M) := by
  have hg := Real.Gamma_pos_of_pos ha
  have hd := M.hδ
  refine ⟨?_,M.δ * ((∫ s in Ioi 0, major M s)/Gamma M.a),fun t => ?_⟩
  · have := M.hγ
    unfold raw second
    have hp (a : ℝ) : Continuous (fun t : ℝ => (t^2+M.γ^2)^a) :=
      Continuous.rpow_const (by fun_prop) (fun x => Or.inl (by positivity))
    exact continuous_const.mul (((continuous_const.mul continuous_id').mul (hp _)).add
      ((continuous_const.mul (continuous_id'.pow 3)).mul (hp _)))
  rw [raw,abs_mul,abs_of_pos hd]
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [le_div_iff₀ hg,mul_comm,← abs_of_pos hg,← abs_mul,← decompose ha M.hγ]
  exact (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (major_int M ha)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs => cover_bend M (mem_Ioi.mp hs) _))

lemma hess_mild (M : Model) (ha : 0 < M.a) {y : ℝ} (hy : |y| = 1) : Mild (hess M y) := by
  obtain ⟨_,c,hc⟩ := raw_mild M ha
  obtain ⟨_,d,hd⟩ := mag_mild M
  refine ⟨PowerMarginResponse.smooth M hy,512*d^2+c,fun t => ?_⟩
  have he := (abs_sub_abs_le_abs_sub _ _).trans (error M hy t)
  rw [abs_mul,hy,one_mul] at he
  have hm := pow_le_pow_left₀ (hp M t).le ((le_abs_self _).trans (hd t)) 2
  linarith [hc t]

end LongTails.Proofs.PowerMarginBand
