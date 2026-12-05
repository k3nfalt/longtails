import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticTripleCount
import LongTails.Proofs.SeparableLogisticTripleWindow
import LongTails.Proofs.SeparableLogisticNormalization

open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTripleComplexity

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution SeparableLogisticTrajectory
open SeparableLogisticTripleScores SeparableLogisticTripleContacts SeparableLogisticTripleStretch
open SeparableLogisticTripleWindow SeparableLogisticNormalization
open LongTails.Algorithms.SeparableLogisticThreeSampleRate

lemma hit {p : Params} (D : Instance p) (hn : (p.n:ℕ)=3) (hγ : 0<p.γ)
    (εp : 0<p.ε) (εu : p.ε<Real.log 2) :
    let g := p.γ/(2*p.R)
    let m := p.ε/4
    let L := logarithm g m
    let K := ⌈800*L/g^4⌉₊
    let η := temperature g m*(p.n:ℝ)/p.R^2
    0<η ∧ loss D.val ((stoppedStep D.val η)^[time K] 0)≤p.ε := by
  intro g m L K η
  obtain ⟨hR,x,u,unit,hx,hs,hr⟩ := rows_scaled D hγ
  have gp : 0<g := div_pos hγ (by positivity)
  have gu : g≤1 := (hs 0).trans ((real_inner_le_norm _ _).trans (by rw [unit,one_mul];exact hx 0))
  have mp : 0<m := by dsimp only [m];positivity
  have mu : m≤1/2 := by dsimp only [m];linarith only [εu,Real.log_two_lt_d9]
  have ⟨_,bp,budgetStep,_⟩ := parameters gp gu mp (mu.trans (by norm_num))
  have rn : (p.n:ℝ)=3 := by exact_mod_cast hn
  have card : Fintype.card (Fin p.n)=3 := by simpa only [Fintype.card_fin] using hn
  let B := temperature g m
  have θp : 0<η := by dsimp only [η];positivity
  refine ⟨θp,?_⟩
  obtain ⟨z⟩ := rows x u gp hx unit hs
  have peak : ∃ i,z.l i=1 := by
    obtain ⟨i,eq⟩ := exists_eq_ciSup_of_finite (f:=fun i : Fin p.n => ‖D.val.x i‖)
    change ‖D.val.x i‖=radius D.val at eq
    have actual : ‖signed D.val i‖=p.R := by
      apply Eq.trans _ (eq.trans D.property.2)
      dsimp only [signed];split <;> simp
    rw [hr,norm_smul,Real.norm_eq_abs,abs_of_pos hR,z.decomp i,norm_smul,
      Real.norm_eq_abs,abs_of_pos (gp.trans_le (z.len i).1),z.unit,mul_one] at actual
    refine ⟨i,?_⟩
    exact (mul_left_cancel₀ hR.ne' (actual.trans (mul_one p.R).symm))
  have ready : ∃ j≤time K,loss D.val ((step D.val η)^[j] 0)≤p.ε := by
    by_contra! no
    have mass (t : ℕ) (tk : t<time K) : m≤∑ i,weight x B t i := by
      have h := no t tk.le
      rw [path_scaled D.val x hR.ne' hr B] at h
      unfold loss at h
      simp_rw [score_scaled D.val x hR.ne' hr B] at h
      rw [lt_div_iff₀ (by positivity)] at h
      apply le_trans _ (mass_of_failure x B p.ε t (by simpa only [Fintype.card_fin,mul_comm] using h))
      rw [card];norm_num only [Nat.cast_ofNat];exact le_min mu (by dsimp only [m];linarith)
    have W := window gp gu mp (mu.trans (by norm_num)) u unit hs hx card peak K mass
    have count := SeparableLogisticTripleCount.count W (finCongr hn.symm) bp gu
    have cap := total_bound x u B gp unit hs hx mp budgetStep (time K) mass
    rw [card] at cap
    norm_num only [Nat.cast_ofNat] at cap
    have non : 0≤total x B (time 0) := Finset.sum_nonneg fun i _ => coeff_nonneg x B _ i
    have A : 0≤128*L/g^2 := by positivity [show 0≤L by linarith only [W.logOne]]
    have diff : total x B (time K)-total x B (time 0)≤6/g^2 := by linarith only [cap,non]
    have up := mul_le_mul_of_nonneg_left diff A
    have lo : 800*L/g^4≤(K:ℝ) := Nat.le_ceil _
    change (K:ℝ) ≤ (128*L/g^2)*(total x B (time K)-total x B (time 0))+4*L/g^2 at count
    have gap : (128*L/g^2)*(6/g^2)+4*L/g^2 < 800*L/g^4 := by
      field_simp [gp.ne']
      nlinarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ (n:=2) gp.le gu)
        (show 0≤L by linarith only [W.logOne]),W.logOne]
    linarith only [up,count,lo,gap]
  obtain ⟨j,lim,good⟩ := ready
  exact stopped_reaches D.val η lim good

end LongTails.Proofs.SeparableLogisticTripleComplexity
