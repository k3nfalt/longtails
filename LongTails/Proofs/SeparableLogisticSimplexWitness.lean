import LongTails.Proofs.SeparableLogisticHelperMargin
import LongTails.Proofs.SeparableLogisticSimplexFrame
import LongTails.Proofs.SeparableLogisticActiveData

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticShadow
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticHelperEstimates
open LongTails.Proofs.SeparableLogisticHelperInvariant
open LongTails.Proofs.SeparableLogisticHelperMargin
open LongTails.Proofs.SeparableLogisticSimplexParameters
open LongTails.Proofs.SeparableLogisticSimplexPath
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSimplexWitness

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma run_norm {a : ℝ} (ha : 0 ≤ a) (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1)
    (l : List ι) (v : ι → ℝ) : ∑ i, |run a l v i| ≤ ∑ i, |v i| := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => exact (ih (fire a i v)).trans (fire_norm ha hs i v)

lemma positive_witness {a B δ D : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1) (hB : 0 < B) (hδ : 0 < δ)
    (hscl : Real.log (2/δ)/B ≤ δ/2) (l : List ι) (u : ι → ℝ)
    (hu : ∀ i,0 ≤ u i) (hu' : (∑ i,u i) ≤ D/2) (hd : D ≤ 1/4)
    (habove : above a (2*δ) l u)
    (hcost : l.length*(2*Real.log (2/δ)/B) ≤ min (D/2) (min (a*δ/4) (min δ (1/4)))) :
    ∃ w : ι → ℝ, (∀ i,0 ≤ w i) ∧ (∑ i,|w i|) ≤ D ∧
      trace a B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*a*δ/4))) l u w := by
  obtain ⟨w,hpos,ht,he⟩ := reverse_path_sign ha ha' hs hB hδ hscl l u u hu (by linarith) habove 0
    (by simp) (by simpa only [zero_add] using hcost.trans (min_le_right _ _))
  refine ⟨w,fun i => hpos i (hu i),?_,ht⟩
  calc
    _ ≤ ∑ i,(|w i-run a l u i|+|run a l u i|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sub_add_cancel] using abs_add_le (w i-run a l u i) (run a l u i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      have hrun := run_norm ha hs l u
      simp only [abs_of_nonneg (hu _)] at hrun
      linarith [(le_min_iff.mp hcost).1]

lemma reverse_witness {a B δ D : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1) (hB : 0 < B) (hδ : 0 < δ)
    (hscl : Real.log (2/δ)/B ≤ δ/2) (l : List ι) (u : ι → ℝ)
    (hu : ∀ i,0 ≤ u i) (hu' : (∑ i,u i) ≤ D/2) (hd : D ≤ 1/4)
    (habove : above a (2*δ) l u)
    (hcost : l.length*(2*Real.log (2/δ)/B) ≤ min (D/2) (min (a*δ/4) (min δ (1/4)))) :
    ∃ w : ι → ℝ, (∑ i,|w i|) ≤ D ∧
      trace a B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*a*δ/4))) l u w := by
  obtain ⟨w,_,hw⟩ := positive_witness ha ha' hs hB hδ hscl l u hu hu' hd habove hcost
  exact ⟨w,hw⟩

lemma hard_prefix {p : Params} (index : (ι ⊕ Unit) ≃ Fin p.n) (u : Point p) (v : ι → Point p)
    (i₀ : ι) {a s g R B δ D : ℝ} (hg : 0 < g) (hg' : g ≤ 1/8)
    (hr : 1 ≤ (Fintype.card ι : ℝ)) (ha : 0 ≤ a) (ha' : a ≤ 1) (hs : 0 < s)
    (hrow : s=1-((Fintype.card ι : ℝ)-1)*a) (hsize : (Fintype.card ι : ℝ)*s=1/4)
    (hgeom : (Fintype.card ι : ℝ)*g^2 ≤ s/6)
    (hD : D ≤ ((Fintype.card ι : ℝ)*g^2/s)/4096) (hDs : D ≤ s/8) (hD' : D ≤ 1/64)
    (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2)
    (hR : 0 < R) (hγ : R*g=p.γ) (hRp : R=p.R) (hB : 0 < B)
    (l : List ι) (z w : ι → ℝ) (hw : (∑ i,|w i|) ≤ D)
    (ht : trace a B δ ((Fintype.card ι : ℝ)*Real.exp (-(B*a*δ/4))) l z w)
    (e : ℕ → ℝ) (e0 : 0 ≤ e 0)
    (es : ∀ j < l.length, Real.exp (-(B*((Fintype.card ι : ℝ)*g^2/s/128))) +
      (1+(Fintype.card ι : ℝ)*B)*e j + (Fintype.card ι : ℝ)*Real.exp (-(B*a*δ/4)) ≤ e (j+1))
    (hroom : ∀ j ≤ l.length, (∑ k, |z k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+
      (Fintype.card ι : ℝ)*e j ≤ 2*D)
    (hacc : ∀ j < l.length, (p.n : ℝ)*p.ε < δ/2-B*e j) :
    ∃ I : Instance p, ∀ j < l.length, p.ε < loss I.val ((step I.val (B*(p.n : ℝ)/R^2))^[j+1] 0) := by
  let t := coefficient a s g w
  let d := projection a s w
  let h := make u v t g
  let y := fun i => g • u+v i
  let I := data index y h R
  have hG (j i : ι) : ⟪y j,y i⟫=column a j i := centered_gram a g u v hu ho hv i j
  have hy (i : ι) : ‖y i‖=1 := by
    have hh := hG i i
    simp only [real_inner_self_eq_norm_sq,column,ite_true] at hh
    nlinarith [norm_nonneg (y i)]
  have hnorm : ‖h‖ ≤ 1 := helper_norm u v w hg hg' hr ha hs hrow hsize hgeom hD hD' hu hv hw
  have htpos (i : ι) : 0 ≤ t i := by
    have hh := coeff_control hr hs hg ha hsize hgeom hw hD i
    change _ ≤ t i-1 at hh
    linarith [show 0 ≤ ((Fintype.card ι : ℝ)*g^2/s)/4 by positivity]
  refine ⟨⟨I,(exact_margin index u v t R g hR.le hg.le hu ho htpos).trans hγ,
    (exact_radius index y h R hR.le hnorm hy i₀).trans hRp⟩,?_⟩
  obtain ⟨hi,hstart⟩ := helper_initial u v w hg hr ha hs hrow hsize hgeom hD hDs hu ho hv hw
  have hr' : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hden : s-(Fintype.card ι : ℝ)*g^2 ≠ 0 := by linarith
  have hrange (i : ι) : ⟪h,y i⟫=2*w i-s := (helper_cross a g u v t hu ho hv i).trans
    (coefficient_cross hr' hrow hden (by linarith) i)
  have horth (i : ι) : ⟪h-∑ j,d j • y j,y i⟫=0 := by
    rw [inner_sub_left,sum_inner,hrange]
    simp_rw [real_inner_smul_left,hG]
    rw [show (∑ j,d j*column a j i)=2*w i-s from projection_eq hr' hrow hs.ne' (by linarith) w i,sub_self]
  have hcross (i : ι) : |⟪h,y i⟫| ≤ 1 := by
    exact (abs_real_inner_le_norm h (y i)).trans (by simpa only [hy,mul_one] using hnorm)
  change (Fintype.card ι : ℝ)*g^2/s/64 ≤ ⟪path y h B 0,h⟫ at hstart
  have hh := follows y h d ha ha' (by linarith) hB.le (projection_bound hr ha hs hDs hD' hw)
    horth hG hcross ht hi hw (by
      linarith only [hD,hstart,show 0 ≤ (Fintype.card ι : ℝ)*g^2/s by positivity]) le_rfl e e0 es hroom
  intro j hj
  obtain ⟨i,hit⟩ := hh j hj
  have hval := row_loss I ((B/R) • path y h B j) (index (.inl i))
  have hscore := score_scaled I (normalized index y h) hR.ne' (signed_row index y h R) B
    (path y h B j) (index (.inl i))
  rw [hscore] at hval
  simp only [normalized,Equiv.symm_apply_apply,Sum.elim_inl] at hval
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  change p.ε < loss I ((step I _)^[j+1] 0)
  rw [path_scaled I _ hR.ne' (signed_row index y h R),normalized_path]
  exact ((lt_div_iff₀ hn).mpr (by linarith [hacc j hj])).trans_le hval

end LongTails.Proofs.SeparableLogisticSimplexWitness
