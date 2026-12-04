import LongTails.Proofs.SeparableLogisticPairData
import LongTails.Proofs.SeparableLogisticPolynomialTrace
import LongTails.Proofs.SeparableLogisticPolynomialShadowScale

open LongTails.Proofs.SeparableLogisticPairFrame
open LongTails.Proofs.SeparableLogisticPairCalibration
open LongTails.Proofs.SeparableLogisticPairHelper
open LongTails.Proofs.SeparableLogisticPairData
open LongTails.Proofs.SeparableLogisticPairParameters
open LongTails.Proofs.SeparableLogisticPairSchedule
open LongTails.Proofs.SeparableLogisticGramTrace
open LongTails.Proofs.SeparableLogisticGramInverse
open LongTails.Proofs.SeparableLogisticPairReference
open LongTails.Proofs.SeparableLogisticPolynomialTrace
open LongTails.Proofs.SeparableLogisticPairShadow
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticShadow
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPolynomialCoupling

noncomputable def aux (g B : ℝ) (P : Site → ℝ) (b : Bool) : ℕ → ℝ
  | 0 => first g P (.inr b)
  | t+1 => aux g B P b t+∑ j,G g P (.inl j) (.inr b)*Real.sigmoid (-(B*((forward (cross g) B)^[t] P) j))

noncomputable def refPath (g B : ℝ) (P : Site → ℝ) (t : ℕ) : Group → ℝ :=
  Sum.elim ((forward (cross g) B)^[t] P) (fun b => aux g B P b t)

lemma partial_step {g B : ℝ} (hg : 0 ≤ 1-19*g^2) (P : Site → ℝ) (t : ℕ) (i : Group) :
    refPath g B P (t+1) i=refPath g B P t i+
      ∑ j : Site,Real.sigmoid (-(B*refPath g B P t (.inl j)))*G g P (.inl j) i := by
  cases i with
  | inr b => simp only [refPath,Sum.elim_inr,Sum.elim_inl,aux]; simp_rw [mul_comm (G g P _ _) _]
  | inl i =>
    let w := (forward (cross g) B)^[t] P
    let q := fun j => Real.sigmoid (-(B*w j))
    change ((forward (cross g) B)^[t+1] P) i=w i+∑ j,q j*⟪active g j,active g i⟫
    rw [Function.iterate_succ_apply',← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hh (j : Site) (hj : j ∈ Finset.univ.erase i) : q j*⟪active g j,active g i⟫ = -(cross g i j*q j) := by
      rw [active_gram hg,ite_eq_right (Finset.mem_erase.mp hj).1]
      have hs : cross g j i=cross g i j := by
        have hne := (Finset.mem_erase.mp hj).1
        by_cases hfst : j.1=i.1
        · simp [cross,hne,Ne.symm hne,hfst]
        · simp [cross,hne,Ne.symm hne,hfst,Ne.symm hfst]
      rw [hs]; ring
    rw [Finset.sum_congr rfl hh,Finset.sum_neg_distrib,active_gram hg i i,ite_eq_left rfl,mul_one]
    change w i+q i-off (cross g) q i=_
    unfold off; ring

lemma coupled {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^128) (hB : 1 ≤ B*g^11) (P : Site → ℝ)
    (hp : ∀ i,0 ≤ P i) (hP : (∑ i,P i) ≤ g^2)
    (walk : Walk (cross g) B (cut g) (noise B) (slack g B) (nested (turns g) levels) (terminal g) P) :
    ∀ t < (nested (turns g) levels).length,∃ i : Site,
        cut g/4 ≤ Real.sigmoid (-(B*scores g B P t (.inl i))) := by
  let T := (nested (turns g) levels).length
  have hgc : g ≤ 1/128 := by linarith
  have hs := pow_le_pow_left₀ hg.le hgc 2
  have hgeom : 0 < 1-19*g^2 := by linarith
  obtain ⟨_,_,_,_,hk⟩ := controls hg hg' hB
  have hbp := hk.scale
  obtain ⟨_,hfail,hmass⟩ := on_walk hk walk
  have hterminal : ∑ i,terminal g i=g^2/4 := by simp [terminal]
  have hp0 : 0 ≤ ∑ i,P i := Finset.sum_nonneg (fun i _ => hp i)
  have haux (t : ℕ) (ht : t ≤ T) (b : Bool) : g^2/4 ≤ refPath g B P t (.inr b) := by
    have hh (c : ℝ) (hA : ∀ j,-(c*(32*g^2)) ≤ G g P (.inl j) (.inr b)) :=
      reference_margin hk P (aux g B P b) _ c hA (fun _ => rfl) t
    change g^2/4 ≤ aux g B P b t
    cases b with
    | true =>
      have hh' := hh 0 (fun j => by
        change _ ≤ ⟪active g j,g • separator⟫
        rw [real_inner_smul_right,real_inner_comm,sep_active]; nlinarith [sq_nonneg g])
      simp only [zero_mul,add_zero,aux] at hh'
      linarith [first_anchor hg hgc P hp hP,sq_nonneg g]
    | false =>
      have hh' := hh 2 (fun j => by
        change _ ≤ ⟪active g j,helper g P⟫
        rw [real_inner_comm,calibrated hg hgeom]; linarith [hp j,sq_nonneg g])
      have h₁ := hmass t ht
      rw [hterminal] at h₁
      simp only [aux] at hh'
      linarith [first_helper hg hgc P hp hP]
  have hG (j i : Group) : |G g P j i| ≤ 1 := by
    apply (abs_real_inner_le_norm _ _).trans
    simpa only [one_mul] using mul_le_mul (properties hg hgc P hp hP j).1
      (properties hg hgc P hp hP i).1 (norm_nonneg _) zero_le_one
  let H := 2*Real.exp (-(B*g^2/4))
  have hdef (t : ℕ) (ht : t < T) (i : Group) :
      |update (G g P) B (refPath g B P t) i-refPath g B P (t+1) i| ≤ H := by
    rw [partial_step hgeom.le]
    simp only [update,Fintype.sum_sum_type,Fintype.sum_bool]
    let z := refPath g B P t
    have hh (b : Bool) : |Real.sigmoid (-(B*z (.inr b)))*G g P (.inr b) i| ≤ Real.exp (-(B*g^2/4)) := by
      have hq := (sigmoid_neg_le_exp _).trans (Real.exp_le_exp.mpr (show -(B*z (.inr b)) ≤ -(B*g^2/4) by
        nlinarith only [mul_le_mul_of_nonneg_left (haux t ht.le b) hbp.le]))
      rw [abs_mul,abs_of_nonneg (Real.sigmoid_nonneg _)]
      simpa using mul_le_mul hq (hG _ _) (abs_nonneg _) (Real.exp_pos _).le
    have hb := (abs_add_le _ _).trans (add_le_add (hh true) (hh false))
    dsimp only [H]; dsimp only [z] at hb
    convert hb using 1 <;> ring
  have hin : scores g B P 0=refPath g B P 0 := by
    rw [init_scores]; funext i
    cases i with
    | inl i => exact first_active hg hgeom P i
    | inr b => rfl
  have he := error (G g P) hG hbp.le (by dsimp [H]; positivity : 0 ≤ H) T (scores g B P) (refPath g B P)
    hin (fun t _ => scores_step g B P t) hdef
  intro t ht
  obtain ⟨i,hi⟩ := hfail t ht
  refine ⟨i,?_⟩
  have hlim := horizon hg hgc
  have hts : ((t:ℝ)+1)*g^8 ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_succ ht.le)) (pow_nonneg hg.le 8)).trans hlim
  have hh := LongTails.Proofs.SeparableLogisticPolynomialShadowScale.budget hg hg' hB t hts
  have hpoint := he t ht.le (.inl i)
  change |scores g B P t (.inl i)-((forward (cross g) B)^[t] P) i| ≤ _ at hpoint
  norm_num [Fintype.card_sum,Fintype.card_prod] at hpoint
  let x := scores g B P t (.inl i)
  let y := ((forward (cross g) B)^[t] P) i
  have hl := sigmoid_lip (-(B*y)) (-(B*x))
  rw [show -(B*x)- -(B*y) = -B*(x-y) by ring,abs_mul,abs_neg,abs_of_pos hbp] at hl
  have hm := mul_le_mul_of_nonneg_left hpoint hbp.le
  dsimp only [H] at hm
  change cut g/4 ≤ Real.sigmoid (-(B*x))
  change cut g/2 ≤ Real.sigmoid (-(B*y)) at hi
  have heq : |x-y| = |scores g B P t (.inl i)-((forward (cross g) B)^[t] P) i| := rfl
  rw [← heq] at hm
  linarith [(abs_le.mp hl).1]

end LongTails.Proofs.SeparableLogisticPolynomialCoupling
