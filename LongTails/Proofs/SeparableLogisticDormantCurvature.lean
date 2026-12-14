import LongTails.Proofs.SeparableLogisticGramInverse
import Mathlib.Analysis.InnerProductSpace.Basic
import LongTails.Proofs.SeparableLogisticControlledSchedule
import LongTails.Proofs.SeparableLogisticFiring
import LongTails.Proofs.SeparableLogisticLiftedInverse

namespace LongTails.Proofs.SeparableLogisticInverseEnergy

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma step (u x z : E) {a L q : ℝ} (hx : ‖x‖=1) (ha : 8 ≤ a)
    (hsmall : ‖z‖^2 ≤ L) (hz : ⟪u,z⟫ ≤ L) (hq : q=a*⟪u,x⟫) :
    q^2/4 ≤ (‖u-(q • x+z)‖^2-‖u‖^2)+3*L ∧ ‖q • x+z‖^2 ≤ 2*q^2+2*L := by
  have hx' : ‖q • x‖^2=q^2 := by rw [norm_smul,hx,mul_one,Real.norm_eq_abs,sq_abs]
  have h₁ := sq_nonneg (‖q • x‖-‖z‖)
  have h₂ := (abs_le.mp (abs_real_inner_le_norm (q • x) z))
  have h₃ := (mul_le_mul_of_nonneg_right ha (sq_nonneg ⟪u,x⟫))
  have h₄ : 8*q*⟪u,x⟫ ≤ q^2 := by
    rw [hq]
    nlinarith only [mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ a)]
  have h₅ : q^2/2-‖z‖^2 ≤ ‖q • x+z‖^2 := by
    rw [norm_add_sq_real]
    nlinarith only [sq_nonneg (‖q • x‖-2*‖z‖),h₂.1,hx']
  constructor
  · rw [norm_sub_sq_real,inner_add_right,real_inner_smul_right]
    nlinarith only [h₄,h₅,hsmall,hz]
  · rw [norm_add_sq_real]
    nlinarith only [h₁,h₂.2,hx',hsmall]

end LongTails.Proofs.SeparableLogisticInverseEnergy

namespace LongTails.Proofs.SeparableLogisticColdSchedule

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticWarmKick
open LongTails.Proofs.SeparableLogisticWarmTransition
open LongTails.Proofs.SeparableLogisticCenteredStep
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutInflux
open LongTails.Proofs.SeparableLogisticGeometricSites

variable {k : ℕ}

noncomputable def envelope (F : Model k) (x : ℕ → Node F) (i : Site k) (t : ℕ) :=
  if t=0 ∨ i=(x t).p then 0 else (8/7)*mass F (x t) i

noncomputable def delta (F : Model k) (i : Site k) := 16/(F.w i.1)^2

lemma envelope_pos (F : Model k) (x : ℕ → Node F) (i : Site k) (t : ℕ) : 0 ≤ envelope F x i t := by
  unfold envelope; split <;> first | exact le_rfl | exact mul_nonneg (by norm_num) (mul_nonneg (F.positive _).le (Real.sigmoid_nonneg _))

lemma total (F : Model k) : (∑ i,delta F i) ≤ 1/100 := by
  let l := Fin.last k
  have h := inv_sum l Finset.univ (fun j _ => Fin.le_last _) (by linarith [F.hM] : 0 < F.M)
  have hs : size F.M l=F.M := by simp [l,size]
  rw [hs] at h
  have hM : 512 ≤ F.M := by
    have hh' := mul_le_mul (show F.b ≤ 1 by linarith [F.small]) (show F.b ≤ 1 by linarith [F.small]) F.hb.le zero_le_one
    nlinarith only [F.floor,mul_le_mul_of_nonneg_right hh' (by linarith [F.hM] : 0 ≤ F.M)]
  have hδ : (∑ i,delta F i)=16*(∑ i : Site k,1/(F.w i.1)^2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp only [delta]; ring
  rw [hδ]
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤16)
  apply hh.trans
  rw [mul_div_assoc',div_le_iff₀ (pow_pos (by linarith [F.hM]) 2)]
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤512) hM 2]

noncomputable def penalty (F : Model k) (v : Node F) (i : Site k) :=
  let w := F.w i.1
  if i = v.p then 1/w^4 else 16*w*(8*w*Real.exp (-v.Y i))

lemma penalty_pos (F : Model k) (v : Node F) (i : Site k) : 0 ≤ penalty F v i := by
  have hw := F.wp i.1
  dsimp only [penalty]
  split <;> positivity

lemma cold_bound (F : Model k) (v : Node F) (i : Site k) (hi : i ≠ v.p) :
    2*penalty F v i ≤ 1/(F.w i.1)^4 := by
  let w := F.w i.1
  have hp : 0 < w := F.wp _
  have hw : 8 ≤ w := weight F.env _
  have h := cold_tail (a := F.b^2/4096) (by positivity [F.hb]) hw (F.env.scale i.1)
  have he := Real.exp_le_exp.mpr (neg_le_neg (v.state.warm i hi))
  have hb : 8*w*Real.exp (-v.Y i) ≤ 1/w^8 :=
    (mul_le_mul_of_nonneg_left he (by positivity)).trans h
  rw [penalty,ite_eq_right hi]
  change 2*(16*w*_) ≤ 1/w^4
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 16*w))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  field_simp
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hw 3]

lemma penalty_cap (F : Model k) (v : Node F) (i : Site k) :
    4*F.w i.1*penalty F v i ≤ delta F i ∧ penalty F v i ≤ delta F i := by
  have hp := F.wp i.1
  have hw : 8 ≤ F.w i.1 := weight F.env _
  have hb : penalty F v i ≤ 1/(F.w i.1)^4 := by
    by_cases hi : i = v.p
    · rw [penalty,ite_eq_left hi]
    linarith only [cold_bound F v i hi,penalty_pos F v i]
  have h : 4*F.w i.1*penalty F v i ≤ delta F i := by
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*F.w i.1)).trans
    dsimp only [delta]
    field_simp
    linarith only [hw]
  exact ⟨h,(le_mul_of_one_le_left (penalty_pos F v i) (by linarith only [hw] : 1 ≤ 4*F.w i.1)).trans h⟩

lemma decay (F : Model k) (x : ℕ → Node F) (t : ℕ) (hm : Move F (x t) (x (t+1)))
    (i : Site k) (hi : i ≠ (x (t+1)).p) :
    (4*F.w i.1+1)*(penalty F (x (t+1)) i+4*envelope F x i (t+1)) ≤ 4*F.w i.1*penalty F (x t) i := by
  let w := F.w i.1
  let P := penalty F (x (t+1)) i
  have hw : 8 ≤ w := weight F.env _
  have hp : 0 < w := F.wp _
  have hP : 0 ≤ P := penalty_pos F _ _
  have hdec : (4*w+4)*P ≤ 4*w*penalty F (x t) i := by
    by_cases h : i = (x t).p
    · rw [penalty, ite_eq_left h]
      have hsmall : 2*P ≤ 1/w^4 := cold_bound F _ _ hi
      nlinarith only [mul_le_mul_of_nonneg_left hsmall hp.le,mul_le_mul_of_nonneg_right hw hP,hP]
    have hd : 1/w ≤ drift F.env i := by
      change 1/w ≤ F.b^2*F.M^2/(16*w)
      have hm' : 0 < F.M := by linarith only [F.hM]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right F.floor hm'.le,F.hM]
    have hex : 1/w+1 ≤ Real.exp (-(x t).Y i - (-(x (t+1)).Y i)) :=
      (add_le_add_left (show 1/w ≤ -(x t).Y i - (-(x (t+1)).Y i) by
        linarith only [hm.drift i hi h,hd]) 1).trans (Real.add_one_le_exp _)
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at hex
    have he := mul_le_mul_of_nonneg_left hex (show 0 ≤ w by positivity)
    rw [← mul_assoc,mul_add,mul_one_div_cancel hp.ne',mul_one] at he
    dsimp only [P,penalty]
    rw [ite_eq_right hi,ite_eq_right h]
    change (4*w+4)*(16*w*(8*w*_)) ≤ 4*w*(16*w*(8*w*_))
    nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg w)]
  have henv : 8*w*envelope F x i (t+1) ≤ P := by
    have he := SeparableLogisticFiring.sigmoid_neg_le_exp (offset (F.m i) w+(x (t+1)).Y i)
    have hh := mul_le_mul_of_nonneg_left he (F.positive i).le
    rw [cold_exp (F.positive i) hp] at hh
    change mass F (x (t+1)) i ≤ 8*w*Real.exp (-(x (t+1)).Y i) at hh
    dsimp only [P,penalty]
    rw [ite_eq_right hi,envelope,ite_eq_right (not_or.mpr ⟨by omega,hi⟩)]
    change _ ≤ 16*w*(8*w*_)
    nlinarith only [mul_le_mul_of_nonneg_left hh hp.le,mul_nonneg hp.le
      (show 0 ≤ mass F (x (t+1)) i from mul_nonneg (F.positive i).le (Real.sigmoid_nonneg _))]
  change (4*w+1)*(P+4*_) ≤ 4*w*_
  nlinarith only [henv,hdec,mul_le_mul_of_nonneg_right hw (envelope_pos F x i (t+1)),envelope_pos F x i (t+1)]

end LongTails.Proofs.SeparableLogisticColdSchedule

namespace LongTails.Proofs.SeparableLogisticPhysicalCurvature

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticSecants
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticColdSchedule
open scoped RealInnerProductSpace

variable {k : ℕ}

lemma guards (F : Model k) (x : ℕ → Node F) (t : ℕ) (hm : Move F (x t) (x (t+1)))
    (y : Space (Site k)) (hy : ∀ i,⟪y,rowVec F i⟫=score F (x (t+1)) i) :
    let a := (x (t+1)).p
    let d := curvature (rowVec F) F.m y
    16 ≤ d a ∧ (∀ i ≠ a,(8/7)*d i ≤ envelope F x i (t+1)) ∧
      (∑ i,envelope F x i (t+1)) ≤ 1/100 ∧ (∑ i ∈ Finset.univ.erase a,d i) ≤ 1/64 := by
  let v := x (t+1)
  let a := v.p
  let d := curvature (rowVec F) F.m y
  have he (i : Site k) : d i=mass F v i*(1-mass F v i/F.m i) := by
    dsimp only [d,curvature,SeparableLogisticSecants.slope]; rw [hy i]
    have hh : mass F v i/F.m i=Real.sigmoid (-(score F v i)) := by dsimp only [mass,score]; field_simp [(F.positive i).ne']
    rw [hh]; dsimp only [mass,score,v]; ring
  have hmpos (i : Site k) : 0 < mass F v i := mul_pos (F.positive i) (Real.sigmoid_pos _)
  have hdpos (i : Site k) : 0 ≤ d i := mul_nonneg (F.positive _).le (positive _).le
  have hub := hm.upper.trans (amplitude_cap F (x t) a)
  have hroom := F.env.room a.1
  change 2^20 ≤ F.b^2*F.w a.1 at hroom
  have hB := mul_le_mul_of_nonneg_right (show F.b ≤ 1 by linarith [F.small]) (mul_nonneg F.hb.le (F.wp a.1).le)
  have ha : F.b*F.w a.1/4 ≤ (x t).Y a := SeparableLogisticWarmState.amplitude F.env (x t).state hm.chosen
  have hmin : 32 ≤ mass F v a := by nlinarith only [hB,hroom,ha,hm.lower]
  have hlow : 16 ≤ d a := by
    have hh : 1/2 ≤ 1-mass F v a/F.m a := by
      have h := (div_le_iff₀ (F.positive a)).mpr (show mass F v a ≤ 1/2*F.m a by linarith only [hub])
      linarith only [h]
    rw [he]; nlinarith only [hmin,mul_le_mul_of_nonneg_left hh (hmpos a).le]
  have hr (i : Site k) (hi : i ≠ a) : (8/7)*d i ≤ envelope F x i (t+1) := by
    rw [envelope,ite_eq_right (not_or.mpr ⟨by omega,hi⟩),he]
    have hq := div_nonneg (hmpos i).le (F.positive i).le
    nlinarith only [mul_nonneg (hmpos i).le hq]
  have hw (i : Site k) : 8 ≤ F.w i.1 := SeparableLogisticWarmState.weight F.env _
  have hδ (i : Site k) : envelope F x i (t+1) ≤ delta F i := by
    unfold envelope; split
    · exact div_nonneg (by norm_num) (sq_nonneg _)
    next hi =>
      have hq := hm.cold i (not_or.mp hi).2
      have hh := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 8/7)
      apply hh.trans
      dsimp only [delta]
      rw [mul_one_div,div_le_div_iff₀ (pow_pos (F.wp _) 8) (pow_pos (F.wp _) 2)]
      have h := pow_le_pow_right₀ (show 1 ≤ F.w i.1 by linarith [hw i]) (show 2 ≤ 8 by decide)
      nlinarith only [h,pow_nonneg (F.wp i.1).le 2]
  have hsum := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hδ i)).trans (SeparableLogisticColdSchedule.total F)
  refine ⟨hlow,hr,hsum,?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ.erase a) fun i hi =>
    (show d i ≤ envelope F x i (t+1) by linarith only [hr i (Finset.mem_erase.mp hi).1,hdpos i])
  exact hh.trans (((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _ =>
    envelope_pos F x i (t+1))).trans hsum).trans (by norm_num))

end LongTails.Proofs.SeparableLogisticPhysicalCurvature
