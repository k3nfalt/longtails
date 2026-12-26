import LongTails.Proofs.SeparableLogisticGramInverse
import Mathlib.Analysis.InnerProductSpace.Basic
import LongTails.Proofs.SeparableLogisticControlledSchedule
import LongTails.Proofs.SeparableLogisticFiring
import LongTails.Proofs.SeparableLogisticLiftedInverse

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

noncomputable def envelope (F : Model k) (v : Node F) (i : Site k) :=
  let w := F.w i.1
  if i = v.p then 1/w^4 else 16*w*Real.exp (-v.Y i)

lemma envelope_pos (F : Model k) (v : Node F) (i : Site k) : 0 ≤ envelope F v i := by
  have hw := F.wp i.1
  unfold envelope
  split <;> positivity

lemma cold_bound (F : Model k) (v : Node F) (i : Site k) (hi : i ≠ v.p) :
    (8/7)*mass F v i ≤ envelope F v i ∧ 2*envelope F v i ≤ 1/(F.w i.1)^4 := by
  let w := F.w i.1
  have hp : 0 < w := F.wp _
  have hw : 8 ≤ w := weight F.env _
  have h := cold_tail (a := F.b^2/4096) (by positivity [F.hb]) hw (F.env.scale i.1)
  have he := Real.exp_le_exp.mpr (neg_le_neg (v.state.warm i hi))
  have hb : 8*w*Real.exp (-v.Y i) ≤ 1/w^8 :=
    (mul_le_mul_of_nonneg_left he (by positivity)).trans h
  have hs := SeparableLogisticFiring.sigmoid_neg_le_exp (offset (F.m i) w+v.Y i)
  have hq := mul_le_mul_of_nonneg_left hs (F.positive i).le
  rw [cold_exp (F.positive i) hp] at hq
  change mass F v i ≤ 8*w*Real.exp (-v.Y i) at hq
  rw [envelope,ite_eq_right hi]
  constructor
  · linarith only [hq,mul_pos hp (Real.exp_pos (-v.Y i))]
  · refine le_trans (show 2*(16*w*Real.exp (-v.Y i)) ≤ 4*(1/w^8) by linarith only [hb]) ?_
    change 4*(1/w^8) ≤ 1/w^4
    field_simp
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hw 4]

lemma cap (F : Model k) (v : Node F) (i : Site k) :
    envelope F v i ≤ 1/(F.w i.1)^4 := by
  by_cases h : i = v.p
  · rw [envelope,ite_eq_left h]
  linarith only [(cold_bound F v i h).2,envelope_pos F v i]

lemma decay (F : Model k) {u v : Node F} (hm : Move F u v) (i : Site k) (hi : i ≠ v.p) :
    (F.w i.1+1)*envelope F v i ≤ F.w i.1*envelope F u i := by
  let w := F.w i.1
  have hw : 8 ≤ w := weight F.env _
  have hp : 0 < w := F.wp _
  by_cases h : i = u.p
  · rw [show envelope F u i = 1/(F.w i.1)^4 by rw [envelope,ite_eq_left h]]
    nlinarith only [mul_le_mul_of_nonneg_left (cold_bound F v i hi).2 hp.le,
      mul_le_mul_of_nonneg_right hw (envelope_pos F v i),envelope_pos F v i]
  have hd : 1/w ≤ drift F.env i := by
    change 1/w ≤ F.b^2*F.M^2/(16*w)
    have hM : 0 < F.M := by linarith only [F.hM]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right F.floor hM.le,F.hM]
  have he : 1/w+1 ≤ Real.exp (-u.Y i - (-v.Y i)) :=
    (add_le_add_left (show 1/w ≤ -u.Y i - (-v.Y i) by linarith only [hm.drift i hi h,hd]) 1).trans
      (Real.add_one_le_exp _)
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at he
  have hh := mul_le_mul_of_nonneg_left he hp.le
  rw [← mul_assoc,mul_add,mul_one_div_cancel hp.ne',mul_one,add_comm 1] at hh
  rw [envelope,ite_eq_right hi,envelope,ite_eq_right h]
  nlinarith only [mul_le_mul_of_nonneg_left hh hp.le]

noncomputable def delta (F : Model k) (i : Site k) := 32/(F.w i.1)^2

lemma total (F : Model k) : (∑ i,delta F i) ≤ 1/100 := by
  let l := Fin.last k
  have h := inv_sum l Finset.univ (fun j _ => Fin.le_last _) (by linarith [F.hM] : 0 < F.M)
  have hs : size F.M l=F.M := by simp [l,size]
  rw [hs] at h
  have hM : 1024 ≤ F.M := by
    have hh' := mul_le_mul (show F.b ≤ 1 by linarith [F.small]) (show F.b ≤ 1 by linarith [F.small]) F.hb.le zero_le_one
    nlinarith only [F.floor,mul_le_mul_of_nonneg_right hh' (by linarith [F.hM] : 0 ≤ F.M)]
  have hδ : (∑ i,delta F i)=32*(∑ i : Site k,1/(F.w i.1)^2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp only [delta]; ring
  rw [hδ]
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤32)
  apply hh.trans
  rw [mul_div_assoc',div_le_iff₀ (pow_pos (by linarith [F.hM]) 2)]
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1024) hM 2]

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
    16 ≤ d a ∧ (∀ i ≠ a,(8/7)*d i ≤ envelope F (x (t+1)) i) ∧
      (∑ i,envelope F (x (t+1)) i) ≤ 1/100 := by
  let v := x (t+1)
  let a := v.p
  let d := curvature (rowVec F) F.m y
  have he (i : Site k) : d i=mass F v i*(1-mass F v i/F.m i) := by
    dsimp only [d,curvature,SeparableLogisticSecants.slope]; rw [hy i]
    have hh : mass F v i/F.m i=Real.sigmoid (-(score F v i)) := by dsimp only [mass,score]; field_simp [(F.positive i).ne']
    rw [hh]; dsimp only [mass,score,v]; ring
  have hmpos (i : Site k) : 0 < mass F v i := mul_pos (F.positive i) (Real.sigmoid_pos _)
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
  have hr (i : Site k) (hi : i ≠ a) : (8/7)*d i ≤ envelope F (x (t+1)) i := by
    refine le_trans ?_ (cold_bound F v i hi).1
    rw [he]
    have hq := div_nonneg (hmpos i).le (F.positive i).le
    nlinarith only [mul_nonneg (hmpos i).le hq]
  have hδ (i : Site k) : envelope F v i ≤ delta F i := by
    refine (cap F v i).trans ?_
    have hw : 8 ≤ F.w i.1 := SeparableLogisticWarmState.weight F.env _
    dsimp only [delta]
    have hp := F.wp i.1
    field_simp
    nlinarith only [hw,sq_nonneg (F.w i.1-1)]
  have hsum := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hδ i)).trans (SeparableLogisticColdSchedule.total F)
  exact ⟨hlow,hr,hsum⟩

end LongTails.Proofs.SeparableLogisticPhysicalCurvature
