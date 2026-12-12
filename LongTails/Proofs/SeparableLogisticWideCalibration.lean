import LongTails.Proofs.SeparableLogisticLiftedInverse
import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.SeparableLogisticCalibratedOrbit
import LongTails.Proofs.SeparableLogisticWeightedParameters
import LongTails.Proofs.SeparableLogisticFractionalMoment

namespace LongTails.Proofs.SeparableLogisticStrictHalt

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCenteredStep
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticWarmState

variable {k : ℕ}

lemma floor (F : Model k) (x y : Node F) (h : Move F x y)
    (hc : ∀ l,4*(F.B*(1+5*(96*F.b))^l.val)*size F.M l ≤ F.m (l,false)/4)
    (i : Site k) : 1/8 ≤ score F y i := by
  have hmass : mass F y i ≤ F.m i/4 := by
    by_cases hi : i=y.p
    · subst i
      let a := y.p
      let P := potential F.π F.w x.Y
      have hpoint : x.Y a ≤ 2*P a.1*F.w a.1 := by
        dsimp only [P,potential]
        rw [show 2*((∑ i ∈ tail a.1,F.π i.1*x.Y i)/(F.π a.1*F.w a.1))*F.w a.1=
          (2*∑ i ∈ tail a.1,F.π i.1*x.Y i)/F.π a.1 by field_simp [(F.wp _).ne',(F.hp _).ne']]
        rw [le_div_iff₀ (F.hp a.1)]
        simpa only [mul_comm (x.Y a)] using (terminal_cap F.env x.state F.π (fun i => (F.hp i).le) a).1
      have hbig : P a.1 ≤ F.B*(1+5*(96*F.b))^a.1.val := (x.control a.1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show 1 ≤ 1+5*(96*F.b) by linarith [F.hb])
          (Nat.min_le_left _ _)) (by linarith [F.sizeBound]))
      have hma (i : Site k) : F.m (i.1,false)=F.m i := by obtain ⟨l,z⟩ := i; cases z <;> simp [F.pairs]
      have hcap := hc a.1
      rw [hma a] at hcap
      change 4*(F.B*(1+5*(96*F.b))^a.1.val)*F.w a.1 ≤ F.m a/4 at hcap
      apply h.upper.trans
      nlinarith only [hpoint,hcap,mul_le_mul_of_nonneg_right hbig (F.wp a.1).le]
    · have hw : 8 ≤ F.w i.1 := weight F.env _
      have hd := (div_le_one (pow_pos (F.wp _) 8)).mpr (one_le_pow₀ (show 1 ≤ F.w i.1 by linarith))
      linarith only [h.cold i hi,hd,SeparableLogisticHaltRange.mass_room F i,hw]
  have hs : Real.sigmoid (-(score F y i)) ≤ 1/4 := by
    apply le_of_mul_le_mul_left (a := F.m i) _ (F.positive i)
    change mass F y i ≤ F.m i*(1/4); linarith only [hmass]
  have hsig : (1/4:ℝ) ≤ Real.sigmoid (-(1/8:ℝ)) := by
    rw [Real.sigmoid_def,neg_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [Real.exp_one_lt_three,Real.exp_le_exp.mpr (show (1/8:ℝ) ≤ 1 by norm_num)]
  linarith only [Real.sigmoid_le_iff.mp (hs.trans hsig)]

end LongTails.Proofs.SeparableLogisticStrictHalt

namespace LongTails.Proofs.SeparableLogisticWideShooting

open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticEndpointMap
open LongTails.Proofs.SeparableLogisticReplayRange
open LongTails.Proofs.SeparableLogisticForcingWeights

lemma scales {h g : ℝ} (hp : 1 ≤ h) (hg : 0 < g) (hb : (2^20:ℝ)^15 ≤ h^14*g^15) :
    2^20 ≤ h*g ∧ Real.log h ≤ h*g/2048 := by
  have hh : 0 < h := by linarith
  let z := h*g/2^20
  have hz : 0 < z := by dsimp [z]; positivity
  have hpow : h ≤ z^15 := by
    dsimp only [z]; rw [div_pow,mul_pow,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hb hh.le]
  have h1 : 1 ≤ z := by
    by_contra! h
    have hlt := pow_lt_one₀ hz.le h (by decide : 15 ≠ 0)
    linarith only [hlt,hpow,hp]
  have hl := Real.log_le_log hh hpow
  rw [Real.log_pow] at hl
  have hx := Real.log_le_sub_one_of_pos hz
  dsimp only [z] at hx h1 hl
  norm_num1 at hl
  exact ⟨by linarith only [h1],by linarith only [hl,hx,h1]⟩

lemma fits {k T : ℕ} {F : Model k} {B : Batch F} (N : Nominal B T)
    (hp : 2^16 ≤ B.h) (hg : 1 ≤ B.h*B.g) (hl : Real.log B.h ≤ B.h*B.g/2048)
    (ht : (T:ℝ) ≤ B.h^3) (hm : N.M ≤ B.h^3) : E B*K T*L N ≤ 1/2 := by
  have H : 1 ≤ B.h := by linarith
  have hh := B.hh
  have hc : B.h ≤ B.h^3 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ H (n := 2)) hh.le]
  have hi : 1/B.g ≤ B.h := (div_le_iff₀ B.hg).mpr hg
  have hK : K T ≤ 2048*B.h^3 := by dsimp only [K]; linarith only [ht,H,hc]
  have hL : L N ≤ 8*B.h^3 := by dsimp only [L]; nlinarith only [hm,hi,H,hc,show 2/B.g=2*(1/B.g) by ring]
  have hLp : 0 ≤ L N := by dsimp only [L]; positivity [Mpos N,B.hh,B.hg]
  have h := mul_le_mul hK hL hLp (by positivity)
  have HH := mul_le_mul_of_nonneg_left h (Epos B).le
  have hexp : B.h^8 ≤ Real.exp (B.h*B.g/128) := by
    rw [← Real.exp_log hh,← Real.exp_nat_mul]
    rw [Real.exp_log hh]
    apply Real.exp_le_exp.mpr
    nlinarith only [hl,mul_nonneg hh.le B.hg.le]
  have hh' : 2^15*B.h^7 ≤ Real.exp (B.h*B.g/128) := by
    apply le_trans _ hexp
    nlinarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg hh.le 7),pow_nonneg hh.le 7]
  dsimp only [E] at HH ⊢
  have he : 2^15*B.h^7*Real.exp (-(B.h*B.g/128)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact hh'
  nlinarith only [HH,he]

end LongTails.Proofs.SeparableLogisticWideShooting
