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

namespace LongTails.Proofs.SeparableLogisticFractionalLevels

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticSampleCounts

set_option exponentiation.threshold 6000

lemma small_scale {H h g : ℝ} (hH : 1 ≤ H) (hh : H ≤ h) (hg : 0 < g)
    (hbig : (2^4096:ℝ)^14 ≤ H^14*g^15) : (2^20:ℝ)^15 ≤ h^14*g^15 := by
  have h₁ : (2^20:ℝ)^15 ≤ (2^4096:ℝ)^14 := by
    rw [← pow_mul,← pow_mul]; apply pow_le_pow_right₀ (by norm_num); decide
  exact h₁.trans (hbig.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hh 14) (by positivity)))

lemma level {h H g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hH : 1 ≤ H) (hh : H ≤ h)
    (hbig : (2^4096:ℝ)^14 ≤ H^14*g^15) :
    ∃ k : ℕ,∃ M : ℝ,(k:ℝ) ≤ Real.log H ∧ 1/g ≤ ((7:ℝ)^k)^16 ∧
      size M (0 : Fin (k+1))=h*g/2^40 ∧ 2^4000*h/H ≤ M ∧ M ≤ 2^4003*h/H := by
  have hHp : 0 < H := by linarith
  have hp : 0 < h := hHp.trans_le hh
  let X := H*g/2^4040
  have hbig' : (2^4096:ℝ)^14 ≤ (H*g)^14 := by
    apply hbig.trans
    rw [mul_pow,pow_succ g 14]
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hg' (pow_nonneg hg.le 14)) (by positivity)
  have hbase : 2^4096 ≤ H*g := by
    by_contra! h
    exact (not_lt_of_ge hbig') (pow_lt_pow_left₀ h (by positivity) (by decide))
  have hX : 1 ≤ X := by
    dsimp only [X]; rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 4040≤4096)).trans hbase
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hX (by norm_num : (1:ℝ)<8)
  let M := h*g/(2^40*8^k)
  have h8 : (0:ℝ)<8^k := by positivity
  have hlog := Real.log_le_log h8 (hk.trans (show X ≤ H by
    dsimp only [X]; nlinarith only [mul_le_mul_of_nonneg_left hg' hHp.le,hHp.le]))
  rw [Real.log_pow] at hlog
  have hlog8 : 1 ≤ Real.log 8 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
  have hd : 1/g ≤ ((7:ℝ)^k)^16 := by
    have hv : H*g ≤ (8:ℝ)^k*2^4043 := by
      dsimp only [X] at hk'; rw [pow_succ (8:ℝ) k,div_lt_iff₀ (by positivity)] at hk'
      convert hk'.le using 1; ring
    have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hHp hg).le hv 14) hg.le
    have he : (H*g)^14*g=H^14*g^15 := by ring
    rw [he,mul_pow] at h₁
    have h₂ : (2^4043:ℝ)^14 ≤ (2^4096:ℝ)^14 := pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by decide : 4043≤4096)) 14
    have h₃ : 1 ≤ ((8:ℝ)^k)^14*g := by
      apply le_of_mul_le_mul_right (a := (2^4043:ℝ)^14) _ (by positivity)
      simpa only [one_mul,mul_right_comm _ g] using h₂.trans (hbig.trans h₁)
    have h₄ : ((8:ℝ)^k)^14 ≤ ((7:ℝ)^k)^16 := by
      rw [pow_right_comm,pow_right_comm (7:ℝ)]; exact pow_le_pow_left₀ (by positivity) (by norm_num) k
    rw [div_le_iff₀ hg]; exact h₃.trans (mul_le_mul_of_nonneg_right h₄ hg.le)
  refine ⟨k,M,by nlinarith only [hlog,mul_le_mul_of_nonneg_left hlog8 (Nat.cast_nonneg k)],hd,?_,?_,?_⟩
  · dsimp [M,size]; field_simp
  · dsimp only [M]; rw [div_le_div_iff₀ hHp (by positivity)]
    dsimp only [X] at hk
    nlinarith only [mul_le_mul_of_nonneg_right hk hp.le]
  · dsimp only [M]; rw [div_le_div_iff₀ (by positivity) hHp]
    dsimp only [X] at hk'
    rw [pow_succ (8:ℝ) k] at hk'
    nlinarith only [mul_le_mul_of_nonneg_right hk'.le hp.le]

end LongTails.Proofs.SeparableLogisticFractionalLevels

namespace LongTails.Proofs.SeparableLogisticFractionalRoom

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticSampleCounts

set_option exponentiation.threshold 2000

lemma regularity {k : ℕ} {H g : ℝ} (hk : (k:ℝ) ≤ Real.log H) (hg : 0 < g)
    (hr : 2^800*g^2*(1+Real.log H)^3 ≤ 1) :
    g ≤ 1/4096 ∧ 80*((k:ℝ)+1)*(4*g^2) ≤ 1 ∧
      40*(4*((2*k+1:ℕ):ℝ)/((1/(20*((k:ℝ)+1)))^2*(1/2^768)/8))*(4*g^2) ≤ 1 := by
  let l := (k:ℝ)+1
  have hl : 1 ≤ l := by dsimp only [l]; linarith [Nat.cast_nonneg k (α := ℝ)]
  have hp : 0 < l := by linarith
  have hl' : l ≤ 1+Real.log H := by dsimp only [l]; linarith
  have H := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hl' 3) (show 0 ≤ 2^800*g^2 by positivity)).trans hr
  have h₃ := one_le_pow₀ hl (n := 3)
  have ha := mul_le_mul_of_nonneg_left h₃ (sq_nonneg g)
  have hb := mul_le_mul_of_nonneg_left (show l ≤ l^3 by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 2)) hp.le]) (sq_nonneg g)
  have hnon := mul_nonneg (sq_nonneg g) (pow_nonneg hp.le 3)
  refine ⟨by nlinarith only [ha,H,sq_nonneg (g-1/4096),hg.le],?_,?_⟩
  · change 80*l*(4*g^2) ≤ 1; nlinarith only [H,hb,hnon]
  · push_cast
    change 40*(4*(2*(k:ℝ)+1)/((1/(20*l))^2*(1/2^768)/8))*(4*g^2) ≤ 1
    have he : 40*(4*(2*(k:ℝ)+1)/((1/(20*l))^2*(1/2^768)/8))*(4*g^2)=
        (2^768*2048000)*(2*(k:ℝ)+1)*l^2*g^2 := by field_simp; ring
    rw [he]
    have hd : 2*(k:ℝ)+1 ≤ 2*l := by dsimp only [l]; linarith
    nlinarith only [H,mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg l) (sq_nonneg g)),hnon]

end LongTails.Proofs.SeparableLogisticFractionalRoom
