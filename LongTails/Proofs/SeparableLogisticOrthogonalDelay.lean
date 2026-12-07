import LongTails.Proofs.SeparableLogisticModerateHorizon
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticActiveData

namespace LongTails.Proofs.SeparableLogisticOrthogonalDelay

lemma increment {x s : ℝ} (sp : 0≤s) (atLeast : s/2≤x) :
    Real.exp (x+s*Real.sigmoid (-x))≤Real.exp x+8*s := by
  let q:=Real.sigmoid (-x)
  have qp : 0≤q := Real.sigmoid_nonneg _
  have e := Real.add_one_le_exp x
  have xp := Real.exp_pos x
  have qo : Real.exp x*q≤1 := by
    have h := mul_le_mul_of_nonneg_left (SeparableLogisticFiring.sigmoid_neg_le_exp x) xp.le
    simpa only [q,Real.exp_neg,mul_inv_cancel₀ xp.ne'] using h
  have low : 0≤s*q/2 := by positivity
  have lim : s*q/2≤1 := by nlinarith only [qo,mul_le_mul_of_nonneg_right (show s/2≤Real.exp x by linarith only [e,atLeast]) qp]
  have convex := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (2:ℝ))
    (sub_nonneg.mpr lim) low (show 1-s*q/2+s*q/2=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at convex
  rw [show s*q/2*2=s*q by ring] at convex
  have e2 : Real.exp 2≤9 := by
    have eq:=Real.exp_nat_mul (1:ℝ) 2
    norm_num only [Nat.cast_ofNat,mul_one] at eq
    rw [eq];exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 2).trans_eq (by norm_num)
  have bound : Real.exp (s*q)≤1+8*(s*q) := by
    nlinarith only [convex,mul_le_mul_of_nonneg_left e2 low,mul_nonneg sp qp]
  change Real.exp (x+s*q)≤_
  rw [Real.exp_add]
  nlinarith only [mul_le_mul_of_nonneg_left bound xp.le,mul_le_mul_of_nonneg_left qo sp]

lemma orthogonalPair {p : Params} {k : ℕ} {g b B : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hgb : g ≤ b) (hunit : g^2+b^2=1)
    (hB : 0 < B) (hε : 0 < p.ε)
    (T : ℕ) (hT : ((p.n : ℝ)*p.ε)*(1+Real.exp (B*g^2)+16*B*g^2*T) < 1) :
    hardPair p k T g B := by
  let s := g^2/b
  have hs : 0 < s := by dsimp [s]; positivity
  have hsg : s ≤ g := by
    dsimp only [s]; rw [div_le_iff₀ hb]; nlinarith [mul_le_mul_of_nonneg_left hgb hg.le]
  have hc : g^2-b*s=0 := by dsimp only [s]; field_simp; ring
  let d := g^2+s^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 2*g^2 := by dsimp only [d]; nlinarith [pow_le_pow_left₀ hs.le hsg 2]
  refine ⟨b,s,hb,hs,hsg.trans hgb,hunit,hc.le,?_⟩
  unfold rareFails
  dsimp only
  rw [hc]; simp only [mul_zero,zero_add,add_zero,zero_mul]
  let A := B*k/2
  let Z := B*d/2
  let q := coeff B A Z 0 d k
  let f := fun t => Z+d*(q t).2
  have hBd := mul_le_mul_of_nonneg_left hd' hB.le
  have next (t : ℕ) : f (t+1)=f t+B*d*Real.sigmoid (-(f t)) := by
    dsimp only [f,q,coeff];simp only [zero_mul,add_zero];ring
  have start : f 0=B*d/2 := by dsimp only [f,q,coeff,Z];ring
  have up (t : ℕ) : B*d/2≤f t := by
    induction t with
    | zero => exact start.ge
    | succ j ih => rw [next];linarith only [ih,mul_nonneg (mul_nonneg hB.le hd.le) (Real.sigmoid_nonneg (-(f j)))]
  have hcost (t : ℕ) : Real.exp (f t)≤Real.exp (B*g^2)+16*B*g^2*t := by
    induction t with
    | zero => rw [start,Nat.cast_zero,mul_zero,add_zero];exact Real.exp_le_exp.mpr (by linarith only [hBd])
    | succ j ih =>
      rw [next,Nat.cast_succ]
      linarith only [ih,increment (mul_nonneg hB.le hd.le) (up j),hBd]
  intro t ht
  change _ < Real.log (1+Real.exp (-(f t)))
  apply SeparableLogisticModerateHorizon.risk_of_exp (hcost t) (by positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by
    linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le : (t:ℝ)≤T)
      (by positivity : 0≤16*B*g^2)]) (by positivity)) hT

lemma three {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g b B : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hgb : g ≤ b) (hunit : g^2+b^2=1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (T : ℕ) (hT : ((p.n : ℝ)*p.ε)*(1+Real.exp (B*g^2)+16*B*g^2*T) < 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  exact realizePair hk hn hg hR hγ he (orthogonalPair hg hb hgb hunit hB hε T hT)

end LongTails.Proofs.SeparableLogisticOrthogonalDelay
