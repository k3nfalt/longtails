import LongTails.Proofs.SeparableLogisticTwoTypeHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticActiveData

namespace LongTails.Proofs.SeparableLogisticModerateHorizon

lemma risk_of_exp {x K w : ℝ} (hx : Real.exp x ≤ K) (hw : 0 ≤ w) (hk : w*(1+K)<1) :
    w < Real.log (1+Real.exp (-x)) := by
  apply lt_of_lt_of_le _ (sigmoid_le_loss x)
  rw [Real.sigmoid,neg_neg,← one_div,lt_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hx hw]


lemma small {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g b B : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hgb : g ≤ b) (hunit : g^2+b^2=1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (T : ℕ) (hT : ((p.n : ℝ)*p.ε)*(2+T*Real.exp (2*B*g^2)) < 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let s := g^2/b
  have hs : 0 < s := by dsimp [s]; positivity
  have hsg : s ≤ g := by
    dsimp only [s]; rw [div_le_iff₀ hb]; nlinarith [mul_le_mul_of_nonneg_left hgb hg.le]
  have hc : g^2-b*s=0 := by dsimp only [s]; field_simp; ring
  let d := g^2+s^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 2*g^2 := by dsimp only [d]; nlinarith [pow_le_pow_left₀ hs.le hsg 2]
  apply of_term hk hn hg hb hs (hsg.trans hgb) hunit hR hγ he T
  dsimp only
  rw [hc]; simp only [mul_zero,zero_add,add_zero,zero_mul]
  let A := B*k/2
  let Z := B*d/2
  let q := coeff B A Z 0 d k
  let f := fun t => Z+d*(q t).2
  have hcost (t : ℕ) : Real.exp (f t) ≤ (t+1 : ℝ)*Real.exp (2*B*g^2) := by
    have hBd := mul_le_mul_of_nonneg_left hd' hB.le
    induction t with
    | zero =>
      change Real.exp (Z+d*0) ≤ _
      simp only [mul_zero,add_zero,Nat.cast_zero,zero_add,one_mul]
      apply Real.exp_le_exp.mpr
      dsimp only [Z]; nlinarith [mul_pos hB hd]
    | succ t ih =>
      have hs' : f (t+1)=f t+B*d*Real.sigmoid (-(f t)) := by
        dsimp only [f,q,coeff]; simp only [zero_mul,add_zero]; ring
      rw [hs',Nat.cast_succ]
      have hinc := exp_increment (x := f t) (b := B*d*Real.sigmoid (-(f t)))
        (X := B*d) (mul_nonneg hB.le hd.le) le_rfl
      linarith [Real.exp_le_exp.mpr (by linarith : B*d ≤ 2*B*g^2)]
  intro t ht
  change _ < Real.log (1+Real.exp (-(f t)))
  apply risk_of_exp (hcost t) (by positivity)
  have ht' : (t : ℝ)+1 ≤ T := by exact_mod_cast ht
  have hw := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht' (Real.exp_pos (2*B*g^2)).le)
    (show 0 ≤ (p.n : ℝ)*p.ε by positivity)
  nlinarith only [hw,hT,show 0 ≤ (p.n : ℝ)*p.ε by positivity]

lemma tuned {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g b B : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/8) (hb : 1/2 ≤ b) (hunit : g^2+b^2=1)
    (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B) (hX : 1 ≤ B*g^2)
    (hε : 0 < p.ε) (he : p.ε < Real.log 2) (T : ℕ)
    (hghost : T*(B*k*Real.exp (-(B*k/8))) ≤ 1)
    (hroom : Real.log (1+T*(Real.exp 6-1)) ≤ B*k/8)
    (hT : ((p.n : ℝ)*p.ε)*(1+B*g^2*(1+T*(Real.exp 6-1))) < 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let X := B*g^2
  obtain ⟨s,hs,hc,hd',hZ⟩ := tune k hk hg hg' hb B hB hX
  let c := g^2-b*s
  let d := g^2+s^2
  let A := B*(k+c)/2
  have hd : 0 < d := by dsimp [d]; positivity
  change d ≤ 2*g^2 at hd'
  change c ≤ 0 at hc
  have hsg : s ≤ g := by dsimp only [d] at hd'; nlinarith
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hβ : B*(d+k*c)/2=Real.log X := hZ
  have hcd : -c ≤ d := by
    have hx := Real.log_nonneg hX
    change 0 ≤ Real.log X at hx
    have hz : 0 ≤ d+k*c := by
      by_contra! h
      nlinarith [mul_neg_of_pos_of_neg hB h]
    nlinarith [mul_le_mul_of_nonpos_right hk' hc]
  have hdu : d ≤ 1/2 := by nlinarith [pow_le_pow_left₀ hg.le hg' 2]
  have hA : B*k/8 ≤ A/2 := by
    dsimp only [A]
    nlinarith [mul_le_mul_of_nonneg_left (show -((k : ℝ)/2) ≤ c by linarith) hB.le]
  have hZ' : B*(k*c+d)/2=Real.log X := by rwa [add_comm]
  let q := coeff B A (Real.log X) c d k
  have hslow := slow_path (X := X) (A := A) (c := c) (d := d) k T hB hk' hX hd
    (by dsimp only [X]; nlinarith [mul_le_mul_of_nonneg_left hd' hB.le])
    hc hcd (by linarith) (fun t => (q t).1) (fun t => (q t).2) rfl rfl
    (fun t => rfl) (fun t => rfl) (by
      apply le_trans _ hghost
      gcongr
      ) (hroom.trans hA)
  apply of_term hk hn hg (by linarith : 0 < b) hs (by linarith : s ≤ b) hunit hR hγ he T
  dsimp only
  change ∀ t < T, _ < Real.log (1+Real.exp (-(B*(k*c+d)/2+c*(coeff B A (B*(k*c+d)/2) c d k t).1+
    d*(coeff B A (B*(k*c+d)/2) c d k t).2)))
  rw [hZ']
  intro t ht
  apply risk_of_exp (hslow t ht.le) (by positivity)
  have hC : 0 ≤ Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have htt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.le : (t : ℝ) ≤ T) hC
  change (p.n : ℝ)*p.ε*(1+X*(1+T*(Real.exp 6-1))) < 1 at hT
  apply lt_of_le_of_lt _ hT
  gcongr

end LongTails.Proofs.SeparableLogisticModerateHorizon
