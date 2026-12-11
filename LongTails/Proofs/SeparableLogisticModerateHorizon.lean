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

private lemma score_step {B k c d y z : ℝ} (hB : 0 < B) (hk : 1 ≤ k)
    (hc : c ≤ 0) (hd : 0 < d) (hsmall : d ≤ 1/32) (hangle : 0 ≤ k*c+d)
    (hy : z ≤ y) (hcap : B*d ≤ Real.exp z) :
    let p := Real.sigmoid (-y)
    let q := Real.sigmoid (-z)
    let dy := B*(k*p+c*q)
    let dz := B*(k*c*p+d*q)
    0 ≤ dz ∧ z+dz ≤ y+dy ∧ Real.exp (z+dz) ≤ Real.exp z+2*B*d := by
  dsimp only
  let p := Real.sigmoid (-y)
  let q := Real.sigmoid (-z)
  let dz := B*(k*c*p+d*q)
  have hp : 0 ≤ p := (Real.sigmoid_pos _).le
  have hq : 0 ≤ q := (Real.sigmoid_pos _).le
  have hpq : p ≤ q := Real.sigmoid_monotone (neg_le_neg hy)
  have hkc : k*c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
  have hcd : -c ≤ d := by nlinarith only [hangle,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk) hc]
  have hlow : 0 ≤ dz := by
    apply mul_nonneg hB.le
    nlinarith only [mul_le_mul_of_nonpos_left hpq hkc,mul_nonneg hangle hq]
  have hmax : dz ≤ B*d*q := by
    dsimp only [dz]; nlinarith only [mul_nonpos_of_nonneg_of_nonpos hB.le (mul_nonpos_of_nonpos_of_nonneg hkc hp)]
  have hexpq : Real.exp z*q ≤ 1 := by
    simp only [q,Real.sigmoid,neg_neg]; rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have hunit : B*d*q ≤ 1 := (mul_le_mul_of_nonneg_right hcap hq).trans hexpq
  refine ⟨hlow,?_,?_⟩
  · change z+dz ≤ y+B*(k*p+c*q)
    have hdrop := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcd hq) hB.le
    by_cases hgap : z+2 ≤ y
    · nlinarith only [hgap,hmax,hunit,hdrop,mul_nonneg hB.le (mul_nonneg (by linarith : 0 ≤ k) hp)]
    have hratio : q ≤ 9*p := by
      have hex := Real.exp_le_exp.mpr (le_of_lt (lt_of_not_ge hgap))
      rw [Real.exp_add] at hex
      have h2 : Real.exp 2 ≤ 9 := by
        rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
        nlinarith [mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]
      simp only [p,q,Real.sigmoid,neg_neg]
      rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hex,mul_le_mul_of_nonneg_left h2 (Real.exp_pos z).le]
    have hnet : 2*d*q ≤ k*p := by
      nlinarith only [hp,hratio,mul_le_mul_of_nonneg_right hsmall hq,
        mul_le_mul_of_nonneg_right hk hp]
    nlinarith only [hy,hmax,hdrop,mul_le_mul_of_nonneg_left hnet hB.le]
  · change Real.exp (z+dz) ≤ _
    have he := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (1:ℝ))
      (sub_nonneg.mpr (hmax.trans hunit)) hlow (show 1-dz+dz=1 by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at he
    have hsec : Real.exp dz ≤ 1+2*dz := by
      nlinarith only [he,mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hlow]
    rw [Real.exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left hsec (Real.exp_pos z).le,
      mul_le_mul_of_nonneg_left hmax (Real.exp_pos z).le,
      mul_le_mul_of_nonneg_left hexpq (mul_pos hB hd).le]

lemma linear_horizon {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g B : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/8) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B)
    (hε : 0 < p.ε) (he : p.ε < Real.log 2) (T : ℕ)
    (hbudget : (p.n:ℝ)*p.ε*(2+4*(T:ℝ)*(B*g^2)) < 1) :
    ∃ I : Instance p, ∀ j ≤ T,p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  let b := Real.sqrt (1-g^2)
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  have hunit : b^2=1-g^2 := Real.sq_sqrt (by nlinarith)
  have hb : 1/2 ≤ b := by nlinarith [show 0 ≤ b from Real.sqrt_nonneg _]
  let target := fun s : ℝ => Real.log (max 1 (B*(g^2+s^2)))
  have hm (s : ℝ) : 0 < max 1 (B*(g^2+s^2)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨s,hs,hc,hsize,hfirst⟩ := choose_angle k hk hg hg' hb B hB target
    (Continuous.log (by fun_prop) (fun s => (hm s).ne')) (by
      intro s
      refine ⟨Real.log_nonneg (le_max_left _ _),?_⟩
      dsimp [target]
      rcases le_total (B*(g^2+s^2)) 1 with h|h
      · rw [max_eq_left h,Real.log_one]; positivity
      · rw [max_eq_right h]
        have hpos : 0 < B*(g^2+s^2) := by positivity
        have hl := Real.log_le_sub_one_of_pos (half_pos hpos)
        rw [Real.log_div hpos.ne' (by norm_num : (2:ℝ)≠0)] at hl
        linarith [Real.log_two_lt_d9])
  let c := g^2-b*s
  let d := g^2+s^2
  let A := B*(k+c)/2
  let Z := B*(k*c+d)/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 1/32 := by linarith only [hsize,hsq]
  have heZ : Real.exp Z = max 1 (B*d) := by
    dsimp only [Z,c,d]; rw [add_comm ((k:ℝ)*_),hfirst]; exact Real.exp_log (hm s)
  have hangle : 0 ≤ (k:ℝ)*c+d := by
    have hz : 0 ≤ Z := Real.one_le_exp_iff.mp (heZ.symm ▸ le_max_left _ _)
    dsimp only [Z] at hz
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ B*((k:ℝ)*c+d)) hB
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let q := coeff B A Z c d k
  let y := fun t => A+(q t).1+c*(q t).2
  let z := fun t => Z+c*(q t).1+d*(q t).2
  have track (t : ℕ) : Z ≤ z t ∧ z t ≤ y t ∧ Real.exp (z t) ≤ 1+(2*(t:ℝ)+1)*B*d := by
    induction t with
    | zero =>
      simp only [y,z,q,coeff,mul_zero,add_zero,Nat.cast_zero,zero_add,one_mul,le_refl,true_and]
      refine ⟨?_,heZ.trans_le (max_le (by nlinarith only [mul_pos hB hd]) (by linarith))⟩
      apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
      apply mul_le_mul_of_nonneg_left _ hB.le
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hk') hc,hd',hk']
    | succ t ih =>
      have cap := (le_max_right 1 (B*d)).trans (heZ.symm.le.trans (Real.exp_le_exp.mpr ih.1))
      have step := score_step hB hk' hc hd hd' hangle ih.2.1 cap
      have hy : y (t+1)=y t+B*(k*Real.sigmoid (-(y t))+c*Real.sigmoid (-(z t))) := by
        dsimp only [y,z,q,coeff]; ring
      have hz : z (t+1)=z t+B*(k*c*Real.sigmoid (-(y t))+d*Real.sigmoid (-(z t))) := by
        dsimp only [y,z,q,coeff]; ring
      rw [hy,hz,Nat.cast_succ]
      exact ⟨by linarith only [ih.1,step.1],step.2.1,by linarith only [ih.2.2,step.2.2]⟩
  apply of_term (b := b) hk hn hg (by linarith) hs (by nlinarith only [hsize,hsq,hb,hs,sq_nonneg (s-1/2)])
    (by linarith only [hunit]) hR hγ he T
  change ∀ t < T, (p.n:ℝ)*p.ε < Real.log (1+Real.exp (-(z t)))
  intro t ht
  apply risk_of_exp (track t).2.2 (by positivity)
  have ht' : (t:ℝ)+1 ≤ T := by exact_mod_cast ht
  have hpos : 0 ≤ (p.n:ℝ)*p.ε*B := by positivity
  have htd := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 2*(t:ℝ)+1 by positivity)
  have htime := mul_le_mul_of_nonneg_right ht' (sq_nonneg g)
  change d ≤ 2*g^2 at hsize
  nlinarith only [hbudget,mul_le_mul_of_nonneg_left htd hpos,
    mul_le_mul_of_nonneg_left htime hpos,mul_nonneg hpos (sq_nonneg g)]

end LongTails.Proofs.SeparableLogisticModerateHorizon
