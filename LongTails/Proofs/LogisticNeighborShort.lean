import LongTails.Proofs.SeparableLogisticModerateHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon
open LongTails.Proofs.SeparableLogisticModerateHorizon

namespace LongTails.Proofs.LogisticNeighbor

private lemma exp_chord {q Δ C : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hΔ : Δ ≤ C*q) :
    Real.exp Δ ≤ 1-q+q*Real.exp C := by
  have chord := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ C)
    (sub_nonneg.mpr hu) hq (show 1-q+q=1 by ring)
  apply (Real.exp_le_exp.mpr hΔ).trans
  simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_comm q C] using chord

private lemma choose_angle {g b : ℝ} (k : ℕ) (hk : 0 < k) (hg : 0 < g) (hg' : g ≤ 1/8)
    (hb : 1/2 ≤ b) (B : ℝ) (hB : 0 < B) (target : ℝ → ℝ) (cont : Continuous target)
    (range : ∀ s, 0 ≤ target s ∧ target s ≤ B*(g^2+s^2)/2) :
    ∃ s : ℝ, 0 < s ∧ g^2-b*s ≤ 0 ∧ g^2+s^2 ≤ 2*g^2 ∧
      B*(g^2+s^2+k*(g^2-b*s))/2 = target s := by
  let lo := g^2/b
  let hi := (1+2/(k : ℝ))*g^2/b
  let f := fun s : ℝ => B*(g^2+s^2+k*(g^2-b*s))/2
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkb : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hb' : 0 < b := by linarith
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hhi : lo ≤ hi := by
    dsimp only [lo,hi]
    apply div_le_div_of_nonneg_right _ hb'.le
    nlinarith [mul_nonneg (show 0 ≤ 2/(k : ℝ) by positivity) (sq_nonneg g)]
  have hbound : hi ≤ g := by
    dsimp [hi]
    rw [div_le_iff₀ hb']
    have h₂ : 2/(k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk']; linarith
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg g),
      mul_le_mul_of_nonneg_left hg' hg.le,mul_le_mul_of_nonneg_left hb hg.le]
  have helo : b*lo=g^2 := by dsimp [lo]; field_simp
  have hehi : k*(g^2-b*hi) = -2*g^2 := by dsimp [hi]; field_simp; ring
  have hleft : 0 ≤ f lo - target lo := by
    dsimp only [f]; rw [helo,sub_self,mul_zero,add_zero]; exact sub_nonneg.mpr (range lo).2
  have hright : f hi - target hi ≤ 0 := by
    dsimp only [f]; rw [hehi]
    nlinarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hlo.le.trans hhi) hbound 2) hB.le,(range hi).1]
  obtain ⟨s,hsm,hs⟩ := intermediate_value_Icc' hhi
    (show ContinuousOn (fun s => f s - target s) (Set.Icc lo hi) by dsimp [f]; fun_prop)
    (show (0:ℝ) ∈ Set.Icc (f hi-target hi) (f lo-target lo) from ⟨hright,hleft⟩)
  refine ⟨s,hlo.trans_le hsm.1,?_,?_,sub_eq_zero.mp hs⟩
  · linarith [mul_le_mul_of_nonneg_left hsm.1 hb'.le]
  · nlinarith [pow_le_pow_left₀ (hlo.le.trans hsm.1) (hsm.2.trans hbound) 2]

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
    have he := exp_chord (Δ := dz) (C := 1) hlow (hmax.trans hunit) (by simp)
    have hsec : Real.exp dz ≤ 1+2*dz := by
      nlinarith only [he,mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hlow]
    rw [Real.exp_add]
    nlinarith only [mul_le_mul_of_nonneg_left hsec (Real.exp_pos z).le,
      mul_le_mul_of_nonneg_left hmax (Real.exp_pos z).le,
      mul_le_mul_of_nonneg_left hexpq (mul_pos hB hd).le]

private lemma linear_horizon {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g B : ℝ}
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

lemma short_rows {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ)) {g B : ℝ}
    (hg : 0 < g) (hg' : g ≤ 1/8) (hR : 0 < p.R) (hγ : p.R*g=p.γ) (hB : 0 < B)
    (hε : 0 < p.ε) (he : p.ε < Real.log 2) (hnε : (p.n:ℝ)*p.ε ≤ 1/5) (T : ℕ)
    (hbudget : ((p.n:ℝ)*p.ε)*(T:ℝ)*(B*g^2) ≤ 1/4096) :
    ∃ I : Instance p, ∀ j ≤ T,p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  apply linear_horizon hk hn hg hg' hR hγ hB hε he T
  nlinarith only [hnε,hbudget]

lemma short {p : Params} (hp : spec.valid p) {η : ℝ} (hη : 0 < η)
    (hn : (p.n:ℝ)*p.ε ≤ 1/5) (T : ℕ)
    (ht : (T:ℝ)*(η*p.R^2)*p.ε ≤ (p.R/p.γ)^2/4096) :
    ∃ I : Instance p, ∀ t ≤ T, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  obtain ⟨n5,hκ,ep,eu,gp,gR⟩ := hp
  have rp : 0 < p.R := gp.trans_le gR
  have np : 0 < (p.n:ℝ) := by exact_mod_cast p.n.pos
  let g := p.γ/p.R
  let B := η*p.R^2/(p.n:ℝ)
  have hg : 0 < g := div_pos gp rp
  have hb : 0 < B := by dsimp only [B]; positivity
  have inv : (p.R/p.γ)^2 * g^2 = 1 := by dsimp only [g]; field_simp
  have hg8 : g ≤ 1/8 := by
    apply (sq_le_sq₀ hg.le (by norm_num : 0 ≤ (1:ℝ)/8)).mp
    linarith only [inv,mul_le_mul_of_nonneg_right hκ (sq_nonneg g)]
  have hB : B*(p.n:ℝ) = η*p.R^2 := div_mul_cancel₀ _ np.ne'
  have time : (p.n:ℝ)*p.ε*(T:ℝ)*(B*g^2) ≤ 1/4096 := by
    rw [show (p.n:ℝ)*p.ε*(T:ℝ)*(B*g^2) = T*(B*(p.n:ℝ))*p.ε*g^2 by ring, hB]
    linarith only [inv,mul_le_mul_of_nonneg_right ht (sq_nonneg g)]
  have hk : 0 < (p.n:ℕ)-1 := by omega
  have hard := short_rows hk (by omega : (p.n:ℕ)-1+1=(p.n:ℕ)) hg hg8 rp
    (by dsimp [g]; field_simp) hb ep eu hn T time
  rwa [hB, mul_div_cancel_right₀ _ (sq_pos_of_pos rp).ne'] at hard

end LongTails.Proofs.LogisticNeighbor
