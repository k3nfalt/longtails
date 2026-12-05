import LongTails.Proofs.SeparableLogisticCriticalHorizon

open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticCriticalPath
open LongTails.Proofs.SeparableLogisticCriticalHorizon
open LongTails.Proofs.SeparableLogisticComparator
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticCriticalRisk

lemma term_cost {x a : ℝ} (ha : 0 ≤ a) (hx : -a ≤ x) :
    term x ≤ 2*(1+a)*Real.sigmoid (-x) := by
  by_cases h : 0 ≤ x
  · exact (term_le_weight h).trans (by nlinarith only [mul_nonneg ha (Real.sigmoid_nonneg (-x))])
  · have hs := Real.sigmoid_strictMono.monotone (neg_nonneg.mpr (le_of_not_ge h))
    rw [Real.sigmoid_zero] at hs
    have hz : 1+Real.exp (-x) ≤ 2*Real.exp (-x) := by linarith [Real.one_le_exp_iff.mpr (neg_nonneg.mpr (le_of_not_ge h))]
    have hl := Real.log_le_log (by positivity) hz
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp] at hl
    unfold term
    nlinarith only [hl,Real.log_two_lt_d9,hx,hs,mul_le_mul_of_nonneg_left hs ha]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma avg_scale (A : Finset (Fin n)) (f : Fin n → ℝ) (c : ℝ) :
    avg A (fun i => c*f i)=c*avg A f := by simp [avg,← Finset.mul_sum]; ring

omit [NeZero n] in
lemma advance (A : Finset (Fin n)) (x y : Fin n → ℝ) {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (lo : ∀ i ∈ A,-a ≤ y i) (up : ∀ i ∈ A,r ≤ y i-x i) :
    (2*(1+a)+r)*avg A (fun i => term (y i)) ≤ 2*(1+a)*avg A (fun i => term (x i)) := by
  rw [← avg_scale,← avg_scale]
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
  intro i hi
  have h₁ := softplus_tangent (y i) (x i)
  change term (y i)+(y i-x i)*Real.sigmoid (-y i) ≤ term (x i) at h₁
  have h₂ := (mul_le_mul_of_nonneg_right (up i hi) (Real.sigmoid_nonneg (-y i)))
  have h₃ := mul_le_mul_of_nonneg_left (term_cost ha (lo i hi)) hr
  nlinarith only [h₃,mul_le_mul_of_nonneg_left (show term (y i)+r*Real.sigmoid (-y i) ≤ term (x i) by linarith only [h₁,h₂])
    (show 0 ≤ 2*(1+a) by linarith only [ha])]

lemma reaches {β h ε a : ℝ} (he : 0 < ε) (hb : 0 ≤ β) (hb' : β ≤ 1/50)
    (hh : 0 < h) (hL : Real.log (2/ε) ≤ h/100) (ha : 0 ≤ a)
    (hexp : Real.exp (-(h/128)) ≤ a) (haleak : 100*(1+h*β)*a ≤ ε)
    (T : ℕ) (hT : 64*(1+h*β)^2 ≤ T*h*ε) (hTa : (T+1 : ℝ)*a ≤ 1/1000)
    (G : Fin n → Fin n → ℝ) (z : ℕ → Fin n → ℝ) (A : Finset (Fin n))
    (hinit : ∀ i,-β/2 ≤ z 0 i) (hinit' : ∀ i ∉ A,1/16 ≤ z 0 i)
    (hg : ∀ j i,-β ≤ G j i) (hw : ∀ j ∈ A,∀ i ∈ A,1/3 ≤ G j i)
    (hstep : ∀ t i,z (t+1) i=z t i+avg Finset.univ (fun j => probability h z t j*G j i)) :
    ∃ t ≤ T,avg Finset.univ (fun i => term (h*z t i)) ≤ ε := by
  classical
  by_contra! fail
  let S := accum A h z
  let E := accum Aᶜ h z
  let F := fun t => avg A (fun i => term (h*z t i))
  let K := 2*(1+h*β)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hcost : 0 ≤ h*β := mul_nonneg hh.le hb
  have lower := scores_lower G z A β h hg hw hstep
  have strong t (ht : S t+E t ≤ 5/2) (i) (hi : i ∉ A) : 1/128 ≤ z t i := by
    have hl := (lower t i).1
    change z 0 i-β*(S t+E t) ≤ _ at hl
    nlinarith only [hl,hinit' i hi,hb',mul_le_mul_of_nonneg_left ht hb]
  have expo t (ht : S t+E t ≤ 5/2) (i) (hi : i ∉ A) : Real.exp (-(h*z t i)) ≤ a :=
    (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left (strong t ht i hi) hh.le])).trans hexp
  have ghost t (ht : S t+E t ≤ 5/2) : avg Aᶜ (probability h z t) ≤ a :=
    avg_le ha (fun i hi => (sigmoid_neg_le_exp _).trans (expo t ht i (Finset.mem_compl.mp hi)))
  have haε : a ≤ ε/2 := by nlinarith only [haleak,ha,mul_nonneg hcost ha]
  have risk t (ht : S t+E t ≤ 5/2) (ht' : t ≤ T) : ε/2 < F t := by
    have hf := fail t ht'
    rw [← split_avg A] at hf
    have hc : avg Aᶜ (fun i => term (h*z t i)) ≤ a := by
      apply avg_le ha
      intro i hi
      exact (show term (h*z t i) ≤ Real.exp (-(h*z t i)) by
        unfold term; linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-(h*z t i)) by positivity)]).trans
        (expo t ht i (Finset.mem_compl.mp hi))
    linarith only [hf,hc,haε]
  have inv (t : ℕ) (ht : t ≤ T) : E t ≤ t*a ∧ S t ≤ 3/2 := by
    induction t with
    | zero => norm_num [S,E,accum]
    | succ t ih =>
      have ht' : t ≤ T := by omega
      obtain ⟨hE,hS⟩ := ih ht'
      have he₁ : E t ≤ 1/1000 := hE.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show t ≤ T+1 by omega) : (t:ℝ) ≤ T+1) ha).trans hTa)
      have hs : S t+E t ≤ 5/2 := by linarith only [hS,he₁]
      have hsmall : S t ≤ 1/2 := by
        by_contra! hf
        have hend : F t ≤ ε/2 := by
          apply avg_le (by positivity)
          intro i hi
          have hl := (lower t i).2 hi
          change z 0 i+S t/3-β*E t ≤ _ at hl
          have hh' : 1/100 ≤ z t i := by
            nlinarith only [hinit i,hl,hb',hf,mul_le_mul_of_nonneg_left he₁ hb]
          have harg : Real.log (2/ε) ≤ h*z t i := by linarith only [hL,mul_le_mul_of_nonneg_left hh' hh.le]
          have he₃ := Real.exp_le_exp.mpr (neg_le_neg harg)
          rw [Real.exp_neg (Real.log _),Real.exp_log (by positivity),inv_div] at he₃
          unfold term
          linarith only [he₃,Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-(h*z t i)) by positivity)]
        exact (risk t hs ht').not_ge hend
      constructor
      · change accum Aᶜ h z (t+1) ≤ _
        rw [accum_succ,Nat.cast_succ]; linarith only [hE,ghost t hs]
      · change accum A h z (t+1) ≤ _
        rw [accum_succ]
        have hu := avg_le (A := A) (q := probability h z t) (by norm_num : (0:ℝ) ≤ 1) (fun i _ => Real.sigmoid_le_one _)
        linarith only [hsmall,hu]
  have space t (ht : t ≤ T) : S t+E t ≤ 5/2 := by
    obtain ⟨he',hs⟩ := inv t ht
    have he₁ := (mul_le_mul_of_nonneg_right (by exact_mod_cast (show t ≤ T+1 by omega) : (t:ℝ) ≤ T+1) ha).trans hTa
    linarith only [hs,he',he₁]
  have floor' t (ht : t ≤ T) i (hi : i ∈ A) : -(h*β) ≤ h*z t i := by
    have hl := (lower t i).2 hi
    change z 0 i+S t/3-β*E t ≤ _ at hl
    have hs : 0 ≤ S t := Finset.sum_nonneg (fun j _ => avg_nonneg A _ (fun i => Real.sigmoid_nonneg _))
    have he₁ := (inv t ht).1.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show t ≤ T+1 by omega) : (t:ℝ) ≤ T+1) ha).trans hTa)
    have hh' : -β ≤ z t i := by nlinarith only [hinit i,hl,hs,hb,mul_le_mul_of_nonneg_left he₁ hb]
    linarith only [mul_le_mul_of_nonneg_left hh' hh.le]
  have recip (t : ℕ) (ht : t ≤ T) : (t:ℝ)*h/(8*K^2) ≤ 1/F t := by
    induction t with
    | zero =>
      have hf := risk 0 (space 0 (by omega)) (by omega)
      simp only [Nat.cast_zero,zero_mul,zero_div]; exact one_div_nonneg.mpr (by linarith only [hf,he])
    | succ t ih =>
      have ht' : t ≤ T := by omega
      have hs := space t ht'
      have hf := risk t hs ht'
      have hf' := risk (t+1) (space _ ht) ht
      have fp : 0 < F t := by linarith only [hf,he]
      have fp' : 0 < F (t+1) := by linarith only [hf',he]
      let q := probability h z t
      let Q := avg A q
      have hq : ∀ i,0 ≤ q i := fun i => Real.sigmoid_nonneg _
      have hmass : F t ≤ K*Q := by
        rw [← avg_scale]
        apply div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) (by positivity)
        exact fun i hi => term_cost hcost (floor' t ht' i hi)
      have haK : K*a ≤ F t/12 := by dsimp only [K]; nlinarith only [haleak,hf,he]
      have hmargin : F t/(8*K) ≤ Q/3-β*avg Aᶜ q := by
        rw [div_le_iff₀ (by positivity)]
        have hh' := (mul_le_mul_of_nonneg_left (ghost t hs) hb).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hb'] : β ≤ 1) ha)
        nlinarith only [hmass,haK,mul_le_mul_of_nonneg_left hh' hK.le,fp.le]
      let r := h*(F t/(8*K))
      have hr : 0 ≤ r := by dsimp only [r]; positivity
      have hinc (i) (hi : i ∈ A) : r ≤ h*z (t+1) i-h*z t i := by
        rw [hstep,← split_avg A]
        have h₁ := weighted_lower A q (fun j => G j i) (1/3) hq (fun j hj => hw j hj i hi)
        have h₂ := weighted_lower Aᶜ q (fun j => G j i) (-β) hq (fun j _ => hg j i)
        have h₃ : F t/(8*K) ≤ avg A (fun j => q j*G j i)+avg Aᶜ (fun j => q j*G j i) := by linarith only [h₁,h₂,hmargin]
        linarith only [mul_le_mul_of_nonneg_left h₃ hh.le]
      have hdec := advance A (fun i => h*z t i) (fun i => h*z (t+1) i) hcost hr (floor' _ ht) hinc
      change (K+r)*F (t+1) ≤ K*F t at hdec
      have hrK : r*K=h*F t/8 := by dsimp only [r]; field_simp
      have hdiff : 1/F t + h/(8*K^2) ≤ 1/F (t+1) := by
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_left hdec hK.le,
          congrArg (fun x : ℝ => x*F (t+1)) hrK]
      rw [Nat.cast_succ,add_mul,add_div,one_mul]
      linarith only [ih ht',hdiff]
  have hf := risk T (space _ le_rfl) le_rfl
  have fp : 0 < F T := by linarith only [hf,he]
  have hlast := recip T le_rfl
  rw [div_le_div_iff₀ (by positivity) fp] at hlast
  dsimp only [K] at hlast
  have hT' : 0 < (T:ℝ)*h := by
    by_contra! hz
    nlinarith only [hT,mul_nonpos_of_nonpos_of_nonneg hz he.le,hcost,sq_nonneg (h*β)]
  nlinarith only [hlast,hT,mul_lt_mul_of_pos_left hf hT']

end LongTails.Proofs.SeparableLogisticCriticalRisk
