import LongTails.Proofs.PowerMarginErosionPass
import LongTails.Proofs.PowerMarginErosionEnd

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

namespace Field
variable [Fintype ι] {R : Field ι E} {L α m s z u p C : ℝ}

lemma Valid.gate (hr : R.Valid L α m s z) (hα : 0 ≤ α)
    (hp : p ∈ Set.Icc (0:ℝ) (1/16)) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hC : 0 ≤ C)
    (ih : ∀ v, ‖v‖ = 1 → ∀ y, (R.condition α v y).Price α p u (C*exp (u/64)))
    (hd : ∀ i ∈ R.I, (∫ x in R.bad i, R.g α p x ∂stdGaussian E) <
      (∫ x, R.g α p x ∂stdGaussian E)/100)
    {i : ι} (hi : i ∈ R.I) (hc : R.c i < ‖R.a i‖/16) :
    R.Price α p u C := by
  have hg := R.light_g hp.1 α hr.meas
  have hv := hd i hi
  by_cases ha : R.a i = 0
  · rw [ha,norm_zero,zero_div] at hc
    have he : R.bad i = Set.univ := by ext; simp [bad,ha,hc]
    rw [he,setIntegral_univ] at hv
    linarith only [hv,integral_nonneg (μ:=stdGaussian E) (f:=R.g α p) hg.pos]
  let v := ‖R.a i‖⁻¹ • R.a i
  have h₁ : ‖v‖ = 1 := norm_smul_inv_norm ha
  have h₂ : tail v ⊆ R.bad i := by
    intro x hx
    change 1/16 < ⟪v,x⟫ at hx
    unfold v at hx
    rw [real_inner_smul_left,lt_inv_mul_iff₀ (norm_pos_iff.mpr ha)] at hx
    exact show R.c i < ⟪R.a i,x⟫ by linarith
  apply hr.thin hα hp.1 hu hC h₁ (ih v h₁)
  exact le_trans (setIntegral_mono_set hg.integrable.integrableOn
    (ae_of_all _ hg.pos) (Filter.Eventually.of_forall h₂)) hv.le

variable [DecidableEq ι]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma drop_bill (R : Field ι E) {i : ι} (hi : i ∈ R.I) :
    (R.drop i).bill m s u p = R.bill m s u p + p := by
  have he : ((R.I.erase i).card:ℝ)+1 = R.I.card := by exact_mod_cast card_erase_add_one hi
  simp only [bill,drop]
  rw [eq_sub_iff_add_eq.mpr he]
  ring

lemma Valid.recur (hr : R.Valid L α m s z) (hL : 1 ≤ L)
    (hn : Fintype.card ι ≤ exp L) (hs : 0 ≤ s)
    (hα : α ∈ Set.Icc (exp (-L)) ((2:ℝ)^(-24:ℤ)))
    (hp : p ∈ Set.Icc (0:ℝ) (1/16)) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hu' : L*u = 1) (hm : 8008*L*p ≤ u/64)
    {h : ℝ} (hh : h ∈ Set.Icc (0:ℝ) (1/32)) (hd : h*finrank ℝ E ≤ α)
    (n j : ℕ) (hj : (Fintype.card ι:ℝ) ≤ s+j) (hz : 4*α*(L+5) ≤ z+n*h) :
    R.Price α p u (exp (R.bill m s u p + n*(2^24*α))) := by
  suffices ∀ (k : ℕ) (R : Field ι E) (s z : ℝ) (n j : ℕ), n+j+R.I.card < k →
      R.Valid L α m s z → 0 ≤ s → (Fintype.card ι:ℝ) ≤ s+j → 4*α*(L+5) ≤ z+n*h →
      R.Price α p u (exp (R.bill m s u p + n*(2^24*α))) from
    this _ R s z n j (Nat.lt_succ_self _) hr hs hj hz
  intro k
  induction k with
  | zero => intro _ _ _ _ _ h; omega
  | succ k ih =>
    intro R s z n j hk hr hs hj hz
    have ha := (exp_pos _).trans_le hα.1
    have he : exp (R.bill m s u p) ≤ exp (R.bill m s u p + n*(2^24*α)) :=
      exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
    by_cases hn' : n = 0
    · subst n
      simp only [Nat.cast_zero,zero_mul,add_zero] at hz
      exact hr.terminal hL ha hs hp.1 hu.1 hm (.inl hz) he
    by_cases hj' : j = 0
    · subst j
      simp only [Nat.cast_zero,add_zero] at hj
      exact hr.terminal hL ha hs hp.1 hu.1 hm (.inr hj) he
    by_cases hq : ∀ i ∈ R.I, (∫ x in R.bad i, R.g α p x ∂stdGaussian E) <
      (∫ x, R.g α p x ∂stdGaussian E)/100
    swap
    · push Not at hq
      obtain ⟨i,hi,hq⟩ := hq
      apply hr.delete hi hp hu (exp_pos _).le _ hq
      have hk' : n+j+(R.drop i).I.card < k := by
        simp only [Field.drop]
        have := card_erase_add_one hi
        omega
      have h₁ := ih (R.drop i) s z n j hk' (hr.drop i) hs hj hz
      rw [drop_bill R hi,add_right_comm,exp_add _ p] at h₁
      exact h₁
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'
    have hproj (Q : Field ι E) (hi : Q.I = R.I) (hQ : Q.Valid L α m s z)
        (v : E) (hv : ‖v‖ = 1) (y : E) :
        (Q.condition α v y).Price α p u (exp (R.bill m s u p + n*(2^24*α))*exp (u/64)) := by
      have hk' : n+j+(Q.condition α v y).I.card < k := by simp only [Field.condition,hi]; omega
      have h₁ := ih _ _ _ n j hk' (hQ.condition hL ha.le hn hv y) (by linarith)
        (by push_cast at hj; linarith) hz
      rw [←exp_add]
      convert h₁ using 2
      simp only [bill,Field.condition,hi]
      ring
    by_cases hc : ∀ i ∈ R.I, ‖R.a i‖/16 ≤ R.c i
    swap
    · push Not at hc
      obtain ⟨i,hi,hc⟩ := hc
      exact hr.gate ha.le hp hu (exp_pos _).le (hproj R rfl hr) hq hi hc
    apply hr.pass hα ⟨hp.1,by linarith [hp.2]⟩ hu (exp_pos _).le hu' hn hh hd hc
      (fun J => hproj _ rfl (hr.sweep hh.1 J))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'
    have hk' : n+j.succ+(R.sweep h R.I).I.card < k := by simp only [Field.sweep]; omega
    have h₁ := ih _ _ _ n j.succ hk' (hr.all hh.1) hs hj (by push_cast at hz; linarith)
    rw [←exp_add]
    convert h₁ using 2
    simp only [bill,Field.sweep,Nat.cast_succ]
    ring

end Field
end LongTails.Proofs.PowerMarginErosion
