import LongTails.Proofs.PowerMarginPanelSession

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

variable (S : Session k d α) (P : Memory k d) (x : Point d) (i : Fin k)

noncomputable def alarm (b : α) : Bool := by
  classical
  exact decide (S.w.active P x i ∧
    (S.L^2 ≤ |⟪axis P x i,S.σ⁻¹ • (S.row i b-S.A i)⟫| ∨
     S.L^2 ≤ |⟪axis P x i,S.s⁻¹ • (S.row i b-S.B i)⟫|))

noncomputable def failures (z : Fin k → α) := univ.filter (fun j => S.alarm P x j (z j))

lemma fail_iff (z : Fin k → α) :
    i ∈ S.failures P x z ↔ S.w.active P x i ∧
    (S.L^2 ≤ |⟪axis P x i,S.aux z S.A S.σ i⟫| ∨ S.L^2 ≤ |⟪axis P x i,S.aux z S.B S.s i⟫|) := by
  rw [failures,mem_filter]; simp [alarm,aux]

lemma fail_fresh (z : Fin k → α) (h : i ∈ S.failures P x z) :
    0 < ‖rem P x i‖ := S.w.fresh.trans_le (((S.fail_iff P x i z).mp h).1)

lemma fail_cost (z : Fin k → α) {F : Finset (Fin k)} (h : F = S.failures P x z) :
    F.card*S.L^4 + (reserve (store P x F) (S.aux z S.A S.σ) +
      reserve (store P x F) (S.aux z S.B S.s)) ≤
    reserve P (S.aux z S.A S.σ) + reserve P (S.aux z S.B S.s) := by
  subst F
  exact flags _ _ _ _ fun j hj => ⟨S.fail_fresh _ _ _ _ hj,((S.fail_iff _ _ _ _).mp hj).2⟩

lemma predict (z : Fin k → α) {C : Grid k d} {a : ℝ} (ha : 0 < a)
    (hi : S.w.active P x i)
    (he : |⟪axis P x i,S.aux z C a i⟫| ≤ S.L^2) :
    |⟪embed i x,S.raw z⟫ - S.w.center P x C (S.raw z) i| ≤ a*S.L^2*‖rem P x i‖ := by
  have ht : 0 < ‖rem P x i‖ := S.w.fresh.trans_le hi
  have hh : rem P x i = ‖rem P x i‖ • axis P x i := by
    rw [axis,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  have h₀ : S.raw z i-C i = a • S.aux z C a i := by
    simp only [aux,PiLp.smul_apply,PiLp.sub_apply,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  simp only [Width.center,ite_eq_left hi,Width.prior,embed_inner,inner_sub_left]
  rw [show ∀ b c d : ℝ, b-(b-c+d) = c-d by intros; ring,←inner_sub_right,h₀]
  rw [real_inner_smul_right,abs_mul,abs_of_pos ha]
  have hv : |⟪rem P x i,S.aux z C a i⟫| ≤ ‖rem P x i‖*S.L^2 := by
    conv_lhs => rw [hh,real_inner_smul_left,abs_mul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left he ht.le
  rw [mul_assoc,mul_comm (S.L^2)]
  exact mul_le_mul_of_nonneg_left hv ha.le

lemma clear (z : Fin k → α) {F : Finset (Fin k)} (h : F = S.failures P x z) :
    S.w.Fits (store P x F) x S.A (S.raw z) (S.σ*S.L^2) ∧
    S.w.Fits (store P x F) x S.B (S.raw z) (S.s*S.L^2) := by
  have he (j : Fin k) (hj : S.w.active (store P x F) x j) :
      j ∉ F ∧ rem (store P x F) x j = rem P x j := by
    have hn : j ∉ F := by
      intro hF
      have h₀ : rem (store P x F) x j = 0 :=
        Submodule.starProjection_orthogonal_apply_eq_zero (revealed _ _ _ hF)
      have ht := S.w.fresh.trans_le hj
      rw [h₀,norm_zero] at ht
      exact lt_irrefl _ ht
    exact ⟨hn,by simp [rem,store,hn]⟩
  have hh (j : Fin k) (hj : S.w.active (store P x F) x j) :
      |⟪axis P x j,S.aux z S.A S.σ j⟫| ≤ S.L^2 ∧
      |⟪axis P x j,S.aux z S.B S.s j⟫| ≤ S.L^2 := by
    obtain ⟨hn,hr⟩ := he j hj
    rw [h,S.fail_iff] at hn
    rw [Width.active,hr] at hj
    exact ⟨le_of_not_ge (fun ha => hn ⟨hj,Or.inl ha⟩),le_of_not_ge (fun hb => hn ⟨hj,Or.inr hb⟩)⟩
  have hb := S.hq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right S.hs (sq_nonneg _)) S.w.fresh.le)
  refine ⟨⟨S.hq,?_⟩,⟨hb,?_⟩⟩
  · intro j hj
    have hr := (he j hj).2
    have h₁ : S.w.active P x j := by rw [Width.active,←hr]; exact hj
    simpa only [Width.center,Width.prior,ite_eq_left hj,ite_eq_left h₁,hr] using
      S.predict P x j z S.hσ h₁ (hh j hj).1
  intro j hj
  have hr := (he j hj).2
  have h₁ : S.w.active P x j := by rw [Width.active,←hr]; exact hj
  simpa only [Width.center,Width.prior,ite_eq_left hj,ite_eq_left h₁,hr] using
    S.predict P x j z S.spos h₁ (hh j hj).2

end Session

end LongTails.Proofs.PowerMarginPanel
