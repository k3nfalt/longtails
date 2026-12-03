import LongTails.Proofs.SeparableLogisticPublicDynamics
import LongTails.Proofs.SeparableLogisticPublicMargin
import LongTails.Proofs.SeparableLogisticPublicResonance
import LongTails.Proofs.SeparableLogisticPublicSelection

open Filter Topology Set
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate
open LongTails.Proofs.SeparableLogisticPublicRows
open LongTails.Proofs.SeparableLogisticPublicRotation
open LongTails.Proofs.SeparableLogisticPublicResonance
open LongTails.Proofs.SeparableLogisticPublicDynamics
open LongTails.Proofs.SeparableLogisticPublicMargin
open LongTails.Proofs.SeparableLogisticPublicSelection

namespace LongTails.Proofs.SeparableLogisticPublicObstruction

lemma valid_near {θ : ℝ} (hθ : 1/3 < θ) (ht : θ < 2/3) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), spec.valid (data g θ) := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))] with g hg hsmall
  exact valid_data hg hsmall.le hθ ht

lemma loss_path (g θ η : ℝ) (t : ℕ) :
    loss (data g θ) ((next (data g θ) η)^[t] 0) = risk g θ η t := by
  rw [path_eq,loss_embed]
  rfl

lemma late {θ : ℝ} (hθ : 1/3 < θ) (ht : θ < 2/3) (t : ℕ)
    (hn : ∀ j < t, transverse θ j ≠ 0) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), t < count (data g θ) := by
  have he : ∀ᶠ g in 𝓝 (0:ℝ), ∀ j : Fin t, ∀ η > 0, 1/512 < risk g θ η (j.val+1) :=
    eventually_all.mpr fun j => eventually_misses (by linarith : 0 < θ) (by linarith : θ < 1) j.val
      (fun i hi => hn i (hi.trans_lt j.isLt))
  filter_upwards [valid_near hθ ht,he.filter_mono nhdsWithin_le_nhds] with g hv hmiss
  obtain ⟨hη,j,hj,hh⟩ := selected _ hv
  by_contra! hc
  cases j with
  | zero => exact (valid_accuracy _ hv).2.not_ge (by simpa using hh)
  | succ j =>
    have hm := hmiss ⟨j,by omega⟩ _ hη
    rw [loss_path] at hh
    exact hm.not_ge hh

lemma exact_near {θ : ℝ} (hθ : 1/3 < θ) (ht : θ < 2/3) {k : ℕ}
    (hn : ∀ j < k, transverse θ j ≠ 0) (hz : transverse θ k = 0) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), count (data g θ) = k+1 := by
  filter_upwards [late hθ ht k hn,eventually_hits (by linarith : 0 < θ) (by linarith : θ < 1) hn hz]
    with g hlo hhi
  obtain ⟨η,hη,hh⟩ := hhi
  have hhit : loss (data g θ) ((next (data g θ) η)^[k+1] 0) ≤ (data g θ).ε := by
    rwa [loss_path]
  have := count_le_of_hit _ hη hhit
  omega

lemma bounded_iff {θ : ℝ} (hθ : 1/3 < θ) (ht : θ < 2/3) :
    (∃ m : ℕ, ∀ᶠ g in 𝓝[>] (0:ℝ), count (data g θ) ≤ m) ↔ resonant θ := by
  classical
  have h₁ : 0 < θ := by linarith
  have h₂ : θ < 1 := by linarith
  constructor
  · rintro ⟨m,hm⟩
    by_contra hr
    have hn (j : ℕ) : transverse θ j ≠ 0 := fun hz => hr ⟨j,(transverse_eq_zero_iff h₁ h₂ j).mp hz⟩
    obtain ⟨g,hg,hm'⟩ := (hm.and (late hθ ht m (fun j _ => hn j))).exists
    omega
  · rintro ⟨k,hk⟩
    have he : ∃ j, transverse θ j = 0 := ⟨k,(transverse_eq_zero_iff h₁ h₂ k).mpr hk⟩
    exact ⟨Nat.find he+1,(exact_near hθ ht (fun j hj => Nat.find_min he hj) (Nat.find_spec he)).mono
      (fun _ h => h.le)⟩

lemma even_time {p s : ℕ} (hs : 0 < s) (hc : Nat.Coprime p (2*s))
    (hl : 1/3 < (p:ℝ)/(2*s)) (hu : (p:ℝ)/(2*s) < 2/3) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), count (data g ((p:ℝ)/(2*s))) = s := by
  let θ : ℝ := p/(2*s)
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have ht : θ < 1 := by dsimp [θ]; linarith
  have hk : s-1+1 = s := by omega
  obtain ⟨he,hn⟩ := even_period hs hc
  have hcast : ((s-1:ℕ):ℝ)+1 = s := by exact_mod_cast hk
  have hz : transverse θ (s-1) = 0 := by
    rw [transverse_eq_zero_iff hθ ht,hcast]
    exact he
  have hprior (j : ℕ) (hj : j < s-1) : transverse θ j ≠ 0 := by
    intro h
    have he' := (transverse_eq_zero_iff hθ ht j).mp h
    exact hn (j+1) (by omega) (by omega) (by simpa [θ] using he')
  simpa only [hk] using exact_near hl hu hprior hz

lemma diverges {θ : ℝ} (hl : 1/3 < θ) (hu : θ < 2/3) (hn : ¬ resonant θ) (t : ℕ) :
    ∀ᶠ g in 𝓝[>] (0:ℝ), t < count (data g θ) :=
  late hl hu t (fun j _ hz => hn ⟨j,(transverse_eq_zero_iff (by linarith) (by linarith) j).mp hz⟩)

def boundedNear (F : ℝ → ℝ → ℝ) (θ : ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ g in 𝓝[>] (0:ℝ), F g θ ≤ B

lemma estimator_oscillation (F : ℝ → ℝ → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hF : ∀ g θ, spec.valid (data g θ) →
      c*(count (data g θ):ℝ) ≤ F g θ ∧ F g θ ≤ C*(count (data g θ):ℝ))
    {a b : ℝ} (ha : 1/3 ≤ a) (hb : b ≤ 2/3) (hab : a < b) :
    (∃ θ ∈ Ioo a b, boundedNear F θ) ∧ (∃ θ ∈ Ioo a b, ¬ boundedNear F θ) := by
  have equivalence (θ : ℝ) (h : θ ∈ Ioo a b) : boundedNear F θ ↔ resonant θ := by
    have hl := ha.trans_lt h.1
    have hu := h.2.trans_le hb
    rw [← bounded_iff hl hu]
    constructor
    · rintro ⟨B,hB⟩
      obtain ⟨N,hN⟩ := exists_nat_gt (B/c)
      refine ⟨N,?_⟩
      filter_upwards [hB,valid_near hl hu] with g hg hv
      have hle := ((hF g θ hv).1.trans hg)
      have hcut := (div_lt_iff₀ hc).mp hN
      exact_mod_cast (show (count (data g θ):ℝ) ≤ N from by nlinarith only [hle,hcut,hc])
    · rintro ⟨N,hN⟩
      refine ⟨C*N,?_⟩
      filter_upwards [hN,valid_near hl hu] with g hg hv
      exact (hF g θ hv).2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) hC.le)
  obtain ⟨⟨r,hr,hr'⟩,⟨s,hs,hs'⟩⟩ := both_in_interval hab
  exact ⟨⟨r,hr,(equivalence r hr).mpr hr'⟩,⟨s,hs,fun h => hs' ((equivalence s hs).mp h)⟩⟩

end LongTails.Proofs.SeparableLogisticPublicObstruction
