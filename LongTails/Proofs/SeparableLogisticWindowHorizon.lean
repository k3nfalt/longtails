import LongTails.Proofs.SeparableLogisticWindows

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticWindows
open LongTails.Proofs.SeparableLogisticCounting
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticWindowHorizon

lemma short_mass {S : ℕ → ℝ} {M : ℝ} (J : ℕ) (h : S J - S 0 < J * M) :
    ∃ j < J, S (j+1)-S j < M := by
  by_contra! hh
  have grow (j : ℕ) (hj : j ≤ J) : j*M ≤ S j - S 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith [hh j (by omega), ih (by omega)]
  exact (not_lt_of_ge (grow J le_rfl)) h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

lemma horizon (x : ι → E) {B θ γ m b U : ℝ} (u : E) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hu : ‖u‖ = 1) (hsep : ∀ i, γ ≤ ⟪u, x i⟫) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m)
    (K J T : ℕ) (hT : T = 1+J*(2*(K+1)^(Fintype.card ι - 2)))
    (hmass : ∀ t < T, m ≤ ∑ i, weight x B t i)
    (hsize : (Fintype.card ι : ℝ)*θ ≤ γ^2*m/8) (htau : 1/(B*θ) ≤ γ^2*m/4)
    (hghost : total x B T * ((Fintype.card ι : ℝ) * T * θ) ≤ γ^2*m^2/4)
    (hgrowth : U < (1+γ^2/2)^K*m) (hU : total x B T ≤ U)
    (hJ : U < J*b) (hb : b ≤ 1/2) (hfar : b+1/(B*θ) ≤ γ^2*(Fintype.card ι : ℝ)/2) :
    False := by
  let L := 2*(K+1)^(Fintype.card ι - 2)
  let S := fun j : ℕ => total x B (1+j*L)
  have hS₀ : 0 ≤ S 0 := Finset.sum_nonneg fun i _ => coeff_nonneg x B _ i
  have ht : S J = total x B T := by rw [hT]
  obtain ⟨j, hj, hjm⟩ := short_mass J (S := S) (M := b) (by linarith)
  let s := 1+j*L
  have hnext : 1+(j+1)*L = s+L := by dsimp [s]; ring
  change total x B (1+(j+1)*L) - total x B s < b at hjm
  rw [hnext] at hjm
  have hst : s+L ≤ T := by
    rw [← hnext, hT]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right L hj) 1
  have hfeas (t : ℕ) (ht' : t < L) (i : ι) : 0 ≤ ⟪point x B (s+t), x i⟫ := by
    by_contra! hn
    have hneg : 1/2 ≤ weight x B (s+t) i := by
      have hh := Real.sigmoid_monotone (neg_nonneg.mpr
        (mul_nonpos_of_nonneg_of_nonpos hB.le hn.le))
      simpa only [weight, Real.sigmoid_zero, one_div] using hh
    have hm' := Finset.single_le_sum (f := weight x B (s+t)) (fun k _ => Real.sigmoid_nonneg _)
      (Finset.mem_univ i)
    have h₁ := total_mono x B (show s ≤ s+t by omega)
    have h₂ := total_mono x B (show (s+t)+1 ≤ s+L by omega)
    rw [total_succ] at h₂
    linarith
  have hlim {A : Finset ι} {r : ℕ} (hr : A.card = r+1) (hf : confined (touch x B θ) A s L) :
      L < 2*(K+1)^r := window_limit x u hx hu hsep hγ hγ' hB hθ hm hst hfeas hmass hsize htau
        hghost (hU.trans_lt hgrowth) hr hf
  by_cases hcard : Fintype.card ι = 1
  · have hh := hlim (A := Finset.univ) (r := 0) (by simp [hcard])
      (fun _ _ => Finset.subset_univ _)
    simp [L, hcard] at hh
  obtain ⟨i, hi⟩ := positive_row (B := B) x u hu hsep hγ (t := s) (by dsimp [s]; omega)
  have hsub : confined (touch x B θ) (Finset.univ.erase i) s L := by
    intro t htl k hk
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    have hh := margin_touched x hB hθ (s+t) k (Finset.mem_filter.mp hk).2
    have hmv := (abs_le.mp (margin_move x B hx (show s ≤ s+t by omega) k)).1
    have he := total_mono x B (show s+t ≤ s+L by omega)
    linarith
  have hpos := Fintype.card_pos (α := ι)
  have hr : (Finset.univ.erase i).card = (Fintype.card ι - 2)+1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  exact (lt_irrefl L) (hlim hr hsub)

end LongTails.Proofs.SeparableLogisticWindowHorizon
