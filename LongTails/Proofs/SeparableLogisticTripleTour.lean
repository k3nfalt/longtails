import LongTails.Proofs.SeparableLogisticThirdReturn

open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.SeparableLogisticTripleTour

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticPairGrowth
open SeparableLogisticThirdReturn SeparableLogisticTrajectory

lemma prefix_sum {M : ℕ → ℝ} {W : ℝ} (k : ℕ)
    (per : ∀ j<k,1≤W*(M (j+1)-M j)) : (k:ℝ) ≤ W*(M k-M 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun j hj => per j (by omega))
    rw [Nat.cast_add_one]
    linarith only [prev,per k (by omega)]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι → E} {g : ℝ}

lemma complete (z : Rows x g) (e : Fin 3 ≃ ι) (B τ L : ℝ)
    {s k t : ℕ} (hg : 0≤g) (u : s+2*k≤t)
    (ht : 0≤τ) (norm : 1≤L) (small : 128*(∑ i,z.w i)*τ ≤ 1)
    (pos : ∀ j,s≤j → j≤t → 1/2 ≤ z.potential B j)
    (feas : ∀ j,s≤j → j<t → ∀ i,0≤z.score B j i)
    (orientation : ⟪z.e (e 2),z.e (e 0)⟫≤⟪z.e (e 2),z.e (e 1)⟫)
    (cover : ∀ i,∃ j,s≤j ∧ j≤t ∧ z.score B j i≤τ)
    (last : ∃ j,s+2*k≤j ∧ j<t ∧ z.score B j (e 2)≤τ)
    (both : ∀ j<k,pairScore z e B (s+2*j) ≤
        2*τ+2*(z.used B (s+2*(j+1))-z.used B (s+2*j)))
    (len : angle z e*k≤8*L) (ap : 0<angle z e) :
    (k+1:ℕ) ≤ 128*(∑ i,z.w i)*(z.used B t-z.used B s)*L := by
  let W := ∑ i,z.w i
  let M := z.used B t-z.used B s
  let δ := angle z e
  have wp : 0≤W := Finset.sum_nonneg fun i _ => z.wn i
  have ro {a b : ℕ} (h : a≤b) := z.used_mono hg B h
  have coverMass : 1/2 ≤ W*(τ+M) := (pos s le_rfl (by omega)).trans (z.cover hg B cover)
  have WM : 1 ≤ 4*(W*M) := by nlinarith only [coverMass,small]
  have wm : 0≤W*M := mul_nonneg wp (sub_nonneg.mpr (ro (by omega : s≤t)))
  have pay : W*M ≤ W*M*L := le_mul_of_one_le_right wm norm
  have bound : (k:ℝ) ≤ 112*W*M*L := by
    by_cases angleLarge : 1/2 ≤ δ
    · have a := mul_le_mul_of_nonneg_right angleLarge (Nat.cast_nonneg k (α:=ℝ))
      change δ*k ≤ _ at len
      nlinarith only [a,len,mul_le_mul_of_nonneg_right WM (by linarith only [norm] : 0≤L),
        mul_nonneg wm (by linarith only [norm] : 0≤L)]
    by_cases slow : ∃ j<k,8*W*pairScore z e B (s+2*j) ≤ z.potential B (s+2*j)
    · obtain ⟨j,jk,low⟩ := slow
      obtain ⟨h,hk,ht',touch⟩ := last
      let v := s+2*j
      have vs : s≤v := by dsimp only [v];omega
      have vh : v≤h := by dsimp only [v];omega
      have vlow := pos v vs (by omega)
      have obs := return_mass z hg e B τ vh ap (le_of_not_ge angleLarge) orientation
        (feas v vs (by omega)) (feas h (by omega) ht' _) touch ht
        (by change 8*W*τ≤_;linarith only [small,vlow,mul_nonneg wp ht]) low
      change z.potential B v ≤ 4*δ*W*(z.used B h-z.used B v) at obs
      have limb : z.used B h-z.used B v≤M := by dsimp only [M];linarith only [ro vs,ro ht'.le]
      have gain : 1/2 ≤ 4*δ*W*M := vlow.trans <| obs.trans
        (mul_le_mul_of_nonneg_left limb (by positivity [ap]))
      have result : (k:ℝ) ≤ 64*W*M*L := by
        apply (mul_le_mul_iff_right₀ ap).mp
        change δ*k ≤ _
        nlinarith only [len,mul_le_mul_of_nonneg_right gain (by linarith only [norm] : 0≤L)]
      nlinarith only [result,mul_nonneg wm (by linarith only [norm] : 0≤L)]
    · push Not at slow
      let V (j : ℕ) := z.used B (s+2*j)
      have h := prefix_sum (M:=V) (W:=64*W) k (by
        intro j jk
        have H := slow j jk
        have Q := pos (s+2*j) (by omega) (by omega)
        have a := mul_le_mul_of_nonneg_left (both j jk) wp
        change 1≤64*W*(z.used B (s+2*(j+1))-z.used B (s+2*j))
        nlinarith only [a,H,Q,small])
      have d : V k-V 0 ≤ M := by
        dsimp only [V,M];simp only [Nat.mul_zero,Nat.add_zero,sub_le_sub_iff_right]
        exact ro u
      have cmp := mul_le_mul_of_nonneg_left d wp
      nlinarith only [cmp,h,pay,wm]
  rw [Nat.cast_add_one]
  nlinarith only [bound,WM,pay,wm]

end LongTails.Proofs.SeparableLogisticTripleTour
