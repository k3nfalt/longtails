import LongTails.Proofs.SeparableLogisticGridDuration
import LongTails.Proofs.SeparableLogisticFeasibleTimes

namespace LongTails.Proofs.SeparableLogisticFeasibleGrid

open SeparableLogisticTrajectory SeparableLogisticIntervalEnergy SeparableLogisticSuffixPacking
open SeparableLogisticEnergyBlocks SeparableLogisticEnergyGrid SeparableLogisticCellPrefix
open SeparableLogisticGridPacking
open scoped RealInnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

noncomputable def blockMass (x : ι → V) (B : ℝ) (σ : ℕ → ℕ) (j : ℕ) :=
  total x B (σ (j+1))-total x B (σ j)

lemma sum_mass (x : ι → V) (B : ℝ) (σ : ℕ → ℕ) (j : ℕ) :
    accum (blockMass x B σ) j=total x B (σ j)-total x B (σ 0) := by
  induction j with
  | zero => simp [accum]
  | succ j ih => rw [accum_succ,ih]; dsimp only [blockMass]; ring

lemma energy_interval (x : ι → V) (B A : ℝ) {s t : ℕ} (ht : s≤t) :
    energy x B A t-energy x B A s≤
      3*(total x B t-total x B s)^2+2*(A/B)*(total x B t-total x B s) := by
  induction t,ht using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have hm : 0≤mass x B v := Finset.sum_nonneg fun i _ => Real.sigmoid_nonneg _
    have hM := sub_nonneg.mpr (total_mono x B h)
    rw [show energy x B A (v+1)=energy x B A v+unitCost x B A v from Finset.sum_range_succ _ _,total_succ]
    change energy x B A v+(3*(mass x B v)^2+2*(A/B)*mass x B v)-energy x B A s≤
      3*(total x B v+mass x B v-total x B s)^2+2*(A/B)*(total x B v+mass x B v-total x B s)
    nlinarith only [ih,mul_nonneg hm hM]

noncomputable def blockEnergy (x : ι → V) (B A : ℝ) (σ : ℕ → ℕ) :=
  accum (fun j => 3*(blockMass x B σ j)^2+2*(A/B)*blockMass x B σ j)

lemma dominates (x : ι → V) (B A : ℝ) (σ : ℕ → ℕ) (hσ : Monotone σ) {s t : ℕ} (ht : s≤t) :
    energy x B A (σ t)-energy x B A (σ s) ≤ blockEnergy x B A σ t-blockEnergy x B A σ s := by
  induction t,ht using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    have H := energy_interval x B A (hσ (Nat.le_succ v))
    change _≤3*(blockMass x B σ v)^2+2*(A/B)*blockMass x B σ v at H
    rw [show blockEnergy x B A σ (v+1)=blockEnergy x B A σ v+
        (3*(blockMass x B σ v)^2+2*(A/B)*blockMass x B σ v) from accum_succ _ _]
    linarith only [ih,H]

lemma terminal (x : ι → V) (u : V) (σ : ℕ → ℕ) (hσ : StrictMono σ) {B A g b : ℝ}
    (hB : 0<B) (hA : 0≤A) (hg : 0≤g) (hb : 0<b) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1)
    (hs : ∀ i,g≤⟪u,x i⟫) (k t : ℕ) (hcut : ∀ j<σ t,(Fintype.card ι:ℝ)*Real.exp (-A)≤B*(mass x B j)^2)
    (hfeas : ∀ j<t,∀ i,0≤⟪point x B (σ j),x i⟫) :
    g*load (blockMass x B σ) (blockEnergy x B A σ) b k t≤Real.sqrt (32*k) := by
  let a := blockMass x B σ
  let E := blockEnergy x B A σ
  let z := fun j : Fin k => b/2^(j:ℕ)
  let s := fun j : Fin k => left (cell E (z j)) t
  have hz (j : Fin k) : 0<z j := by dsimp [z]; positivity
  have ha (j : ℕ) : 0≤a j := sub_nonneg.mpr (total_mono x B (hσ.monotone (Nat.le_succ j)))
  have hnE (j : ℕ) : 0≤E j := Finset.sum_nonneg (s:=Finset.range j) fun i _ => by change 0≤3*(a i)^2+2*(A/B)*a i; positivity [ha i]
  have hL (j) : s j≤t := left_le _ _
  have HH := SeparableLogisticSuffixPacking.bound x u hB hg hb hu hx hs (σ t) k (fun j => σ (s j))
    (fun j => hσ.monotone (hL j)) (fun j hj => hfeas (s j) (hσ.lt_iff_lt.mp hj)) (by
      intro j
      have Δ := dominates x B A σ hσ.monotone (hL j)
      have H := short (E:=E) (hz j) hnE t
      change E t-E (s j)<(z j)^2 at H
      exact Δ.trans (H.le.trans (by dsimp only [z]; nlinarith only [sq_nonneg (b/2^(j:ℕ))]))) hcut
  let P := fun j : ℕ => before a (cell E (b/2^j)) (b/2^j) t
  have hsq : (∑ j ∈ Finset.range k,(g*P j)^2)≤32 := by
    rw [← Fin.sum_univ_eq_sum_range]
    convert HH using 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [P,before,a,s,z]
    rw [sum_mass,sum_mass]
    ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ : ℕ => (1:ℝ)) (fun j => g*P j)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at cs
  rw [← Finset.mul_sum] at cs
  apply Real.le_sqrt_of_sq_le
  exact cs.trans (by simpa only [mul_comm (k:ℝ)] using mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg k))

end LongTails.Proofs.SeparableLogisticFeasibleGrid
