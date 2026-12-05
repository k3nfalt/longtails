import LongTails.Proofs.SeparableLogisticCellPrefix
import LongTails.Proofs.SeparableLogisticSelectedMass

namespace LongTails.Proofs.SeparableLogisticGridPacking

open LongTails.Proofs.SeparableLogisticEnergyBlocks
open LongTails.Proofs.SeparableLogisticEnergyGrid
open LongTails.Proofs.SeparableLogisticCellPrefix
open LongTails.Proofs.SeparableLogisticIntervalEnergy
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticSelectedMass
open LongTails.Proofs.SeparableLogisticSuffixPacking
open scoped RealInnerProductSpace

noncomputable def load (a E : ℕ → ℝ) (b : ℝ) (k t : ℕ) :=
  ∑ j ∈ Finset.range k,before a (cell E (b/2^j)) (b/2^j) t

lemma add_load (a E : ℕ → ℝ) (b : ℝ) (i j t : ℕ) :
    load a E b (i+j) t=load a E b i t+load a E (b/2^i) j t := by
  simp only [load,Finset.sum_range_add,pow_add,div_div]

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

lemma terminal (x : ι → V) (u : V) {B A g b : ℝ} (hB : 0<B) (hA : 0≤A) (hg : 0≤g)
    (hb : 0<b) (hb' : b<1/2) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) (hs : ∀ i,g≤⟪u,x i⟫)
    (k t : ℕ) (hcut : ∀ j<t,(Fintype.card ι:ℝ)*Real.exp (-A) ≤ B*(mass x B j)^2) :
    g*load (mass x B) (energy x B A) b k t ≤ Real.sqrt (32*k) := by
  let E := energy x B A
  let a := mass x B
  let z := fun j : Fin k => b/2^(j:ℕ)
  let s := fun j => left (cell E (z j)) t
  have hz (j : Fin k) : 0<z j := by dsimp [z]; positivity
  have hmono : Monotone E := energy_mono x hB.le hA
  have hnon (i : ℕ) : 0≤E i := by
    have he : E 0=0 := by simp [E,energy]
    simpa only [he] using hmono (Nat.zero_le i)
  have hS (j : Fin k) : E t-E (s j)<(z j)^2 := short (hz j) hnon t
  have he (i : ℕ) : E (i+1)=E i+(3*(a i)^2+2*(A/B)*a i) := Finset.sum_range_succ _ _
  have hfeas (j : Fin k) (hjt : s j<t) (i : ι) : 0≤⟪point x B (s j),x i⟫ := by
    apply feasible x hB _ i
    have h₁ := hmono (show s j+1≤t by omega)
    rw [he] at h₁
    have h₀ : 0 ≤ a (s j) := Finset.sum_nonneg fun i _ => Real.sigmoid_nonneg _
    have h' : a (s j)<z j := by
      by_contra! hn'
      have hsq := pow_le_pow_left₀ (hz j).le hn' 2
      nlinarith only [h₁,hS j,hsq,mul_nonneg (show 0≤2*(A/B) by positivity) h₀,sq_nonneg (z j)]
    exact h'.trans ((div_le_self hb.le (one_le_pow₀ (by norm_num))).trans_lt hb')
  have h := bound x u hB hg hb hu hx hs t k s (fun j => left_le _ _) hfeas (fun j => by
    have hh := hS j
    change _ ≤ 8*(z j)^2
    nlinarith only [hh,sq_nonneg (z j)]) hcut
  let P := fun j : ℕ => before a (cell E (b/2^j)) (b/2^j) t
  have hsquares : (∑ j ∈ Finset.range k,(g*P j)^2) ≤ 32 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [P,before,a,E,s,z,acc_mass,mul_div_assoc] using h
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ => (1:ℝ)) (fun j => g*P j)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hCS
  rw [← Finset.mul_sum] at hCS
  apply Real.le_sqrt_of_sq_le
  exact hCS.trans (by simpa only [mul_comm (k:ℝ)] using mul_le_mul_of_nonneg_left hsquares (by positivity : 0≤(k:ℝ)))

end LongTails.Proofs.SeparableLogisticGridPacking
