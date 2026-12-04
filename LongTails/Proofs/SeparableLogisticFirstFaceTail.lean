import LongTails.Proofs.SeparableLogisticFirstFaceFreeze
import LongTails.Proofs.SeparableLogisticFirstFaceBoundary

namespace LongTails.Proofs.SeparableLogisticFirstFaceTail

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma separate {n : ℕ} {i j : Fin n} (ij : i≠j) :
    let A:=(Finset.univ.erase i).erase j
    (i∉A ∧ j∉A) ∧ A.card+2=n ∧ ∀ {G : Type*} [AddCommMonoid G] (v : Fin n → G),
      (∑ k,v k)=v i+v j+∑ k∈A,v k := by
  intro A
  have jmem : j∈(Finset.univ.erase i) := Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ _⟩
  refine ⟨⟨by simp [A],by simp [A]⟩,?_,?_⟩
  · have h:=Finset.card_erase_add_one jmem
    have q:=Finset.card_erase_add_one (Finset.mem_univ i)
    simp only [Finset.card_univ,Fintype.card_fin] at q
    change ((Finset.univ.erase i).erase j).card+2=n;omega
  intro G _ v
  have h:=Finset.add_sum_erase (Finset.univ (α:=Fin n)) v (Finset.mem_univ i)
  have q:=Finset.add_sum_erase (Finset.univ.erase i) v jmem
  rw [←h,←q,add_assoc]

lemma prices {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) {i j : Fin n} (ij : i≠j)
    {B θ : ℝ} (bp : 0<B) (tp : 0<θ) (t : ℕ)
    (hot : θ≤weight x B (t+1) i) (tol : (n:ℝ)*(t:ℝ)*θ≤1)
    (sleep : ∀ k,i≠k → j≠k → weight x B t k≤θ ∧ coeff x B t k≤1/2+(t:ℝ)*θ) :
    let b:=max 0 (-⟪x i,x j⟫)
    ⟪point x B t,x i⟫≤b+(n:ℝ)*θ+1/(B*θ) ∧
    ‖point x B t-(coeff x B t i • x i+coeff x B t j • x j)‖^2≤
      ((n:ℝ)-2)^2/4+((n:ℝ)+1)*((n:ℝ)*(t:ℝ)*θ) := by
  intro b
  let A:=(Finset.univ.erase i).erase j
  obtain ⟨_,card,split⟩:=separate ij
  change A.card+2=n at card
  have castCard : (A.card:ℝ)+2=n := by exact_mod_cast card
  have sk k (mem : k∈A) := sleep k (Finset.mem_erase.mp (Finset.mem_erase.mp mem).2).1.symm (Finset.mem_erase.mp mem).1.symm
  have bn : 0≤b:=le_max_left _ _
  have q j' : 0≤weight x B t j' := Real.sigmoid_nonneg _
  have xy : -b≤⟪x j,x i⟫ := by have := le_max_right 0 (-⟪x i,x j⟫);dsimp only [b];linarith only [real_inner_comm (x i) (x j),this]
  have single : -b≤weight x B t j*⟪x j,x i⟫ := by
    nlinarith only [mul_le_mul_of_nonneg_left xy (q j),mul_le_mul_of_nonneg_right
      (show weight x B t j≤1 from Real.sigmoid_le_one _) bn]
  have inactive k (mem : k∈A) : -θ≤weight x B t k*⟪x k,x i⟫ := by
    have bound:=(abs_le.mp (abs_real_inner_le_norm (x k) (x i))).1
    have unit:=mul_le_mul (hx k) (hx i) (norm_nonneg _) zero_le_one
    nlinarith only [(sk k mem).1,mul_le_mul_of_nonneg_left
      (show -1≤⟪x k,x i⟫ by nlinarith only [bound,unit]) (q k)]
  have debt:=Finset.sum_le_sum inactive
  simp only [Finset.sum_const,nsmul_eq_mul] at debt
  have score:=margin_touched x bp tp (t+1) i hot
  change ⟪point x B t+∑ k,weight x B t k • x k,x i⟫≤_ at score
  rw [inner_add_left,sum_inner] at score
  simp only [real_inner_smul_left] at score
  rw [split _,real_inner_self_eq_norm_sq] at score
  constructor
  · nlinarith only [score,single,debt,mul_nonneg (q i) (sq_nonneg ‖x i‖),
      mul_le_mul_of_nonneg_right (show (A.card:ℝ)≤n by linarith only [castCard]) tp.le]
  rw [point_eq,(separate ij).2.2 (fun k=>coeff x B t k • x k),add_sub_cancel_left]
  have t0 : 0≤(t:ℝ)*θ := by positivity
  have rem:=(norm_sum_le A _).trans <| Finset.sum_le_sum fun k hk=>show
      ‖coeff x B t k • x k‖≤1/2+(t:ℝ)*θ by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg x B t k)]
        have hn : coeff x B t k*‖x k‖≤coeff x B t k := by simpa using mul_le_mul_of_nonneg_left (hx k) (coeff_nonneg x B t k)
        exact hn.trans (sk k hk).2
  simp only [Finset.sum_const,nsmul_eq_mul] at rem
  have r : ‖∑ k ∈ A,coeff x B t k • x k‖ ≤ ((n:ℝ)-2)/2+(n:ℝ)*(t:ℝ)*θ := by
    nlinarith only [rem,castCard,mul_le_mul_of_nonneg_right (show (A.card:ℝ)≤n by linarith only [castCard]) t0]
  let d:ℝ:=(n:ℝ)*(t:ℝ)*θ
  have d0 : 0≤d := by dsimp only [d];positivity
  change d≤1 at tol
  change _≤((n:ℝ)-2)/2+d at r
  change _≤((n:ℝ)-2)^2/4+((n:ℝ)+1)*d
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) r 2,mul_le_mul_of_nonneg_right tol d0,d0]

end LongTails.Proofs.SeparableLogisticFirstFaceTail
