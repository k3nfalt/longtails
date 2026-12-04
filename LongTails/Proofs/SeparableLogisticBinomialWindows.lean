import LongTails.Proofs.SeparableLogisticGroupWindows
import LongTails.Proofs.SeparableLogisticBinomialCounting

namespace LongTails.Proofs.SeparableLogisticBinomialWindows

open SeparableLogisticTrajectory SeparableLogisticCoverage SeparableLogisticCounting
open SeparableLogisticTouchWindows SeparableLogisticBinomialCounting
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma count {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ d m : ℝ} (bp : 0<B) (tp : 0<θ)
    (dp : 0<d) (mp : 0<m) (σ : ℕ → ℕ) (mono : StrictMono σ) (N K T : ℕ)
    (G : Finset (Fin n)) {r : ℕ} (size : G.card=r+1)
    (v : Fin n → ℝ) (vn : ∀ i,0≤v i) (bill : (∑ i∈G,v i)≤d)
    (angle : ∀ j∈G,∀ i∈G,i≠j → -v j≤⟪x i,x j⟫) (norm : ∀ a∈G,1/2≤‖x a‖^2)
    (endT : σ N≤T) (feas : ∀ j<N,∀ b,0≤⟪point x B (σ j),x b⟫)
    (inside : confined (block x B θ σ) G 0 N)
    (mass : ∀ t,σ 0≤t → t<σ N → m≤∑ b,weight x B t b)
    (thermal : (G.card+1:ℝ)*(1/(B*θ)+(n:ℝ)*T*θ)≤d*m)
    (grow : total x B (σ N)-total x B (σ 0)<(1/(4*d))^K*m)
    (single : ∀ j,j+2≤N → ∀ a,¬(touch x B θ (σ j)⊆{a} ∧ touch x B θ (σ j+1)⊆{a})) :
    N≤wid r K := by
  let f:=block x B θ σ
  let S:=fun j=>total x B (σ j)
  have hone (C : Finset (Fin n)) (a : ℕ) (hC : C.card=1) (late : a+2≤N) : ¬confined f C a 2 := by
    obtain ⟨b,rfl⟩:=Finset.card_eq_one.mp hC
    intro conf
    have middle:=cover x σ {b} conf
    have first:=mono (show a<a+1 by omega)
    have second:=mono (show a+1<a+2 by omega)
    exact single a late b ⟨middle _ le_rfl (by omega),middle _ (by omega) (by omega)⟩
  have hS (j : ℕ) (hj : j<N) : S j+m≤S (j+1) := by
    have inc:=total_mono x B (show σ j+1≤σ (j+1) from mono (Nat.lt_succ_self j))
    rw [total_succ] at inc
    have floor:=mass (σ j) (mono.monotone (Nat.zero_le j)) (mono hj)
    dsimp only [S]
    linarith only [inc,floor]
  have hfull (C : Finset (Fin n)) (a q e : ℕ) (cg : C⊆G) (_ : 2≤C.card) (aq : a≤q) (qe : q<e)
      (eN : e≤N) (conf : confined f C a (e-a)) (full : ∀ i∈C,∃ j,q≤j ∧ j<e ∧ i∈f j) :
      S q-S a≤4*d*(S e-S a) := by
    have debt:= (Finset.sum_le_sum_of_subset_of_nonneg cg (fun i _ _=>vn i)).trans bill
    have card : (C.card:ℝ)≤G.card := by exact_mod_cast Finset.card_le_card cg
    have Tprice:= (mul_le_mul_of_nonneg_right (add_le_add_left card 1)
      (show 0≤1/(B*θ)+(n:ℝ)*T*θ by positivity)).trans thermal
    have ae : a+(e-a)=e := by omega
    have floor : m≤S e-S a := by
      have one:=hS a (by omega)
      have two:=total_mono x B (mono.monotone (show a+1≤e by omega))
      dsimp only [S] at one ⊢
      linarith only [one,two]
    apply SeparableLogisticGroupWindows.contraction x hx bp tp dp.le mp C v vn debt
      (fun i ic j jc=>angle i (cg ic) j (cg jc)) (fun i ic=>norm i (cg ic))
      (mono.monotone aq) (mono.monotone qe.le) ((mono.monotone eN).trans endT)
      (feas a (by omega)) _ _ Tprice floor
    · intro b bc l sl le
      by_contra! hot
      exact bc (cover x σ C conf l sl (by rw [ae];exact le)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hot.le⟩))
    · intro b bc
      obtain ⟨j,qj,je,mem⟩:=full b bc
      obtain ⟨t,interval,hot⟩:=Finset.mem_biUnion.mp mem
      obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp interval
      exact ⟨t,(mono.monotone qj).trans lo,hi.trans_le (mono.monotone (by omega)),
        (Finset.mem_filter.mp hot).2⟩
  have pos : 0<4*d := by positivity
  apply binomial_count f S N G pos mp hS hone hfull r K G 0 N size subset_rfl (by omega)
  · simpa only [Nat.zero_add] using inside
  · simpa only [Nat.zero_add,S] using grow

end LongTails.Proofs.SeparableLogisticBinomialWindows
