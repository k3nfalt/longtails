import LongTails.Proofs.SeparableLogisticTripleCharges

open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTripleCount

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTripleContacts
open SeparableLogisticTriplePartition SeparableLogisticTripleStretch SeparableLogisticTripleCharges
open SeparableLogisticTrajectory SeparableLogisticCoverage

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g B θ μ τ L U : ℝ} {T : ℕ} {z : Rows x g}

lemma count (C : Window z B θ μ τ L U T) (base : Fin 3≃ι) (bp : 0<B) (gu : g≤1) :
    (T:ℝ) ≤ (128*L/g^2)*(total x B (time T)-total x B (time 0))+4*L/g^2 := by
  let H := L/g^2
  let A := 128*L/g^2
  let K := 4*L/g^2
  let R (s : ℕ) := total x B (time s)
  have gp := sq_pos_of_pos C.gamma
  have h₁ : 1≤H := by
    apply (le_div_iff₀ gp).mpr
    linarith only [pow_le_one₀ C.gamma.le gu (n:=2),C.logOne]
  have aeq : A=128*H := by dsimp only [A,H];ring
  have keq : K=4*H := by dsimp only [K,H];ring
  have az : 0≤A := by linarith only [aeq,h₁]
  have mono : Monotone R := fun s t h => total_mono x B (by dsimp only [time];omega)
  have payDirty (s k : ℕ) (ks : (k:ℝ)≤K) (no : ¬clean z B (s+k)) :
      ((k+1:ℕ):ℝ)≤A*(R (s+k+1)-R s) := by
    have h := dirty z B C.gamma bp (s+k) no
    have first := mono (show s≤s+k by omega)
    change 1/2 ≤ R (s+k+1)-R (s+k) at h
    have changeR : 1/2≤R (s+k+1)-R s := by linarith only [h,first]
    rw [Nat.cast_add_one]
    nlinarith only [ks,keq,aeq,h₁,mul_le_mul_of_nonneg_left changeR az]
  have one (s : ℕ) (st : s<T) (none : label z B θ s=Option.none) : 1≤A*(R (s+1)-R s) := by
    obtain no|all := of_none z B θ none
    · simpa using payDirty s 0 (by rw [keq,Nat.cast_zero];linarith only [h₁]) (by simpa using no)
    have cover := z.cover C.gamma.le B (s:=time s) (t:=time (s+1)) (τ:=τ) (by
      intro i;obtain ⟨j,lo,hi,q⟩ := (mem_seen ..).mp (all i)
      exact ⟨j,lo,hi.le,C.low j i q⟩)
    have pot := C.pot (time s) (by unfold time;omega) (by unfold time;omega)
    have diff := used_sub z B (show time s≤time (s+1) by unfold time;omega)
    have W := mul_le_mul z.ws diff (sub_nonneg.mpr (z.used_mono C.gamma.le B (by unfold time;omega : time s≤time (s+1))))
      (by positivity : 0≤1/g^2)
    have low : 1≤4*((1/g^2)*(R (s+1)-R s)) := by
      dsimp only [R];nlinarith only [pot,cover,C.light,W]
    have D := mul_le_mul_of_nonneg_right low (by linarith only [C.logOne] : 0≤32*L)
    calc
      1 ≤ 1*(32*L) := by linarith only [C.logOne]
      _ ≤ _ := D
      _ = A*(R (s+1)-R s) := by dsimp only [A];ring
  have closed (s k : ℕ) (i : ι) (kp : 0<k) (sk : s+k<T) (run : Run (label z B θ) s k i)
      (out : label z B θ (s+k)≠some i) : ((k+1:ℕ):ℝ)≤A*(R (s+k+1)-R s) := by
    obtain ⟨e,ei,ord⟩ := orient z base i
    have sub : Run (label z B θ) s k (e 2) := ei ▸ run
    by_cases ok : clean z B (s+k)
    · have yes := missing_last C base sk ok out
      have pay := SeparableLogisticTripleCharges.complete C kp sk sub ok (ei ▸ yes) ord
      dsimp only [A,R]
      convert pay using 1
      ring
    · exact payDirty s k (partialLength C sk.le sub) ok
  have tail (s k : ℕ) (i : ι) (sk : s+k=T) (run : Run (label z B θ) s k i) : (k:ℝ)≤K := by
    obtain ⟨e,ei,_⟩ := orient z base i
    exact partialLength C sk.le (e:=e) (ei ▸ run)
  exact SeparableLogisticTriplePartition.length _ R T az (by rw [keq];linarith only [h₁])
    one closed tail mono 0 T (by omega)

end LongTails.Proofs.SeparableLogisticTripleCount
