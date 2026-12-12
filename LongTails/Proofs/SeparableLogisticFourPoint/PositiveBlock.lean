import LongTails.Proofs.SeparableLogisticFourPoint.PositiveRails

namespace LongTails.Proofs.SeparableLogisticBlockShooting

open Set

def slot (K i : ℕ) := i%(K+1)
def length (K i : ℕ) := if slot K i=K then 5 else 2

lemma slot_succ (K i : ℕ) :
    slot K (i+1)=(if slot K i=K then 0 else slot K i+1) := by
  have bound : slot K i<K+1 := Nat.mod_lt _ (by omega)
  conv_lhs => unfold slot; rw [Nat.add_mod]
  by_cases zero : K=0
  · subst K;simp [slot,Nat.mod_one]
  have one : 1%(K+1)=1 := Nat.mod_eq_of_lt (by omega)
  rw [one];change (slot K i+1)%(K+1)=_
  split_ifs with eq
  · simp [eq]
  · exact Nat.mod_eq_of_lt (by omega)

lemma slot_bound (K i : ℕ) : slot K i≤K := by
  have h := Nat.mod_lt i (show 0<K+1 by omega)
  exact Nat.lt_succ_iff.mp h

lemma slot_length (K i : ℕ) : 2≤length K i ∧ length K i≤5 := by
  unfold length;split_ifs <;> omega

lemma elapsed_lower (K N : ℕ) : 2*N≤elapsed (length K) N := by
  induction N with
  | zero => simp [elapsed]
  | succ N ih =>
    rw [elapsed];have q:=(slot_length K N).1;omega

lemma rail_mem {δ : ℝ} {K j : ℕ} (dp : 0<δ) (lim : (K:ℝ)*δ∈Icc (6/25:ℝ) (13/50))
    (bound : j≤K) {z : ℝ} (inside : z∈Icc (0:ℝ) 1) :
    rail δ j z∈Icc (loRail δ j) (hiRail δ j) ∧ rail δ j z∈Icc (δ/50) (3*δ/10) := by
  obtain ⟨a,b,c,d,_⟩:=rail_bounds dp lim bound
  have q:=mix_range (show loRail δ j≤hiRail δ j by linarith only [b,c,dp]) inside
  exact ⟨q,⟨a.trans q.1,q.2.trans d⟩⟩

end LongTails.Proofs.SeparableLogisticBlockShooting
