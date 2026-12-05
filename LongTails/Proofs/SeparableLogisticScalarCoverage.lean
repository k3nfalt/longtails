import LongTails.Proofs.SeparableLogisticScalarChunks

namespace LongTails.Proofs.SeparableLogisticScalarCoverage

open SeparableLogisticScalarChunks SeparableLogisticScalarTails

noncomputable def cell {a:ℕ→ℝ} {N:ℕ} {b:ℝ} (Q:Partition a N b) (i:ℕ) :=
  if hi:i<N then Classical.choose (owner a Q hi) else Q.length

lemma inside {a:ℕ→ℝ} {N i:ℕ} {b:ℝ} (Q:Partition a N b) (hi:i<N) :
    cell Q i<Q.length ∧ i∈Finset.Ico (Q.stop (cell Q i)) (Q.stop (cell Q i+1)) := by
  rw [cell,dite_eq_left hi]
  have h:=Classical.choose_spec (owner a Q hi)
  exact ⟨h.1,Finset.mem_Ico.mpr h.2⟩

def usable {a:ℕ→ℝ} {N:ℕ} {b:ℝ} (Q:Partition a N b) (i t:ℕ) :=
  let j:=cell Q i
  1024*b≤mass a (Q.stop j) (Q.stop (j+1)) ∧ Q.stop (j+1)≤t ∧ ∀k∈Finset.Ico (Q.stop j) (Q.stop (j+1)),a k≤256*b

lemma bin {J:ℕ} {x:ℝ} (one:1≤x) (hi:x<(2:ℝ)^J) :
    ∃k<J,(2:ℝ)^k≤x ∧ x<2*(2:ℝ)^k := by
  classical
  have ex:∃k:ℕ,x<(2:ℝ)^k:=⟨J,hi⟩
  let k:=Nat.find ex
  have top:x<(2:ℝ)^k:=Nat.find_spec ex
  have le:k≤J:=Nat.find_min' ex hi
  have kp:0<k:=by
    by_contra! neg
    have z:k=0:=by omega
    rw [z,pow_zero] at top
    linarith
  have idx:k-1+1=k:=by omega
  refine ⟨k-1,by omega,le_of_not_gt (Nat.find_min ex (m:=k-1) (by omega)),?_⟩
  rwa [←idx,pow_succ,mul_comm] at top

noncomputable def used {a:ℕ→ℝ} {N:ℕ} {b:ℝ} (Q:Partition a N b) (t:ℕ) : Finset ℕ := by
  classical exact (Finset.range t).filter (fun i=>usable Q i t)

noncomputable def lastSmall (a v:ℕ→ℝ) (t k:ℕ) :=
  (tail a t ((2:ℝ)^k)).filter (fun i=>a i*v i≤4)

noncomputable def barrierTail (a:ℕ→ℝ) (t:ℕ) (jk:Fin t×ℕ) :=
  if 256*(2:ℝ)^jk.2<a jk.1 then tail a jk.1 ((2:ℝ)^jk.2) else ∅

lemma counting {ι κ:Type*} [Fintype κ] (S:Finset ι) (pieces:κ→Finset ι) (w:ι→ℝ) (wn:∀i,0≤w i)
    (covered:∀i∈S,∃k,i∈pieces k) : (∑i∈S,w i)≤∑k,∑i∈pieces k,w i := by
  classical
  have per i (hi:i∈S):w i≤∑k,if i∈pieces k then w i else 0 := by
    obtain ⟨k,hk⟩:=covered i hi
    calc
      w i = (if i∈pieces k then w i else 0) := (ite_eq_left hk).symm
      _ ≤ _ := Finset.single_le_sum (s:=Finset.univ)
        (fun (j:κ) _=>show 0≤(if i∈pieces j then w i else 0) by split <;> first | exact wn i | rfl) (Finset.mem_univ k)
  apply (Finset.sum_le_sum per).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  rw [←Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun i hi=>(Finset.mem_filter.mp hi).2) (fun i _ _=>wn i)

end LongTails.Proofs.SeparableLogisticScalarCoverage
