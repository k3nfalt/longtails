import LongTails.Proofs.MeanLogisticFrame

open LongTails.Setups.SeparableLogisticLossGDExpectation

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params}

abbrev Pose := Fin 4 × Bool × (Fin 4 → Bool)

lemma poses : Fintype.card Pose = 128 := by
  simp [Pose]

def axis (hp : spec.valid p) (j : Fin 4) (b : Bool) : Fin 4 ↪ Fin p.d :=
  let n4 : 4 ≤ (p.d:ℕ) := le_trans (le_trans (by decide : 4 ≤ 5) hp.1.1) hp.2
  let perm := if b then Equiv.swap (1:Fin 4) 3 else Equiv.refl _
  (perm.trans (Equiv.swap 2 j)).toEmbedding.trans (Fin.castLEEmb n4)

def frame (hp : spec.valid p) (i : Pose) : Frame p where
  e := axis hp i.1 i.2.1
  s j := if i.2.2 j then 1 else -1
  unit j := by split <;> norm_num

structure Oriented (f : Frame p) (w : Point p) : Prop where
  hx : f.coord w 0 ≤ 0
  hy : 0 ≤ f.coord w 1
  hz : f.coord w 2 ≤ f.coord w 0
  hu : f.coord w 3 ≤ 0
  large : f.coord w 1 ≤ -f.coord w 2
  side : -f.coord w 3 ≤ f.coord w 1

lemma orient (hp : spec.valid p) (w : Point p) : ∃ i : Pose, Oriented (frame hp i) w := by
  let n4 : 4 ≤ (p.d:ℕ) := le_trans (le_trans (by decide : 4 ≤ 5) hp.1.1) hp.2
  let f := fun i : Fin 4 => |w (Fin.castLEEmb n4 i)|
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have e : ∃ b : Bool, |w (axis hp j b 3)| ≤ |w (axis hp j b 1)| := by
    rcases le_total (f (Equiv.swap 2 j 3)) (f (Equiv.swap 2 j 1)) with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,by simpa [axis,f] using h⟩
  obtain ⟨b, hb⟩ := e
  let u := fun k => w (axis hp j b k)
  have h (k : Fin 4) : |u k| ≤ |u 2| := by
    cases b
    · simpa [u, axis, f] using hj (Equiv.swap 2 j k) (Finset.mem_univ _)
    · simpa [u, axis, f, Equiv.swap_apply_def] using
        hj (Equiv.swap 2 j (Equiv.swap 1 3 k)) (Finset.mem_univ _)
  let s (k : Fin 4) := decide (if k = 1 then 0 ≤ u k else u k ≤ 0)
  let i : Pose := (j,b,s)
  have he (k : Fin 4) : (frame hp i).coord w k = if k = 1 then |u k| else -|u k| := by
    change (if s k then (1:ℝ) else -1) * u k = _
    by_cases hk : k = 1
    · by_cases ht : 0 ≤ u k
      · subst k; simp [s,ht,abs_of_nonneg ht]
      · subst k; simp [s,ht,abs_of_neg (lt_of_not_ge ht)]
    · by_cases ht : u k ≤ 0
      · simp [s,hk,ht,abs_of_nonpos ht]
      · simp [s,hk,ht,abs_of_pos (lt_of_not_ge ht)]
  change |u 3| ≤ |u 1| at hb
  refine ⟨i, ?_⟩
  constructor <;> simp [he, h, hb]

end

end LongTails.Proofs.MeanLogistic
