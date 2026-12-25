import LongTails.Proofs.LogisticWordRecords

open Finset
namespace LongTails.Proofs.LogisticVisits

lemma masks {P : Finset ℕ} {K M J n t : ℕ} {read : ℕ → ℕ}
    (sub : P ⊆ range K) (val : read (bits P)=t ∨ read (bits P)+1=t)
    {A : Finset ℝ} {z : ℝ} (hz : z ∈ A) (sz : A.card ≤ n-1) (jp : 0 < J)
    {m : ℝ} {W D : ℕ → ℝ}
    (ages : ∀ i ∈ P, D i ∈ A) (top : ∀ i ∈ P, D i = z → K-i < J)
    (dp : ∀ i ∈ P, 0 < D i) (dw : ∀ i ∈ P, D i ≤ W i)
    (lo : ∀ i ∈ P, 2^i*m ≤ W i) (hi : ∀ i ∈ P, W i < 2^(i+1)*m)
    (small : (∑ i ∈ P,2*(W i/D i)) ≤ (M:ℝ)) :
    ∃ c ∈ library n K J M, Reads K M read c t := by
  classical
  have ex (a : ℝ) : ∃ l : ℕ, a ∈ P.image D →
      l ∈ P ∧ D l = a ∧ ∀ i ∈ P, D i = a → l ≤ i := by
    by_cases h : a ∈ P.image D
    · obtain ⟨i,hi,e⟩ := mem_image.mp h
      have ne : (P.filter (fun j => D j=a)).Nonempty := ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
      exact ⟨_,fun _ => ⟨(mem_filter.mp (min'_mem _ ne)).1,(mem_filter.mp (min'_mem _ ne)).2,
        fun j hj he => min'_le _ _ (mem_filter.mpr ⟨hj,he⟩)⟩⟩
    exact ⟨0,fun g => False.elim (h g)⟩
  choose l hl using ex
  let f := fun i => l (D i)
  let B := P.image f
  have hB : B = (P.image D).image l := by simp [B,f,image_image,Function.comp_def]
  have base (i) (h : i ∈ P) : f i ∈ P ∧ D (f i)=D i ∧ f i ≤ i := by
    obtain ⟨a,b,c⟩ := hl _ (mem_image_of_mem D h)
    exact ⟨a,b,c i h rfl⟩
  have sb : B ⊆ range K := by
    intro j h; obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact sub (base i hi).1
  have sa : P.image D ⊆ A := image_subset_iff.mpr ages
  have size : B.card ≤ n-1 := by rw [hB]; exact card_image_le.trans ((card_le_card sa).trans sz)
  let w := fun j => ∑ i ∈ P with f i=j, (2:ℕ)^(i-f i)
  have pos (j) (hj : j ∈ B) : 0 < w j := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp hj
    exact lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^(i-f i))
      (single_le_sum (f:=fun k => (2:ℕ)^(k-f k)) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨hi,eq⟩ : i ∈ P.filter (fun k => f k=j)))
  have ms (i) (hi' : i ∈ P) : (2:ℝ)^(i-f i) ≤ 2*(W i/D i) := by
    obtain ⟨a,e,le⟩ := base i hi'
    have hh := (dw (f i) a).trans (hi _ a).le
    rw [e,pow_succ] at hh
    rw [← mul_div_assoc,le_div_iff₀ (dp i hi')]
    calc
      _ ≤ 2^(i-f i)*(2^(f i)*2*m) := by gcongr
      _ = 2*(2^i*m) := by
        rw [show 2^(i-f i)*(2^(f i)*2*m) = 2*(2^(i-f i)*2^(f i)*m) by ring,
          ← pow_add,Nat.sub_add_cancel le]
      _ ≤ _ := by gcongr; exact lo _ hi'
  have sum : ∑ j ∈ B,w j ≤ M := by
    unfold w
    rw [sum_fiberwise_of_maps_to (fun i h => mem_image_of_mem f h)]
    exact_mod_cast (sum_le_sum ms).trans small
  have eq : ∑ j ∈ B,(2:ℕ)^j*w j = bits P := by
    unfold w
    rw [bits,← sum_fiberwise_of_maps_to (fun i (h : i ∈ P) => (mem_image_of_mem f h : f i ∈ B))
      (fun i => (2:ℕ)^i)]
    apply sum_congr rfl; intro j _
    rw [mul_sum]; apply sum_congr rfl; intro i hi'
    obtain ⟨a,rfl⟩ := mem_filter.mp hi'
    rw [← pow_add,Nat.add_sub_of_le (base _ a).2.2]
  apply record val size _ pos sum eq
  have bound : ((P.image D).erase z).card ≤ n-2 := by
    have h := card_le_card (erase_subset_erase z sa)
    rw [card_erase_of_mem hz] at h
    omega
  by_cases h : z ∈ P.image D
  · obtain ⟨p,e,_⟩ := hl z h
    have lt := mem_range.mp (sub p)
    refine ⟨K-l z,((P.image D).erase z).image l,top _ p e,
      fun i hi' => sb (by rw [hB]; exact image_mono l (erase_subset _ _) hi'),
      card_image_le.trans bound,?_⟩
    rw [ite_eq_right (by omega : K-l z ≠ 0),show K-(K-l z)=l z by omega,hB,
      union_comm,singleton_union,← image_insert,insert_erase h]
  · refine ⟨0,B,jp,sb,?_,by simp⟩
    rw [erase_eq_of_notMem h] at bound
    rw [hB]; exact card_image_le.trans bound

end LongTails.Proofs.LogisticVisits
