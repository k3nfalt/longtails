import LongTails.Proofs.LogisticWordRecords

open Finset
namespace LongTails.Proofs.LogisticVisits

lemma masks {P : Finset ℕ} {K n : ℕ} (sub : P ⊆ range K)
    {A : Finset ℝ} (sz : A.card ≤ n) {m M : ℝ} {W D : ℕ → ℝ}
    (ages : ∀ i ∈ P, D i ∈ A)
    (dp : ∀ i ∈ P, 0 < D i) (dw : ∀ i ∈ P, D i ≤ W i)
    (lo : ∀ i ∈ P, 2^i*m ≤ W i) (hi : ∀ i ∈ P, W i < 2^(i+1)*m)
    (small : (∑ i ∈ P,2*(W i/D i)) ≤ M) :
    bits P ∈ records (2*n) (K+⌊M⌋₊) true := by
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
  have size : B.card ≤ n := by rw [hB]; exact card_image_le.trans ((card_le_card sa).trans sz)
  let w := fun j => ∑ i ∈ P with f i=j, (2:ℕ)^(i-f i)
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
  have sum : ∑ j ∈ B,w j ≤ ⌊M⌋₊ := by
    apply Nat.le_floor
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
  simpa only [Nat.sub_zero,eq] using record size
    (s:=0) (K:=K) (fun i h => ⟨Nat.zero_le _,(mem_range.mp (sb h)).le⟩) sum

end LongTails.Proofs.LogisticVisits
