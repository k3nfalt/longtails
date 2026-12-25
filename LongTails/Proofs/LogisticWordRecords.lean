import LongTails.Proofs.LogisticWordTurns

open Finset
namespace LongTails.Proofs.LogisticVisits

def pad (s : Finset ℕ) (K d : ℕ) :=
  s ∪ (range (d-s.card)).image (fun i => K+i)

lemma pad_range {s : Finset ℕ} {K d : ℕ} (hs : s ⊆ range K) (hd : s.card ≤ d) :
    pad s K d ∈ powersetCard d (range (K+d)) ∧ pad s K d ∩ range K = s := by
  have sep : Disjoint s ((range (d-s.card)).image (fun i => K+i)) := by
    apply disjoint_left.mpr; intro i hi h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have := mem_range.mp (hs hi); omega
  refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact range_mono (by omega) (hs h)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [mem_range] at hj ⊢; omega
  · rw [pad,card_union_of_disjoint sep,card_image_of_injective _ (fun i j e => Nat.add_left_cancel e),
      card_range]; omega
  · ext i; simp only [pad,mem_inter,mem_union,mem_image,mem_range]
    constructor
    · rintro ⟨h|⟨j,_,e⟩,hi⟩
      · exact h
      · omega
    · exact fun h => ⟨.inl h,mem_range.mp (hs h)⟩

def prefixSum (B : Finset ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  (∑ j ∈ B.filter (· ≤ i), w j)-1

lemma prefix_lt {B : Finset ℕ} {w : ℕ → ℕ} (hw : ∀ i ∈ B, 0 < w i)
    {i j : ℕ} (hi : i ∈ B) (hj : j ∈ B) (lt : i < j) :
    prefixSum B w i < prefixSum B w j := by
  have a := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨hi,le_rfl⟩ : i ∈ B.filter (· ≤ i))
  have b : insert j (B.filter (· ≤ i)) ⊆ B.filter (· ≤ j) := by
    intro k hk; simp only [mem_insert,mem_filter] at hk ⊢
    rcases hk with rfl|h
    · exact ⟨hj,le_rfl⟩
    exact ⟨h.1,h.2.trans lt.le⟩
  have h := sum_le_sum_of_subset (f:=w) b
  rw [sum_insert (by simp [lt.not_ge])] at h
  unfold prefixSum; have := hw i hi; have := hw j hj; omega

lemma prefix_unique {B : Finset ℕ} {w v : ℕ → ℕ}
    (hw : ∀ i ∈ B, 0 < w i) (hv : ∀ i ∈ B, 0 < v i)
    (e : B.image (prefixSum B w) = B.image (prefixSum B v)) :
    ∀ i ∈ B, w i = v i := by
  have le (f g : ℕ → ℕ) (pf : ∀ i ∈ B, 0 < f i) (pg : ∀ i ∈ B, 0 < g i)
      (eg : B.image (prefixSum B f) = B.image (prefixSum B g)) (i) (hi : i ∈ B)
      (same : ∀ j, j < i → j ∈ B → f j = g j) : g i ≤ f i := by
    have h := mem_image_of_mem (prefixSum B f) hi
    rw [eg] at h
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    have ij : i ≤ j := by
      by_contra! l
      have t := prefix_lt pf hj hi l
      have h : prefixSum B f j = prefixSum B g j := by
        unfold prefixSum; congr 1
        exact sum_congr rfl (fun k hk => same k ((mem_filter.mp hk).2.trans_lt l)
          (mem_filter.mp hk).1)
      omega
    have c : prefixSum B g i ≤ prefixSum B f i := by
      rcases ij.eq_or_lt with rfl|l
      · exact eq.le
      exact (prefix_lt pg hi hj l).le.trans eq.le
    have sub : (B.filter (· ≤ i)).erase i = B.filter (· < i) := by
      ext k; by_cases h : k ∈ B <;> simp [h]; omega
    have mem : i ∈ B.filter (· ≤ i) := mem_filter.mpr ⟨hi,le_rfl⟩
    have eqs : (∑ k ∈ B.filter (· < i), f k) = ∑ k ∈ B.filter (· < i), g k :=
      sum_congr rfl (fun k hk => same k (mem_filter.mp hk).2 (mem_filter.mp hk).1)
    unfold prefixSum at c
    rw [← add_sum_erase _ f mem,← add_sum_erase _ g mem,sub,eqs] at c
    have := pf i hi; omega
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    exact le_antisymm (le v w hv hw e.symm i hi (fun j l h => (ih j l h).symm))
      (le w v hw hv e i hi ih)

abbrev Code := (ℕ × ℕ) × Finset ℕ × Finset ℕ

def library (n K J M : ℕ) : Finset Code :=
  (range 2 ×ˢ range J) ×ˢ powersetCard (n-2) (range (K+(n-2))) ×ˢ
    powersetCard (n-1) (range (M+(n-1)))

def bases (K : ℕ) (c : Code) :=
  (c.2.1 ∩ range K) ∪ (if c.1.2=0 then ∅ else {K-c.1.2})

def Reads (K M : ℕ) (read : ℕ → ℕ) (c : Code) (t : ℕ) : Prop :=
  ∃ w : ℕ → ℕ, (∀ i ∈ bases K c, 0 < w i) ∧
    (bases K c).image (prefixSum (bases K c) w) = c.2.2 ∩ range M ∧
    read (∑ j ∈ bases K c, 2^j*w j) + c.1.1 = t

lemma reads_unique {K M t u : ℕ} {read : ℕ → ℕ} {c : Code}
    (a : Reads K M read c t) (b : Reads K M read c u) : t=u := by
  obtain ⟨f,hf,ef,rfl⟩ := a
  obtain ⟨g,hg,eg,rfl⟩ := b
  rw [sum_congr (s₁:=bases K c) (f:=fun j => 2^j*f j) (g:=fun j => 2^j*g j)
    rfl (fun j hj => congrArg (2^j*·) (prefix_unique hf hg (ef.trans eg.symm) j hj))]

lemma record {n K J M t : ℕ} {read : ℕ → ℕ} {P : Finset ℕ}
    (val : read (bits P)=t ∨ read (bits P)+1=t)
    {B : Finset ℕ} (size : B.card ≤ n-1)
    (tag : ∃ (j : ℕ) (S : Finset ℕ), j < J ∧ S ⊆ range K ∧ S.card ≤ n-2 ∧
      S ∪ (if j=0 then ∅ else {K-j}) = B)
    {w : ℕ → ℕ} (pos : ∀ j ∈ B, 0 < w j) (small : ∑ j ∈ B,w j ≤ M)
    (eq : ∑ j ∈ B, 2^j*w j = bits P) :
    ∃ c ∈ library n K J M, Reads K M read c t := by
  obtain ⟨j,S,hj,sub,card,base⟩ := tag
  obtain ⟨bit,hbit,hval⟩ : ∃ b ∈ range 2, read (bits P)+b=t := by
    rcases val with h|h
    · exact ⟨0,by simp,by simpa using h⟩
    · exact ⟨1,by simp,h⟩
  let C := B.image (prefixSum B w)
  have csub : C ⊆ range M := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
    have h := (sum_le_sum_of_subset (f:=w) (filter_subset (· ≤ l) B)).trans small
    have := pos l hl
    have lo := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hl,le_rfl⟩ : l ∈ B.filter (· ≤ l))
    rw [mem_range]; unfold prefixSum; omega
  obtain ⟨s1,s2⟩ := pad_range sub card
  obtain ⟨c1,c2⟩ := pad_range csub (card_image_le.trans size)
  let c : Code := ((bit,j),pad S K (n-2),pad C M (n-1))
  have e : bases K c = B := by simp only [bases,c,s2,base]
  refine ⟨c,mem_product.mpr ⟨mem_product.mpr ⟨hbit,mem_range.mpr hj⟩,mem_product.mpr ⟨s1,c1⟩⟩,w,?_⟩
  rw [e,eq]
  exact ⟨pos,c2.symm,hval⟩

end LongTails.Proofs.LogisticVisits
