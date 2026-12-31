import LongTails.Proofs.PowerMarginOrbitBit

open Finset Real
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginOrbit
open DuelingBinaryTesting

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
  {X : Set (ι → α)} {B : ℝ} {f g : (ι → α) → ℝ}

def Fund (B : ℝ) (X : Set (ι → α)) (f : (ι → α) → ℝ) :=
  ∃ g, pressure g ≤ B ∧ ∀ x ∈ X, f x ≤ g x

omit [Nonempty α] in
lemma Fund.mono (h : Fund B X g) (he : ∀ x ∈ X, f x ≤ g x) : Fund B X f := by
  obtain ⟨g',h',hg'⟩ := h
  exact ⟨g',h',fun x hx => (he x hx).trans (hg' x hx)⟩

lemma Fund.announce {J : Type} [Fintype J] (i : ι) (l : α → J)
    (p : J → ℝ) (hp : ∀ j, 0 < p j) (ht : ∑ j, p j = 1)
    (F : J → (ι → α) → ℝ)
    (hf : ∀ j, Fund B {x ∈ X | l (x i) = j} (F j))
    (he : ∀ x ∈ X, f x ≤ F (l (x i)) x + 2*log (p (l (x i)))) : Fund B X f := by
  unfold Fund at hf
  choose G hG h using hf
  let H (x : ι → α) := G (l (x i)) x + 2*log (p (l (x i)))
  refine ⟨H,?_,fun x hx => (he x hx).trans (add_le_add (h _ x ⟨hx,rfl⟩) le_rfl)⟩
  refine (unary H i l G p hp ht fun _ => rfl).trans ?_
  exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hG j) (hp j).le).trans_eq
    (by rw [←sum_mul,ht,one_mul])

omit [Nonempty α] in
lemma pressure_mix {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    pressure (fun x => mix p (f x) (g x)) ≤ mix p (pressure f) (pressure g) := by
  unfold pressure mix
  simp only [mul_sum]
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  have he : M (fun a => p*f a + (1-p)*g a) x = p*M f x+(1-p)*M g x := by
    simp only [M,expect_add_distrib,←mul_expect]
  rw [he]
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hp.1 (sub_nonneg.mpr hp.2)
    (by ring : p+(1-p)=1)

lemma mix_mono' {p s t b c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hs : s ≤ b) (ht : t ≤ c) : mix p s t ≤ mix p b c :=
  add_le_add (mul_le_mul_of_nonneg_left hs hp.1) (mul_le_mul_of_nonneg_left ht
    (sub_nonneg.mpr hp.2))

lemma mix_cap {p s t : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hs : s ≤ B) (ht : t ≤ B) :
    mix p s t ≤ B :=
  (mix_mono' hp hs ht).trans_eq (by unfold mix; ring)

omit [Nonempty α] in
lemma Fund.random {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hf : Fund B X f) (hg : Fund B X g) :
    Fund B X (fun a => mix p (f a) (g a)) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hd⟩ := hg
  exact ⟨_,(pressure_mix hp).trans (mix_cap hp hF hG),
    fun a ha => mix_mono' hp (he a ha) (hd a ha)⟩

lemma Fund.test (S : Finset ι) {p : (ι → α) → ℝ} {r q : ℝ}
    (hq : q ∈ Set.Icc (1/4:ℝ) (3/4)) (hr : 0 ≤ r) (hs : ∀ a, |p a-q| ≤ r)
    (hd : ∀ a b : ι → α, (∀ j ∈ S, a j = b j) → p a = p b)
    (ht : r*3^S.card ≤ 1/4)
    (hf : Fund B X f) (hg : Fund B X g) :
    Fund B X (fun a => mix (p a) (f a) (g a)-8*(r*3^S.card)^2) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  have hq' : q ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hq.1],by linarith [hq.2]⟩
  have hl := (le_mul_of_one_le_right hr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=S.card))).trans ht
  have h' (a) : p a ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hs a)
    exact ⟨by linarith [hq.1],by linarith [hq.2]⟩
  exact ⟨_,(binary S F G hq hr hs hd ht).trans (mix_cap hq' hF hG),
    fun a ha => sub_le_sub (mix_mono' (h' a) (he a ha) (hg a ha)) le_rfl⟩

end LongTails.Proofs.PowerMarginOrbit
