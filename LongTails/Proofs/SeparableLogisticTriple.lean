import LongTails.Proofs.SeparableLogisticLastTouch

namespace LongTails.Proofs.SeparableLogisticTriple

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Triple (i j k : ι) : Prop where
  ij : i≠j
  ik : i≠k
  jk : j≠k
  all : Finset.univ={i,j,k}

lemma complete {i j : ι} (h : i≠j) (hn : Fintype.card ι=3) : ∃ k,Triple i j k := by
  have hc : ({i,j}:Finset ι).card=2 := by simp [h]
  have hdiff : (Finset.univ \ {i,j}:Finset ι).card=1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,hn,hc]
  obtain ⟨k,hk⟩ := Finset.card_eq_one.mp hdiff
  have hk' : k ∈ (Finset.univ \ {i,j}:Finset ι) := hk ▸ Finset.mem_singleton_self _
  have hk'' := (Finset.mem_sdiff.mp hk').2
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk''
  refine ⟨k,h,Ne.symm hk''.1,Ne.symm hk''.2,?_⟩
  ext l
  simp only [Finset.mem_univ,true_iff,Finset.mem_insert,Finset.mem_singleton]
  by_cases hl : l=i ∨ l=j
  · tauto
  · have hm : l∈Finset.univ \ ({i,j}:Finset ι) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simpa using hl⟩
    exact Or.inr (Or.inr (Finset.mem_singleton.mp (hk ▸ hm)))

lemma Triple.swap {i j k : ι} (C : Triple i j k) : Triple j i k := by
  refine ⟨C.ij.symm,C.jk,C.ik,?_⟩
  rw [C.all,Finset.insert_comm]

lemma Triple.sum {i j k : ι} (C : Triple i j k) {A : Type*} [AddCommMonoid A] (f : ι → A) :
    (∑ l,f l)=f i+f j+f k := by rw [C.all]; simp [C.ij,C.ik,C.jk,add_assoc]

lemma Triple.partialSum {i j k : ι} (C : Triple i j k) {A : Type*} [AddCommMonoid A] (f : ι → A) :
    (∑ l∈Finset.univ.erase k,f l)=f i+f j := by
  have he : Finset.univ.erase k=({i,j}:Finset ι) := by
    rw [C.all]; ext l; simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]; grind [C.ik,C.jk]
  rw [he]; simp [C.ij]

noncomputable def score (x : ι → E) (B : ℝ) (t : ℕ) (l : ι) := ⟪point x B t,x l⟫

lemma Triple.update {i j k : ι} (C : Triple i j k) (x : ι → E) (B : ℝ) (t : ℕ) (l : ι) :
    score x B (t+1) l=score x B t l+weight x B t i*⟪x i,x l⟫+
      weight x B t j*⟪x j,x l⟫+weight x B t k*⟪x k,x l⟫ := by
  change ⟪point x B t+∑ l,weight x B t l • x l,x l⟫=_
  rw [inner_add_left,sum_inner]
  simp only [real_inner_smul_left]
  rw [C.sum]; dsimp only [score]; ring

lemma Triple.form {i j k : ι} (C : Triple i j k) (x : ι → E) (B : ℝ) (t : ℕ) :
    point x B t=coeff x B t i • x i+coeff x B t j • x j+coeff x B t k • x k := by rw [point_eq,C.sum]

lemma Triple.first {i j k : ι} (C : Triple i j k) (x : ι → E) (B : ℝ) (l : ι) :
    score x B 1 l=⟪x i+x j+x k,x l⟫/2 := by
  rw [C.update x B 0 l]; simp [score,point,weight,inner_add_left]; ring

omit [DecidableEq ι] in
lemma initial_weight (x : ι → E) (B : ℝ) (t : ℕ) (ht : 1≤t) (i : ι) : 1/2≤coeff x B t i := by
  have h := coeff_mono x B i ht
  simpa [coeff,weight,point] using h

omit [DecidableEq ι] in
lemma cold (x : ι → E) {B θ δ : ℝ} (hB : 0<B) (hθ : 0<θ) (he : 1/(B*θ)≤δ)
    (t : ℕ) (l : ι) (h : δ<score x B t l) : weight x B t l≤θ :=
  le_of_not_ge fun hh => h.not_ge ((margin_touched x hB hθ t l hh).trans he)

end LongTails.Proofs.SeparableLogisticTriple
