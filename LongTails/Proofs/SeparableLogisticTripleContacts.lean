import LongTails.Proofs.SeparableLogisticTripleTour
import LongTails.Proofs.SeparableLogisticTriplePartition

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticTripleContacts

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticCoverage
open SeparableLogisticTrajectory

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g : ℝ}

def time (s : ℕ) := 1+2*s

def clean (z : Rows x g) (B : ℝ) (s : ℕ) :=
  ∀ t,time s≤t → t<time (s+1) → ∀ i,0≤z.score B t i

noncomputable def seen (x : ι→E) (B θ : ℝ) (s : ℕ) :=
  touch x B θ (time s) ∪ touch x B θ (time s+1)

lemma mem_seen (x : ι→E) (B θ : ℝ) (s : ℕ) (i : ι) :
    i∈seen x B θ s ↔ ∃ t,time s≤t ∧ t<time (s+1) ∧ i∈touch x B θ t := by
  simp only [seen,Finset.mem_union]
  constructor
  · rintro (h|h)
    · exact ⟨_,le_rfl,by unfold time;omega,h⟩
    · exact ⟨_,by omega,by unfold time;omega,h⟩
  · rintro ⟨t,lo,hi,h⟩
    have u : t=time s ∨ t=time s+1 := by unfold time at *;omega
    rcases u with rfl|rfl <;> tauto

noncomputable def label (z : Rows x g) (B θ : ℝ) (s : ℕ) : Option ι := by
  classical
  exact if h : clean z B s ∧ ∃ i,i∉seen x B θ s then some (Classical.choose h.2) else none

lemma of_label (z : Rows x g) (B θ : ℝ) {j : ℕ} {i : ι} (h : label z B θ j=some i) :
    clean z B j ∧ i∉seen x B θ j := by
  classical
  unfold label at h
  split at h
  next yes => exact ⟨yes.1,(Option.some.inj h) ▸ Classical.choose_spec yes.2⟩
  next => contradiction

lemma of_none (z : Rows x g) (B θ : ℝ) {j : ℕ} (h : label z B θ j=none) :
    (¬clean z B j) ∨ ∀ i,i∈seen x B θ j := by
  classical
  unfold label at h
  split at h
  next => contradiction
  next no => push Not at no;by_cases ok : clean z B j
             · exact Or.inr (no ok)
             · exact Or.inl ok

lemma orient (z : Rows x g) (base : Fin 3≃ι) (i : ι) :
    ∃ e : Fin 3≃ι,e 2=i ∧ ⟪z.e (e 2),z.e (e 0)⟫≤⟪z.e (e 2),z.e (e 1)⟫ := by
  classical
  let p := base.trans (Equiv.swap (base 2) i)
  have eq : p 2=i := Equiv.swap_apply_left ..
  by_cases h : ⟪z.e (p 2),z.e (p 0)⟫≤⟪z.e (p 2),z.e (p 1)⟫
  · exact ⟨p,eq,h⟩
  let e := (Equiv.swap (0:Fin 3) 1).trans p
  have u : e 2=p 2 := by dsimp only [e,Equiv.trans_apply];rw [Equiv.swap_apply_of_ne_of_ne] <;> decide
  have v : e 0=p 1 := by dsimp only [e,Equiv.trans_apply];rw [Equiv.swap_apply_left]
  have w : e 1=p 0 := by dsimp only [e,Equiv.trans_apply];rw [Equiv.swap_apply_right]
  exact ⟨e,u.trans eq,by rw [u,v,w];exact le_of_not_ge h⟩

omit [Fintype ι] in
lemma others (e : Fin 3≃ι) (A : Finset ι) (notOne : ∀ i,¬A⊆{i})
    (miss : e 2∉A) {j : Fin 3} (ne : j≠2) : e j∈A := by
  by_contra bad
  let k : Fin 3 := if j=0 then 1 else 0
  apply notOne (e k)
  intro i hi
  obtain ⟨r,rfl⟩ := e.surjective i
  fin_cases j <;> fin_cases r <;> simp_all [k]

omit [DecidableEq ι] in
lemma dirty (z : Rows x g) (B : ℝ) (hg : 0<g) (bp : 0<B) (s : ℕ) (D : ¬ clean z B s) :
    1/2 ≤ total x B (time (s+1))-total x B (time s) := by
  classical
  unfold clean at D
  push Not at D
  obtain ⟨t,lo,top,i,neg⟩ := D
  have score : ⟪point x B t,x i⟫<0 := by
    rw [z.decomp i,real_inner_smul_right];exact mul_neg_of_pos_of_neg (hg.trans_le (z.len i).1) neg
  have w : 1/2≤weight x B t i := by
    change 1/2≤Real.sigmoid (-(B*⟪point x B t,x i⟫))
    rw [one_div,←Real.sigmoid_zero]
    exact Real.sigmoid_monotone (by nlinarith only [mul_neg_of_pos_of_neg bp score])
  have sum := Finset.single_le_sum (f:=weight x B t) (fun i _ => Real.sigmoid_nonneg _) (Finset.mem_univ i)
  have h := total_mono x B (show t+1≤time (s+1) by omega)
  rw [total_succ] at h
  linarith only [w,sum,h,total_mono x B lo]

end LongTails.Proofs.SeparableLogisticTripleContacts
