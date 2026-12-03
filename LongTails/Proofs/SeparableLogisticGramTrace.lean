import LongTails.Proofs.SeparableLogisticGramInverse

open LongTails.Proofs.SeparableLogisticGramInverse

namespace LongTails.Proofs.SeparableLogisticGramTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

structure Kernel (K : ι → ι → ℝ) (s a B d D E : ℝ) : Prop where
  gap : 0 < s
  gap_le : s ≤ 1
  cross_pos : 0 < a
  scale : 0 < B
  threshold : 0 < d
  error : 0 ≤ D
  error_le : D ≤ 1/4
  nonneg : ∀ i j, 0 ≤ K i j
  zero : ∀ i, K i i = 0
  symm : ∀ i j, K i j=K j i
  sum : ∀ i, ∑ j ∈ Finset.univ.erase i,K i j = 1-s
  minor : ∀ i j, i ≠ j → a ≤ K i j
  shift : E=Real.log (2/d)/B
  shift_le : E ≤ d/2
  tail : Real.exp (-(B*(a*d/4))) ≤ D
  room : D ≤ a*d/4
  active_lip : 8 ≤ B*d*s
  other_lip : 4*B*D ≤ 1

def Feasible (v : ι → ℝ) : Prop := (∀ i, 0 ≤ v i) ∧ ∑ i,v i ≤ 1/4

def Edge (K : ι → ι → ℝ) (B d D E : ℝ) (j : ι) (v w : ι → ℝ) : Prop :=
  let q := fun i => Real.sigmoid (-(B*w i))
  (∀ i, w i=v i-q i+off K q i) ∧ d/2 ≤ q j ∧ v j-E ≤ q j ∧
    (∀ i, i ≠ j → q i ≤ D) ∧ Feasible w

inductive Walk (K : ι → ι → ℝ) (B d D E : ℝ) : List ι → (ι → ℝ) → (ι → ℝ) → Prop
  | nil (v) : Walk K B d D E [] v v
  | cons {l i v u w} : Edge K B d D E i v u → Walk K B d D E l u w → Walk K B d D E (i::l) v w

variable {K : ι → ι → ℝ} {s a B d D E : ℝ}

lemma sum_off (h : Kernel K s a B d D E) (q : ι → ℝ) :
    ∑ i,off K q i=(1-s)*∑ i,q i := by
  have hfull (i : ι) : off K q i=∑ j,K i j*q j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [off,h.zero]
  simp_rw [hfull]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [h.symm _ i]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),h.zero,add_zero,h.sum]

lemma edge_exists (h : Kernel K s a B d D E) {v : ι → ℝ} (hv : Feasible v) (j : ι) (hj : d ≤ v j) :
    ∃ w, Edge K B d D E j v w := by
  have ht := (Finset.single_le_sum (fun k _ => hv.1 k) (Finset.mem_univ j)).trans hv.2
  obtain ⟨q,hq,hlo,_,hghost,hpos⟩ := inverse K v j h.gap h.gap_le h.cross_pos h.scale h.threshold h.error
    hv.1 hj (by linarith [h.error_le]) h.nonneg (fun i => (h.sum i).le) (h.minor · j) h.shift
    h.shift_le h.tail h.room h.active_lip h.other_lip
  let w := fun i => v i-q i+off K q i
  have he : (fun i => Real.sigmoid (-(B*w i)))=q := funext fun i => (hq i).symm
  refine ⟨w,?_⟩
  unfold Edge
  dsimp only
  rw [he]
  have he' (i : ι) : Real.sigmoid (-(B*w i))=q i := congrFun he i
  simp_rw [he']
  refine ⟨fun _ => rfl,by linarith [h.shift_le],hlo,hghost,hpos,?_⟩
  dsimp only [w]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,sum_off h]
  have hqp (i : ι) : 0 ≤ q i := by rw [hq i]; exact Real.sigmoid_nonneg _
  have hmass : 0 ≤ ∑ i,q i := Finset.sum_nonneg (fun i _ => hqp i)
  nlinarith [hv.2,mul_nonneg h.gap.le hmass]

lemma edge_keep (h : Kernel K s a B d D E) {v w : ι → ℝ} {j i : ι}
    (e : Edge K B d D E j v w) (hi : i ≠ j) : v i-D ≤ w i := by
  rw [e.1 i]
  have hp : 0 ≤ off K (fun k => Real.sigmoid (-(B*w k))) i :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (h.nonneg i k) (Real.sigmoid_nonneg _))
  linarith [e.2.2.2.1 i hi]

lemma edge_gain (h : Kernel K s a B d D E) {v w : ι → ℝ} {j i : ι}
    (e : Edge K B d D E j v w) (hi : i ≠ j) : v i+K i j*(v j-E)-D ≤ w i := by
  let q := fun k => Real.sigmoid (-(B*w k))
  have ho := off_lower K q h.nonneg (fun k => Real.sigmoid_nonneg _) i j hi.symm
  have hh := mul_le_mul_of_nonneg_left e.2.2.1 (h.nonneg i j)
  have h' := e.1 i
  change w i=v i-q i+off K q i at h'
  change _ ≤ K i j*q j at hh
  have hg := e.2.2.2.1 i hi
  change q i ≤ D at hg
  linarith

lemma append {l m : List ι} {u v w : ι → ℝ}
    (h : Walk K B d D E l u v) (h' : Walk K B d D E m v w) : Walk K B d D E (l++m) u w := by
  induction h with
  | nil => exact h'
  | cons e _ ih => exact .cons e (ih h')

lemma untouched (h : Kernel K s a B d D E) {l : List ι} {v w : ι → ℝ}
    (q : Walk K B d D E l v w) (i : ι) (hi : i ∉ l) : v i-(l.length : ℝ)*D ≤ w i := by
  induction q with
  | nil => simp
  | @cons l j v u w e _ ih =>
    have hp : i ≠ j ∧ i ∉ l := by simpa using hi
    have hh := ih hp.2
    simp only [List.length_cons,Nat.cast_succ]
    linarith [edge_keep h e hp.1]

end LongTails.Proofs.SeparableLogisticGramTrace
