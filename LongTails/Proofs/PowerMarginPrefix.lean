import LongTails.Proofs.PowerMarginPayout

open Finset

namespace LongTails.Proofs.PowerMarginPrefix

abbrev Tape (n : ℕ) := Fin n → Bool

variable {n : ℕ} {α : Type*}

def Same (k : ℕ) (t u : Tape n) := ∀ j : Fin n, j.val < k → t j = u j

def Past (k : ℕ) (f : Tape n → α) := ∀ t u, Same k t u → f t = f u

lemma Same.mono {k l : ℕ} (h : k ≤ l) {t u : Tape n} (he : Same l t u) :
    Same k t u := fun i hi => he i (hi.trans_le h)

lemma Past.mono {k l : ℕ} (h : k ≤ l) {f : Tape n → α} (hf : Past k f) :
    Past l f := fun t u he => hf t u (he.mono h)

lemma finish (f : Tape n → α) : Past n f := by
  intro t u h
  exact congrArg f (funext (fun i => h i i.isLt))

noncomputable def toggle (i : Fin n) (t : Tape n) : Tape n :=
  fun j => if i=j then !(t j) else t j

lemma stable (i : Fin n) (t : Tape n) : Same i t (toggle i t) := by
  intro j hj
  simp [toggle,show i ≠ j by omega]

noncomputable def swap (i : Fin n) : Equiv.Perm (Tape n) :=
  Function.Involutive.toPerm (toggle i) (by
    intro t; funext j; unfold toggle; split <;> simp)

structure Trial (n : ℕ) where
  p : Fin n → Tape n → Bool → ℝ
  nonneg : ∀ i t b, 0 ≤ p i t b
  sum : ∀ i t, p i t true + p i t false = 1
  known : ∀ i : Fin n, Past i (p i)

namespace Trial

variable (T : Trial n)

noncomputable def mass (k : ℕ) (t : Tape n) :=
  ∏ i : Fin n, if i.val < k then T.p i t (t i) else 1/2

lemma pos (k : ℕ) (t : Tape n) : 0 ≤ T.mass k t :=
  prod_nonneg (fun i _ => ite_nonneg (T.nonneg _ _ _) (by norm_num))

lemma seen (k : ℕ) : Past k (T.mass k) := by
  intro t u h
  refine prod_congr rfl (fun i _ => ?_)
  split
  · next hi => rw [T.known i t u (h.mono hi.le),h i hi]
  rfl

lemma tick (i : Fin n) (t : Tape n) :
    T.mass (i.val+1) t = 2 * T.p i t (t i) * T.mass i t := by
  let f := fun j : Fin n => if j.val < i.val then T.p j t (t j) else 1/2
  let g := fun j : Fin n => if j.val < i.val+1 then T.p j t (t j) else 1/2
  change ∏ j, g j = _ * ∏ j, f j
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ f (mem_univ i)]
  have h : ∏ j ∈ univ.erase i, g j = ∏ j ∈ univ.erase i, f j := by
    refine prod_congr rfl (fun j hj => ?_)
    have := (mem_erase.mp hj).1
    unfold f g; split_ifs <;> first | rfl | omega
  rw [h,show f i = 1/2 by simp [f],show g i = T.p i t (t i) by simp [g]]
  ring

lemma mean (i : Fin n) (f : Tape n → Bool → ℝ) (hf : Past i f) :
    ∑ t, T.mass (i.val+1) t * f t (t i) =
      ∑ t, T.mass i t * (T.p i t true * f t true + T.p i t false * f t false) := by
  let a (t : Tape n) := T.mass (i.val+1) t * f t (t i)
  have h : ∑ t, a (toggle i t) = ∑ t, a t := Equiv.sum_comp (swap i) a
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  change ∑ t, a t + ∑ t, a t = _
  conv_lhs => rhs; rw [← h]
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro t _
  unfold a
  rw [T.tick,T.tick,← hf _ _ (stable i t),← T.known _ _ _ (stable i t),
    ← T.seen _ _ _ (stable i t), show toggle i t i = !(t i) by simp [toggle]]
  cases t i <;> simp <;> ring

lemma extend {k l : ℕ} (hk : k ≤ l) (hl : l ≤ n)
    {f : Tape n → ℝ} (hf : Past k f) :
    ∑ t, T.mass l t * f t = ∑ t, T.mass k t * f t := by
  induction hk with
  | refl => rfl
  | @step l h ih =>
    let i : Fin n := ⟨l,hl⟩
    have e := T.mean i (fun t _ => f t)
      (fun _ _ he => congrArg (fun x _ => x) (hf _ _ (he.mono h)))
    simp only [← add_mul,T.sum,one_mul,i] at e
    exact e.trans (ih (by omega))

lemma total (k : ℕ) (hk : k ≤ n) : ∑ t, T.mass k t = 1 := by
  have h := T.extend (Nat.zero_le k) hk (f:=fun _ => 1) (by intro; intros; rfl)
  simp only [mul_one] at h
  rw [h]
  simp [mass,Tape]

end Trial

end LongTails.Proofs.PowerMarginPrefix
