import LongTails.Proofs.SeparableLogisticClippedResidual

namespace LongTails.Proofs.SeparableLogisticNestedPair

open SeparableLogisticClippedResidual (residual)
variable {n : ℕ}
noncomputable section

def clippedError (B d : ℝ) (tag : Option Bool) (x : ℝ) := match tag with
  | none => 0
  | some hot => residual B d hot x

lemma clippedError_bound {B : ℝ} (bp : 0≤B) (d : ℝ) (tag : Option Bool) (x : ℝ) :
    |clippedError B d tag x| ≤ Real.exp (-(B*d)) := by
  cases tag with
  | none => simpa only [clippedError,abs_zero] using (Real.exp_pos (-(B*d))).le
  | some h => exact SeparableLogisticClippedResidual.bound bp d x h

lemma clippedError_continuous (B d : ℝ) (tag : Option Bool) :
    Continuous (clippedError B d tag) := by
  cases tag with
  | none => exact continuous_const
  | some h =>
    cases h <;> unfold clippedError <;> simp only [SeparableLogisticClippedResidual.residual,SeparableLogisticClippedResidual.cold,
      Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

def ghost (B d : ℝ) (tag : ℕ→Fin n→Option Bool) (G : Fin n→Fin n→ℝ)
    (z : ℕ→Fin n→ℝ) : ℕ→Fin n→ℝ
  | 0 => fun _ => 0
  | t+1 => fun i => ghost B d tag G z t i +
      ∑a,clippedError B d (tag t a) (z t a + ghost B d tag G z t a)*G a i

lemma ghost_bound {B : ℝ} (bp : 0≤B) (d : ℝ) (tag : ℕ→Fin n→Option Bool)
    {G : Fin n→Fin n→ℝ} (unit : ∀a i,|G a i|≤1) (z : ℕ→Fin n→ℝ) (t : ℕ) (i : Fin n) :
    |ghost B d tag G z t i| ≤ (t:ℝ)*n*Real.exp (-(B*d)) := by
  induction t with
  | zero => simp [ghost]
  | succ t ih =>
    rw [ghost]
    apply (abs_add_le _ _).trans
    have p := Real.exp_pos (-(B*d))
    have point (a : Fin n) : |clippedError B d (tag t a) (z t a+ghost B d tag G z t a)*G a i|
        ≤ Real.exp (-(B*d)) := by
      rw [abs_mul]
      exact (mul_le_mul (clippedError_bound bp ..) (unit a i) (abs_nonneg _) p.le).trans_eq (mul_one _)
    have total := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => point a))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
    rw [Nat.cast_succ]
    linarith only [ih,total]

lemma ghost_continuous {X : Type*} [TopologicalSpace X] (B d : ℝ) (tag : ℕ→Fin n→Option Bool)
    (G : X→Fin n→Fin n→ℝ) (z : X→ℕ→Fin n→ℝ)
    (cg : ∀ a i,Continuous (fun x=>G x a i)) (cz : ∀ j a,Continuous (fun x=>z x j a)) :
    ∀ t i,Continuous (fun x=>ghost B d tag (G x) (z x) t i) := by
  intro t
  induction t with
  | zero => exact fun _=>continuous_const
  | succ t ih =>
    intro i
    apply (ih i).add
    apply continuous_finsetSum
    intro a _
    exact ((clippedError_continuous B d _).comp ((cz t a).add (ih a))).mul (cg a i)

lemma corrected_run {B d : ℝ} (tag : ℕ→Fin n→Option Bool) (G : Fin n→Fin n→ℝ)
    (z real dose : ℕ→Fin n→ℝ) (T : ℕ) (start : ∀i,real 0 i=z 0 i)
    (actual : ∀j<T,∀i,real (j+1) i=real j i+∑a,Real.sigmoid (-(B*real j a))*G a i)
    (nominal : ∀j<T,∀i,z (j+1) i=z j i+∑a,dose j a*G a i)
    (pivot : ∀j<T,∀i,tag j i=none → dose j i=Real.sigmoid (-(B*(z j i+ghost B d tag G z j i))))
    (saturated : ∀j<T,∀i h,tag j i=some h →
      dose j i=(if h then 1 else 0) ∧
      (if h then z j i+ghost B d tag G z j i≤ -d else d≤z j i+ghost B d tag G z j i)) :
    ∀ j≤T,∀i,real j i=z j i+ghost B d tag G z j i := by
  intro j
  induction j with
  | zero => intro _ i; simp [ghost,start i]
  | succ j ih =>
    intro hj i
    have lt : j<T := by omega
    have fit a : Real.sigmoid (-(B*real j a))=
        dose j a + clippedError B d (tag j a) (z j a+ghost B d tag G z j a) := by
      rw [ih lt.le a]
      cases h : tag j a with
      | none => simp only [clippedError,add_zero]; exact (pivot j lt a h).symm
      | some v =>
        obtain ⟨u,s⟩ := saturated j lt a v h
        rw [u]
        exact (SeparableLogisticClippedResidual.correct B d v s).symm
    rw [actual j lt i,nominal j lt i,ih lt.le i,ghost]
    simp_rw [fit,add_mul,Finset.sum_add_distrib]
    ring

end

end LongTails.Proofs.SeparableLogisticNestedPair
