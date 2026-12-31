import LongTails.Proofs.PowerMarginPanelFlow

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ} {α : Type}

open PowerMarginOrbit DuelingBinaryTesting

namespace Session

open PowerMarginPrefix PowerMarginPolicy

variable {n : ℕ} (S : Session k d α) (D : Tree n d)
    (T : (Fin k → α) → Trial n) (g : (Fin k → α) → Tape n → ℝ) (c : ℝ)

variable [NeZero k] [Fintype α] [Nonempty α]

lemma play (R : S.Sensor)
    (hp : ∀ z i t, (T z).p i t true = S.chance R (D.ask i t).1 (D.ask i t).2 z)
    {B : ℝ} (hb : ∀ t, pressure (fun z => g z t) ≤ B) (hg : ∀ z u, g z u ≤ 0)
    (j : ℕ) (hj : j ≤ n) (t : Tape n) (P : Memory k d)
    (X : Set (Fin k → α)) (m : ℕ) (hk : S.knows X P m)
    (hm : ((m+6*j:ℕ):ℝ)*exp (-10*S.L) ≤ S.w.q) :
    Fund B X (S.score D T g (1+4*R.η) j t P) := by
  let r := 1+4*R.η
  have hr : 1 ≤ r := by unfold r; linarith [R.pos]
  induction j generalizing t P X m with
  | zero =>
    refine ⟨fun z => g z t,hb t,fun z _ => ?_⟩
    unfold score
    apply sub_le_iff_le_add.mpr
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by simp) (S.bill_pos (visit_pos _ _ _) _ _))
    simp [income,suffixProb]
  | succ j ih =>
    let i : Fin n := ⟨n-(j+1),by omega⟩
    let F Q o := S.score D T g r j (put i t o) Q
    let a z := suffixProb (T z) (j+1) t
    let f z := S.income T g r (j+1) t z + r^(j+1)*S.fee
    have hr' := one_le_pow₀ (n:=j+1) hr
    have hu := S.pair (B:=B) (f:=f) R a (fun _ => visit_pos _ _ _)
      (fun _ => suffix_total _ _ hj _) (route D j) (x:=(D.ask i t).1) (y:=(D.ask i t).2)
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using (D.ask i t).1.property)
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using (D.ask i t).2.property) hk (le_trans (by gcongr; omega) hm) hr' F
      (fun Q o => S.score_neg D T g r hg (zero_le_one.trans hr) j (put i t o) Q)
    refine (hu ?_ ?_).mono ?_
    · intro Y _ Q hQ o
      apply ih (by omega) _ _ _ _ hQ
      rwa [show m+6*(j+1) = m+6+6*j by omega] at hm
    · intro Q z
      have he := S.score_split D T g r j (by omega) t Q z
      dsimp only at he
      rw [hp] at he
      exact he.le
    intro z _
    have he := route_bill D (T z) S z P j (by omega) t
    dsimp only at he
    change S.income T g r (j+1) t z - r^(j+1)*S.bill P (suffixProb (T z) (j+1) t)
      (route D (j+1)) z ≤ _
    rw [he]
    unfold a f i
    linarith only [mul_le_mul_of_nonneg_right hr' S.fee_pos]

end Session

end LongTails.Proofs.PowerMarginPanel
