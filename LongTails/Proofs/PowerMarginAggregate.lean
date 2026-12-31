import LongTails.Proofs.PowerMarginPayout
import LongTails.Proofs.PowerMarginWitness

namespace LongTails.Proofs.PowerMarginAggregate

open MeasureTheory OracleTemplate Finset Real
open scoped RealInnerProductSpace unitInterval
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open PowerMarginFacets PowerMarginRectangle PowerMarginPartition PowerMarginLabels PowerMarginPayout
open PowerMarginLink PowerMarginExecution DuelingTestingExecution PowerMarginWitness

variable {k d : ℕ} [NeZero k] {p : Params} {a : ℝ}

noncomputable def reward (x : Profile k d) (z : Ball d) :=
  d*(2*(√k/32)*(k*height x z.val) - (√k/32)^2)

lemma reward_abs (hd : 0 < d) (hk : k ≤ d) (x : Profile k d) (z : Ball d) :
    |reward x z| ≤ 4*(d:ℝ)^3 := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast NeZero.pos k
  have hkd : (k:ℝ) ≤ d := by exact_mod_cast hk
  have hs : √k/32 ≤ (d:ℝ) := by
    have hh : √k ≤ (k:ℝ) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    linarith
  obtain ⟨i,hi⟩ := minimizing x z.val
  rw [reward,hi,abs_mul,abs_of_pos (Nat.cast_pos.mpr hd)]
  apply le_trans (b := d*(2*d*d+(d:ℝ)^2)) _ (by nlinarith [show (0:ℝ) ≤ d^3 by positivity])
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(√k/32)),abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
    apply mul_le_mul (by linarith) _ (by positivity) (by positivity)
    simpa only [mul_one] using mul_le_mul hkd (PowerMarginFacets.range hd x i z)
      (abs_nonneg _) (Nat.cast_nonneg d)
  · rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by positivity) hs 2

lemma last (hd : 0 < d) (z : Ball d) (m : Fin k → Point d) :
    Limit m 0 (fun x => reward x z) := by
  intro R hr
  have h (x : Profile k d) :
      reward x z ≤ d*(2*⟪agg x,(√k/32) • z.val⟫ - ‖(√k/32) • z.val‖^2) := by
    have hh := sum_le_sum (s := univ) fun i _ => low x z.val i
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_inner] at hh
    have hn := pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp z.property) 2
    rw [reward,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,agg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh (sqrt_nonneg k),
      mul_le_mul_of_nonneg_left hn (sq_nonneg (√k/32))]
  have ht := (sum_le_sum (s := R) fun x _ => h x).trans (terminal hd hr m _)
  unfold potential at ht
  rw [sum_sub_distrib,add_zero]
  linarith only [ht]

lemma earnings (hp : parameterRange p) (hψ : Transfer p (power p)) (hβ : p.β ≤ 1)
    (ha : 0 < a) (hρ : 2*a ≤ p.ρ) (hk : k ≤ p.d)
    {M : ℕ} (hM : 0 < M) {η t : ℝ} (hη : 0 ≤ η) (ht : 0 < t)
    (hcost : 8*log (↑(((2*M+1)*k)^2:ℕ):ℝ) - 4*log t ≤ p.d*η^2)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) (s : A.State) (n : ℕ) :
    (∑ x : Profile k p.d, payoff A.update (fun r => (chance hψ (facet a x) (A.query r).2 : ℝ))
      (fun r => reward x (A.output r)) n s) ≤
      Fintype.card (Profile k p.d)*(n*fee p k M a (8*(p.d:ℝ)^3) η t) := by
  let f := fun n s (x : Profile k p.d) =>
    payoff A.update (fun r => (chance hψ (facet a x) (A.query r).2 : ℝ))
      (fun r => reward x (A.output r)) n s
  let b := fee p k M a (8*(p.d:ℝ)^3) η t
  have hd := NeZero.pos p.d
  have h (n : ℕ) (s : A.State) (m : Fin k → Point p.d) : Limit m (n*b) (f n s) := by
    induction n generalizing s m with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact last hd (A.output s) m
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      let z := fun l : Bool => if l then (A.query s).2.1 else (A.query s).2.2
      have hg (x : Profile k p.d) (s) : |f n s x| ≤ 4*(p.d:ℝ)^3 :=
        small _ _ _ (fun _ => (chance hψ _ _).property)
          (fun r => reward_abs hd hk x (A.output r)) n s
      apply next_limit hp hψ hβ ha hρ hM hη ht hcost (ih (A.update s true))
        (ih (A.update s false)) _ z m
      intro x
      exact (abs_sub _ _).trans (by linarith only [hg x (A.update s true),hg x (A.update s false)])
  have h₀ := initial (k := k) hd
  have hl := h n s 0 univ (by intro x _ y _ i; exact mem_univ _)
  simp only [potential,charge,card_univ,sub_self,mul_zero,add_zero] at h₀
  rw [sum_sub_distrib,h₀,sub_zero] at hl
  simpa only [charge,card_univ,sub_self,mul_zero,zero_add] using hl

end LongTails.Proofs.PowerMarginAggregate
