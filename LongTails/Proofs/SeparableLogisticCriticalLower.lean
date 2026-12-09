import LongTails.Proofs.SeparableLogisticTwoTypeHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon

namespace LongTails.Proofs.SeparableLogisticCriticalLower

lemma rare_delay {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ))
    {g B : ℝ} (hg : 0 < g) (hg' : 2*g^2 ≤ 1) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (hB : 0 < B) (he : p.ε < Real.log 2) (hacc : (p.n : ℝ)*p.ε < Real.log 2)
    (T : ℕ) (hT : (T : ℝ) ≤ k*(1-2*g^2)/2) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let b := Real.sqrt (1-g^2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb' : b^2=1-g^2 := Real.sq_sqrt (by linarith)
  have hc : g^2-b*b ≤ 0 := by nlinarith
  apply of_term hk hn hg hb hb le_rfl (by linarith) hR hγ he T
  dsimp only
  let c := g^2-b*b
  let d := g^2+b^2
  let A := B*(k+c)/2
  let Z := B*(k*c+d)/2
  let q := coeff B A Z c d k
  have hM (t : ℕ) : 0 ≤ (q t).1 := by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact add_nonneg ih (mul_nonneg (by positivity : 0 ≤ B*k) (Real.sigmoid_nonneg _))
  have hU (t : ℕ) : (q t).2 ≤ B*t := by
    induction t with
    | zero => simp [q,coeff]
    | succ t ih =>
      change (q t).2+B*Real.sigmoid _ ≤ B*((t+1 : ℕ) : ℝ)
      rw [Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_left (Real.sigmoid_le_one (-(Z+c*(q t).1+d*(q t).2))) hB.le]
  intro t ht
  change _ < Real.log (1+Real.exp (-(Z+c*(q t).1+d*(q t).2)))
  have ht' : (t : ℝ)+1 ≤ T := by exact_mod_cast ht
  have hd : d=1 := by dsimp only [d]; linarith
  have hc' : c=2*g^2-1 := by dsimp only [c]; nlinarith
  have hs : Z+c*(q t).1+d*(q t).2 ≤ 0 := by
    rw [hd,one_mul]
    have hzm : Z=B*(k*(2*g^2-1)+1)/2 := by dsimp only [Z]; rw [hd,hc']
    rw [hzm]
    have hcross := mul_nonpos_of_nonpos_of_nonneg hc (hM t)
    change c*(q t).1 ≤ 0 at hcross
    nlinarith only [hcross,hU t,mul_le_mul_of_nonneg_left (ht'.trans hT) hB.le,hB]
  apply hacc.trans_le
  apply Real.log_le_log (by norm_num)
  linarith [Real.one_le_exp_iff.mpr (neg_nonneg.mpr hs)]

end LongTails.Proofs.SeparableLogisticCriticalLower
