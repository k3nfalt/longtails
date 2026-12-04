import LongTails.Proofs.SeparableLogisticScalarReceipt

namespace LongTails.Proofs.SeparableLogisticScalarReserve

open SeparableLogisticScalarReceipt LogisticRenewal.Isotonic

def ValidWord (a:ℕ→ℝ) (N:ℕ) (A C:ℝ) :=
  (∀i<N,1≤a i ∧ a i≤A) ∧ ∀t≤N,∀v:ℕ→ℝ,(∀i,0≤v i)→Monotone v→fee a t v≤C

lemma mass_budget {a:ℕ→ℝ} {N:ℕ} {A C:ℝ} (ap:0<A) (word:ValidWord a N A C) :
    (∑i∈Finset.range N,a i)≤A*C := by
  have z:=word.2 N le_rfl (fun _=>1/A) (fun _=>by positivity) monotone_const
  have each i (hi:i∈Finset.range N):a i/A≤contact (1/A*a i) := by
    obtain ⟨lo,cap⟩:=word.1 _ (Finset.mem_range.mp hi)
    have frac:a i/A≤1:=(div_le_one ap).mpr cap
    have nn:0≤a i/A:=div_nonneg (zero_le_one.trans lo) ap.le
    rw [show 1/A*a i=a i/A by ring]
    dsimp only [contact]
    nlinarith only [mul_nonneg nn (sub_nonneg.mpr frac)]
  have sum:=Finset.sum_le_sum (s:=Finset.range N) each
  rw [←Finset.sum_div] at sum
  exact ((div_le_iff₀ ap).mp (sum.trans z)).trans_eq (mul_comm _ _)

end LongTails.Proofs.SeparableLogisticScalarReserve
