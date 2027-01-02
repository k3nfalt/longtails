import LongTails.Setups.AsyncScheduleAdvice
import LongTails.Algorithms.ScheduleAdvice
import LongTails.Proofs.AdviceGuarantee

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice
open LongTails.Algorithms.ScheduleAdvice LongTails.Proofs.ScheduleAdvice

namespace LongTails.Theorems.AsyncScheduleAdviceRate

def dimension (p : Params) : ℕ := p.data.d.val

noncomputable def bound (p : Params) (T : Horizon) : ℝ :=
  if 2^26 * (T+1)^5 ≤ dimension p then 1658880 else 32 * (4 : ℝ)^T

theorem result : OnlineConvergence LongTails.Setups.AsyncScheduleAdvice.spec bound := by
  refine ⟨fun u => server u.1, ?_, fun p _ _ => server_allowed p.data⟩
  intro p T hp f O hf
  obtain ⟨hL,hR,_⟩ := hp
  have ha := server_safe p T hL hR
  refine ⟨?_, ⟨_,server p.data,server_allowed _,ha⟩, ?_⟩
  · unfold bound
    split
    · norm_num
    · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  · intro r hr
    exact risk_mono (ha f O hf) (price p T hL hR r hr)

end LongTails.Theorems.AsyncScheduleAdviceRate
