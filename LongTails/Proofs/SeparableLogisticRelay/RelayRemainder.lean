import LongTails.Proofs.SeparableLogisticRelay.RelayGhostSum
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmTerms
namespace LogisticUniformCollision.RelayLip
open Replay Warm LogisticUniformRelay Set
def dormant (Q P:ℕ→Fin 3→ℝ):ℝ:=
  let R:=fun (t:ℕ) i=>|Q t i-P t i|
  R 0 0+R 0 2+R 1 0+R 1 1+R 2 0+R 2 1+R 2 2
lemma e_diff (Q P:ℕ→Fin 3→ℝ):
    |e₁ Q-e₁ P|+|e₂ Q-e₂ P|+|e₃ Q-e₃ P|≤dormant Q P:=by
  let R:=fun (t:ℕ) i=>|Q t i-P t i|
  have e1:e₁ Q-e₁ P=(Q 0 0-P 0 0)+(Q 1 0-P 1 0)+(Q 2 0-P 2 0):=by dsimp only [e₁];ring
  have e2:e₂ Q-e₂ P=(Q 1 1-P 1 1)+(Q 2 1-P 2 1):=by dsimp only [e₂];ring
  have e3:e₃ Q-e₃ P=(Q 0 2-P 0 2)+(Q 2 2-P 2 2):=by dsimp only [e₃];ring
  rw [e1,e2,e3]
  dsimp only [dormant]
  linarith only [abs_add_le (Q 0 0-P 0 0) (Q 1 0-P 1 0),abs_add_le ((Q 0 0-P 0 0)+(Q 1 0-P 1 0)) (Q 2 0-P 2 0),abs_add_le (Q 1 1-P 1 1) (Q 2 1-P 2 1),abs_add_le (Q 0 2-P 0 2) (Q 2 2-P 2 2)]
lemma fast_error {f g:Frame} {Q P:ℕ→Fin 3→ℝ} {ρ:ℝ} (a:|f.a|≤1) (d:|f.d|≤1) (aa:|f.a-g.a|≤ρ) (dd:|f.d-g.d|≤ρ)
    (p:|e₁ P|≤1/100) (q:|e₃ P|≤1/100):
    |(f.a*e₁ Q-e₂ Q-f.d*e₃ Q)-(g.a*e₁ P-e₂ P-g.d*e₃ P)|≤dormant Q P+ρ/50:=by
  have l:=product_change a p aa (le_refl |e₁ Q-e₁ P|)
  have r:=product_change d q dd (le_refl |e₃ Q-e₃ P|)
  have h:=diff_sub (diff_sub l (le_refl |e₂ Q-e₂ P|)) r
  nlinarith only [h,e_diff Q P]
lemma middle_error {f g:Frame} {Q P:ℕ→Fin 3→ℝ} {ρ:ℝ} (b:|f.b|≤1) (z:|f.z|≤1)
    (bb:|f.b-g.b|≤ρ) (zz:|f.z-g.z|≤ρ) (p:|1-P 0 0|≤1/100) (q:|P 0 2|≤1/100):
    |(f.b*(1-Q 0 0)+f.z*Q 0 2)-(g.b*(1-P 0 0)+g.z*P 0 2)|≤dormant Q P+ρ/50:=by
  have u:|(1-Q 0 0)-(1-P 0 0)|=|Q 0 0-P 0 0|:=by rw [show (1-Q 0 0)-(1-P 0 0)= -(Q 0 0-P 0 0) by ring,abs_neg]
  have h:=diff_add (product_change b p bb u.le) (product_change z q zz (le_refl |Q 0 2-P 0 2|))
  dsimp only [dormant]
  nlinarith only [h,abs_nonneg (Q 1 0-P 1 0),abs_nonneg (Q 1 1-P 1 1),abs_nonneg (Q 2 0-P 2 0),abs_nonneg (Q 2 1-P 2 1),abs_nonneg (Q 2 2-P 2 2)]
lemma slow_error (Q P:ℕ→Fin 3→ℝ): |(e₂ Q-4*e₃ Q)-(e₂ P-4*e₃ P)|≤4*dormant Q P:=by
  rw [show (e₂ Q-4*e₃ Q)-(e₂ P-4*e₃ P)=(e₂ Q-e₂ P)-4*(e₃ Q-e₃ P) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  linarith only [e_diff Q P,abs_nonneg (e₁ Q-e₁ P),abs_nonneg (e₂ Q-e₂ P)]
end LogisticUniformCollision.RelayLip
