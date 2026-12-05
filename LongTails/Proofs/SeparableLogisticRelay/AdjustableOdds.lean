import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace LogisticUniformCollision.Adjustable
open Real
lemma stable {U T β d r:ℝ} (hp:0<β) (tp:0<T) (enter:2*log (100*β)≤d)
    (maxd:2*d≤log (T/160)) (band:β*T/20≤U ∧ U≤32*β*T)
    (kick: -2*d≤r ∧ r≤ -d/2):
    8*β≤U*exp r ∧ U*exp r≤14*T:=by
  have lower:160/T≤exp r:=by
    have cmp:=exp_le_exp.mpr (show -(log (T/160))≤r by linarith only [maxd,kick.1])
    rw [exp_neg,exp_log (by positivity)] at cmp
    simpa only [inv_div] using cmp
  have upper:exp r≤1/(100*β):=by
    have cmp:=exp_le_exp.mpr (show r≤ -(log (100*β)) by linarith only [enter,kick.2])
    rwa [exp_neg,exp_log (by positivity),←one_div] at cmp
  have up:0≤U:=by nlinarith only [band.1,mul_nonneg hp.le tp.le]
  constructor
  · calc 8*β=β*T/20*(160/T):=by field_simp [tp.ne'];ring
         _≤U*exp r:=mul_le_mul band.1 lower (by positivity) up
  · calc U*exp r≤(32*β*T)*(1/(100*β)):=mul_le_mul band.2 upper (exp_pos _).le (by positivity)
         _=32*T/100:=by field_simp [hp.ne']
         _≤14*T:=by linarith only [tp]
end LogisticUniformCollision.Adjustable
