import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LogisticUniformCollision.Balanced

open Real Set

lemma odds_invariant {U V Z T β:ℝ} (bp:0<β) (v:0<V) (tp:0<T)
    (big:100≤sqrt T) (band:8*β≤log T) (start:U∈Icc (8*β) (14*T))
    (gain:V-U∈Icc (β*T/10) (8*β*T)) (drop:log V-Z∈Icc (3*β/5) (4*β)) :
    exp Z∈Icc (8*β) (14*T) :=by
  have one:exp (4*β)*exp (4*β)≤T:=by rw [←exp_add,show 4*β+4*β=8*β by ring];exact (exp_le_exp.mpr band).trans_eq (exp_log tp)
  have sq:=sq_sqrt tp.le
  have cap:exp (4*β)≤sqrt T:=(sq_le_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp (by nlinarith only [one,sq])
  have grow:=add_one_le_exp (3*β/5)
  have eq:exp Z=V/exp (log V-Z):=by rw [eq_div_iff (exp_pos _).ne',←exp_add,show Z+(log V-Z)=log V by ring,exp_log v]
  rw [eq];constructor
  · apply (le_div_iff₀ (exp_pos _)).mpr
    have t:=exp_le_exp.mpr drop.2
    have r:80*sqrt T≤T:=by nlinarith only [mul_le_mul_of_nonneg_left big (sqrt_nonneg T),sqrt_nonneg T,sq]
    nlinarith only [mul_le_mul_of_nonneg_left (t.trans cap) bp.le,mul_le_mul_of_nonneg_left r bp.le,start.1,gain.1,bp]
  · apply (div_le_iff₀ (exp_pos _)).mpr
    have enough:=mul_le_mul_of_nonneg_left (grow.trans (exp_le_exp.mpr drop.1)) tp.le
    nlinarith only [enough,start.2,gain.2,mul_nonneg tp.le bp.le]

end LogisticUniformCollision.Balanced
