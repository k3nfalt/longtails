import LongTails.Proofs.SeparableLogisticRelay.AdjustablePrep
namespace LogisticUniformCollision.AdjustableCycle
open Real LogisticUniformRelay
lemma combine {U V W β T y z:ℝ} (init:0≤U ∧ U≤14*T) (hot:1≤β) (time:0<T)
    (gain:β*T/10≤V-U ∧ V-U≤8*β*T) (Veq:exp y=V) (Weq:exp z=W)
    (ramp:-(1/100:ℝ)≤z-y ∧ z-y≤2*(1/100)):
    β*T/20≤W ∧ W≤32*β*T:=by
  have p:0<V:=Veq ▸ exp_pos _
  have low:1/2≤exp (z-y):=by linarith only [ramp.1,add_one_le_exp (z-y)]
  have hi:exp (z-y)≤6/5:=(exp_le_exp.mpr ramp.2).trans (by linarith only [exp_upper (by norm_num : 0≤2*(1/100:ℝ)) (by norm_num)])
  have eq:V*exp (z-y)=W:=by rw [←Veq,←exp_add];convert Weq using 2; ring
  have base:T≤β*T:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hot time.le
  constructor <;> nlinarith only [eq,init.1,init.2,gain.1,gain.2,base,mul_le_mul_of_nonneg_left low p.le,mul_le_mul_of_nonneg_left hi p.le]
end LogisticUniformCollision.AdjustableCycle
