import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxPitch
import LongTails.Proofs.SeparableLogisticRelay.AdjustableBurn
import LongTails.Proofs.SeparableLogisticRelay.AdjustableCosts
import LongTails.Proofs.SeparableLogisticRelay.AdjustableWord
import LongTails.Proofs.SeparableLogisticRelay.AdjustableTune
import LongTails.Proofs.SeparableLogisticRelay.CollisionSaturated
import LongTails.Proofs.SeparableLogisticPlanarShooting
import LongTails.Proofs.SeparableLogisticRelay.AdjustableParameters
import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmAngles
namespace LogisticUniformCollision.HighBox
open Real Set Replay Adjustable
lemma narrow {M c t w k:ℝ} (mp:100≤M) (tp:0<t) (room:200≤c*t) (x:w∈Icc (-(1/4):ℝ) (1/4))
    (kr:k∈Icc (5/4:ℝ) (13/10)) (shift:M*|k-129/100|≤1/1000) (root:pulse c (129/100) M t=0):
    let d:=t*(1+w/M)
    d∈Icc (99*t/100) (101*t/100) ∧ |pulse c k M d-w*t|≤t/25:=by
  intro d
  have pos:0<M:=by linarith only [mp]
  have cp:0<c:=pos_of_mul_pos_left (by linarith only [room] : 0<c*t) tp.le
  have rel:M*(d-t)=w*t:=by dsimp only [d];field_simp [pos.ne'];ring
  have er:|w|≤1/4:=abs_le.mpr x
  have diff:M*|d-t|≤t/4:=by
    have eq:=congrArg abs rel;rw [abs_mul,abs_of_pos pos,abs_mul,abs_of_pos tp] at eq
    nlinarith only [eq,mul_le_mul_of_nonneg_right er tp.le]
  have loc:d∈Icc (99*t/100) (101*t/100):=by
    rw [mem_Icc];constructor <;> by_contra! n
    · nlinarith only [diff,mul_le_mul_of_nonneg_right mp (abs_nonneg (d-t)),neg_le_abs (d-t),tp,n]
    · nlinarith only [diff,mul_le_mul_of_nonneg_right mp (abs_nonneg (d-t)),le_abs_self (d-t),tp,n]
  have dp:0<d:=lt_of_lt_of_le (by positivity) loc.1
  have cd:100≤c*d:=by nlinarith only [mul_le_mul_of_nonneg_left loc.1 cp.le,room]
  have t0:=tilt_delta dp tp cd (by linarith only [room]) mp
  have k0:=pitch_delta mp dp cd kr
  rw [root,sub_zero,rel] at t0
  have tri:=abs_add_le (pulse c k M d-pulse c (129/100) M d) (pulse c (129/100) M d-w*t)
  rw [sub_add_sub_cancel] at tri
  refine ⟨loc,?_⟩
  nlinarith only [tri,t0,k0,diff,mul_le_mul_of_nonneg_right shift dp.le,loc.2,tp]
lemma angle_root {M c:ℝ} (mp:1000≤M) (room:10^6*M≤c):
    ∃t∈Icc (1/(20*M)) (1/(5*M)),pulse c (129/100) M t=0:=by
  let l:=1/(20*M);let u:=1/(5*M);let k:ℝ:=129/100
  have pos:0<M:=by linarith only [mp]
  have cp:0<c:=by linarith only [room,mp]
  have lp:0<l:=by dsimp only [l];positivity
  have lu:l≤u:=by change 1/(20*M)≤1/(5*M);exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [mp])
  have leq:M*l=1/20:=by dsimp only [l];field_simp [pos.ne']
  have ueq:M*u=1/5:=by dsimp only [u];field_simp [pos.ne']
  have cr:100≤c*l:=by dsimp only [l];rw [mul_one_div,le_div_iff₀ (by positivity)];nlinarith only [room,mp]
  have small:u≤1/1000:=by dsimp only [u];rw [div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith only [mp]
  have good (t) (h:t∈Icc l u):=Adjustable.signs (k:=k) (by norm_num [k]) (lp.trans_le h.1) (h.2.trans small)
    (cr.trans (mul_le_mul_of_nonneg_left h.1 cp.le)) pos.le (by nlinarith only [room,mp])
  have cont:ContinuousOn (pulse c k M) (Icc l u):=by
    intro t h
    have dp:=lp.trans_le h.1
    have div:0<c-2/t:=by
      have num:=cr.trans (mul_le_mul_of_nonneg_left h.1 cp.le)
      apply sub_pos.mpr;rw [div_lt_iff₀ dp];linarith only [num]
    change ContinuousWithinAt (fun δ:ℝ=>M*((1+3/4+2*k)^2/(c-2/δ))+((3/4+2*k)*(k-1))*(M*δ)-(3/4+k*δ)/8) _ t
    fun_prop (disch:=first | exact dp.ne' | exact div.ne')
  have h0: pulse c k M l ≤ 0:=by linarith only [(good l ⟨le_rfl,lu⟩).1 (by linarith only [leq] : M*l≤51/1000)]
  have h1: 0≤pulse c k M u:=by linarith only [(good u ⟨lu,le_rfl⟩).2 (by linarith only [ueq] : 19/100≤M*u)]
  exact intermediate_value_Icc lu cont ⟨h0,h1⟩
end LogisticUniformCollision.HighBox
