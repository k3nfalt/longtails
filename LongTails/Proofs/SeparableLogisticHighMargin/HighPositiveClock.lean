import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxCalendar
import LongTails.Proofs.SeparableLogisticFourPoint.PositiveCycle
namespace LogisticUniformCollision.HighBox
open Real Set LongTails.Proofs.SeparableLogisticBlockShooting
noncomputable def pairCount (d:ℝ):ℕ:=⌈1/(4*d)⌉₊
noncomputable def cycleCount (c:ℝ):ℕ:=⌊c/10^9⌋₊
noncomputable def blocks (c d:ℝ):ℕ:=cycleCount c*(pairCount d+1)
noncomputable def rent (K i:ℕ) (s ν:ℝ):=(2*(i:ℝ)*ν+3*((i/(K+1):ℕ):ℝ))*s
lemma rent_nonneg (K i:ℕ) {s ν:ℝ} (sp:0≤s) (np:0≤ν):0≤rent K i s ν:=by dsimp only [rent];positivity
lemma rent_step (K i:ℕ) (s ν:ℝ):rent K (i+1) s ν=rent K i s ν+2*s*ν+(if slot K i=K then 3*s else 0):=by
  have mod:=Nat.mod_lt i (show 0<K+1 by omega)
  have eq:=Nat.mod_add_div i (K+1)
  have add:(i+1)/(K+1)=i/(K+1)+(if slot K i=K then 1 else 0):=by
    rw [Nat.add_div (by omega)]
    by_cases e:slot K i=K
    · dsimp only [slot] at e;rw [ite_eq_left (show slot K i=K from e)]
      by_cases k:K=0
      · subst K;simp [Nat.mod_one]
      · have md:1%(K+1)=1:=Nat.mod_eq_of_lt (by omega)
        have dv:1/(K+1)=0:=Nat.div_eq_of_lt (by omega)
        simp [e,md,dv]
    · have kp:0<K:=by dsimp only [slot] at e;omega
      have md:1%(K+1)=1:=Nat.mod_eq_of_lt (by omega)
      have dv:1/(K+1)=0:=Nat.div_eq_of_lt (by omega)
      have few:i%(K+1)+1<K+1:=by dsimp only [slot] at e;omega
      simp [e,md,dv,not_le.mpr few]
  dsimp only [rent];rw [add];by_cases e:slot K i=K <;> simp [e] <;> ring
lemma align {d z:ℝ} (dp:0<d) (small:d≤1/10^7) (band:z∈Icc (99*d/100) (101*d/100)):
    ((pairCount d:ℕ):ℝ)*z∈Icc (6/25:ℝ) (13/50):=by
  let K:=pairCount d
  have p:0<4*d:=by positivity
  have l:1/(4*d)≤(K:ℝ):=Nat.le_ceil _
  have u:(K:ℝ)<1/(4*d)+1:=Nat.ceil_lt_add_one (by positivity)
  have low:(1/4:ℝ)≤(K:ℝ)*d:=by nlinarith only [(div_le_iff₀ p).mp l]
  have up:(K:ℝ)*d≤1/4+d:=by
    have ν:=mul_le_mul_of_nonneg_right u.le p.le
    have id:(1/(4*d)+1)*(4*d)=1+4*d:=by field_simp [dp.ne']
    rw [id] at ν;nlinarith only [ν]
  constructor <;> nlinarith only [low,up,mul_le_mul_of_nonneg_left band.1 (Nat.cast_nonneg K (α:=ℝ)),mul_le_mul_of_nonneg_left band.2 (Nat.cast_nonneg K (α:=ℝ)),small,dp]
lemma duration {B c H:ℝ} (C:Calibrated B c H) (large:(10:ℝ)^200≤H) (price:H^2≤10^45*c) (heat:c≤10^28*B):
    c*H/10^19≤(blocks c C.d:ℝ) ∧
    ∀i≤blocks c C.d,∀{s:ℝ},s∈Icc (0:ℝ) (50/c) → rent (pairCount C.d) i s (1/B^4)≤1/100:=by
  obtain ⟨hp,bb,hc,hB,_⟩:=power_room large price heat
  let K:=pairCount C.d;let R:=cycleCount c;let N:=blocks c C.d
  have cp:0<c:=by nlinarith only [hc,hp]
  have bp:0<B:=by linarith only [bb]
  have dp:=C.schedule.positive
  have big:(10:ℝ)^100≤c:=by nlinarith only [hc,large]
  have r0:c/10^10≤(R:ℝ):=by have lo:=Nat.lt_floor_add_one (c/10^9);change c/10^9<(R:ℝ)+1 at lo;linarith only [lo,big]
  have ru:(R:ℝ)≤c/10^9:=Nat.floor_le (by positivity)
  have k0:1/(4*C.d)≤(K:ℝ):=Nat.le_ceil _
  have ku:(K:ℝ)<1/(4*C.d)+1:=Nat.ceil_lt_add_one (by positivity)
  have km:H/10^8≤(K:ℝ):=by
    have h0:H*C.d≤10^7:=by nlinarith only [(le_div_iff₀ hp).mp C.scale]
    have dd: H/10^8≤1/(4*C.d):=(le_div_iff₀ (by positivity)).mpr (by nlinarith only [h0])
    exact dd.trans k0
  have kH:(K:ℝ)+1≤H:=by
    have h0:1≤C.d*H:=(div_le_iff₀ hp).mp C.useful
    have dd:1/(4*C.d)≤H/4:=(div_le_iff₀ (by positivity)).mpr (by nlinarith only [h0])
    linarith only [dd,ku,large]
  have id:(N:ℝ)=(R:ℝ)*((K:ℝ)+1):=by dsimp only [N,blocks,R,K];push_cast;rfl
  have nu:(N:ℝ)≤c*H:=by rw [id];exact mul_le_mul (ru.trans (by linarith only [cp])) kH (by positivity) cp.le
  refine ⟨?_,?_⟩
  · change _≤(N:ℝ);rw [id];nlinarith only [mul_le_mul r0 km (by positivity) (Nat.cast_nonneg R (α:=ℝ)),Nat.cast_nonneg R (α:=ℝ),mul_nonneg cp.le hp.le]
  · intro i ti s sc
    have i0:(i:ℝ)≤(N:ℝ):=by exact_mod_cast ti
    have ir:i/(K+1)≤R:=by have z:=Nat.div_le_div_right (c:=K+1) ti;change i/(K+1)≤(R*(K+1))/(K+1) at z;simpa [Nat.mul_div_cancel _ (show 0<K+1 by omega)] using z
    have m1:0<B^4:=by positivity
    have power:B^4≥B*10^10:=by nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num:(0:ℝ)≤10^200) bb 3) bp.le,bb]
    have spend:H*(1/B^4)≤1/10^6:=by rw [mul_one_div,div_le_div_iff₀ m1 (by norm_num)];nlinarith only [power,hB,large]
    have qty:(i:ℝ)*(1/B^4)≤c/10^6:=by nlinarith only [mul_le_mul_of_nonneg_right (i0.trans nu) (by positivity:0≤1/B^4),mul_le_mul_of_nonneg_left spend cp.le]
    have ri:((i/(K+1):ℕ):ℝ)≤(R:ℝ):=by exact_mod_cast ir
    have sum:2*(i:ℝ)*(1/B^4)+3*((i/(K+1):ℕ):ℝ)≤c/10^4:=by nlinarith only [qty,ri,ru,cp]
    have rate:=mul_le_mul sum sc.2 sc.1 (by positivity :0≤c/10^4)
    have bound:(c/10^4)*(50/c)=1/200:=by field_simp;ring
    rw [bound] at rate;change (2*(i:ℝ)*(1/B^4)+3*((i/(K+1):ℕ):ℝ))*s≤_
    linarith only [rate]
end LogisticUniformCollision.HighBox
