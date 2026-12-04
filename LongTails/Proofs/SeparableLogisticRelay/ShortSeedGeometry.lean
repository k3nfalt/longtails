import LongTails.Proofs.SeparableLogisticRelay.ShortSeedPitch
import LongTails.Proofs.SeparableLogisticRelay.ShortWarmLow
import LongTails.Proofs.SeparableLogisticRelay.CollisionGeometry

namespace LogisticUniformCollision.ShortSeed

open Param Real Set

noncomputable def frame (N c δ B x:ℝ):Frame:=
  let θ:=angle N δ B x
  ⟨δ,θ,4,(1+θ+8)^2/(c-2/δ)⟩

lemma geometry {N c δ B x:ℝ} (large:10^8≤N) (dp:0<δ) (thin:1000*N*δ≤1)
    (bp:2048*N≤B) (site:|x|≤16) (margin:10^8≤c*δ) :
    let f:=frame N c δ B x
    LowGeometry f ∧ Coeff f ∧ f.θ∈Icc (74/100:ℝ) (3/4) ∧ 0<f.s ∧ 1/c≤f.s :=by
  intro f
  have dn:δ≤1/10^8:=by nlinarith only [mul_le_mul_of_nonneg_right large dp.le,thin]
  have n0:1000≤N:=by linarith only [large]
  obtain ⟨θ0,θ1,_,_⟩:=pitch n0 dp.le thin bp site
  change 0≤3/4-f.θ at θ0;change (3/4-f.θ)*N≤1 at θ1
  have th : f.θ∈Icc (3/4-1/10^8:ℝ) (3/4):=by
    constructor <;> nlinarith only [θ0,θ1,mul_le_mul_of_nonneg_left large θ0]
  have v : f.δ=δ:=rfl
  have k : f.k=4:=rfl
  have a:f.a∈Icc (1-1/10^8:ℝ) 1:=by dsimp only [Frame.a];rw [v];constructor <;> linarith only [dp,dn]
  have b:f.b∈Icc (749999/1000000:ℝ) (750001/1000000):=by
    dsimp only [Frame.b];rw [k,v];constructor <;> linarith only [th.1,th.2,dn,dp]
  have d:f.d∈Icc (749999/1000000:ℝ) (750001/1000000):=by
    dsimp only [Frame.d];rw [k,v]
    constructor <;> nlinarith only [mul_le_mul a.1 th.1 (by norm_num) (by linarith only [a.1]:0≤f.a),
      mul_le_mul a.2 th.2 (by linarith only [th.1]) (by norm_num),dp,dn]
  have K:f.K∈Icc (8749999/1000000:ℝ) (8750001/1000000):=by
    dsimp only [Frame.K];rw [k];constructor <;> linarith only [th.1,th.2]
  have ap:0<f.a:=by linarith only [a.1]
  have rat:f.b/f.a∈Icc (74999/100000:ℝ) (75001/100000):=by
    constructor
    · apply (le_div_iff₀ ap).mpr;linarith only [a.2,b.1]
    · apply (div_le_iff₀ ap).mpr;linarith only [a.1,b.2]
  have den:(c-2/δ)*δ=c*δ-2:=by field_simp [dp.ne']
  have denp:0<c-2/δ:=by by_contra! no;nlinarith only [den,margin,mul_nonpos_of_nonpos_of_nonneg no dp.le]
  have eq:f.s*(c-2/δ)=(1+f.θ+8)^2:=div_mul_cancel₀ _ denp.ne'
  have num:1≤(1+f.θ+8)^2 ∧ (1+f.θ+8)^2≤100:=by
    have small:1≤1+f.θ+8:=by linarith only [th.1]
    have big:1+f.θ+8≤10:=by linarith only [th.2]
    constructor
    · nlinarith only [mul_self_le_mul_self (by norm_num) small]
    · nlinarith only [mul_self_le_mul_self (by linarith only [small]) big]
  have sp:0<f.s:=by by_contra! no;nlinarith only [eq,num.1,mul_nonpos_of_nonpos_of_nonneg no denp.le]
  have su:f.s≤δ/10000:=by apply (mul_le_mul_iff_left₀ denp).mp;nlinarith only [eq,den,num.2,margin]
  have cs:0<c:=by linarith only [denp,div_pos (by norm_num : (0:ℝ)<2) dp]
  have sl:1/c≤f.s:=by
    apply (div_le_iff₀ cs).mpr
    nlinarith only [eq,num.1,mul_nonneg sp.le (div_pos (by norm_num : (0:ℝ)<2) dp).le]
  have aa:0≤1-f.a^2:=by nlinarith only [mul_self_le_mul_self ap.le a.2]
  have z:f.z∈Icc (0:ℝ) 1:=by
    dsimp only [Frame.z];rw [k]
    constructor
    · nlinarith only [sq_nonneg f.b,aa,sp]
    · nlinarith only [mul_self_le_mul_self (by linarith only [b.1]) b.2,
        mul_self_le_mul_self (by norm_num) a.1,su,dn]
  refine ⟨⟨⟨by linarith only [a.1],a.2⟩,⟨by linarith only [d.1],by linarith only [d.2]⟩,
    ⟨by linarith only [b.1],by linarith only [b.2]⟩,z,k,
    ⟨by linarith only [K.1,rat.1],by linarith only [K.2,rat.2]⟩,⟨sp.le,su⟩⟩,
    ⟨⟨by linarith only [a.1],a.2⟩,⟨by linarith only [b.1],by linarith only [b.2]⟩,
      ⟨by linarith only [K.1],by linarith only [K.2]⟩⟩,⟨by linarith only [th.1],th.2⟩,sp,sl⟩

end LogisticUniformCollision.ShortSeed
