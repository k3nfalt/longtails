import LongTails.Proofs.SeparableLogisticRelay.RelayRouteSetup
namespace LogisticUniformCollision.Param.Route
open Replay Warm Set
lemma ignition_pitch {B c:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (e ref:ℝ)
    (close:|e-ref|≤1/B):
    B*(F B c ref).δ∈Icc (1/2000:ℝ) (1/1000) ∧ |B*(F B c e).δ-B*(F B c ref).δ|≤1/B:=by
  let N:=V (rounds B)
  obtain ⟨low,high,n,_,_,_,_,_,_⟩:=counts large
  have cv:10^24*N≤c:=by dsimp only [N];linarith only [high,cp,large]
  have np:0<N:=by dsimp only [N];linarith only [n]
  have bp:0<B:=by linarith only [large]
  have pos:=main n cv (clamp ref)
  have lb:1/2000≤B*(F B c ref).δ:=by
    have ff:1/200≤N*(F B c ref).δ:=pos.2.2.1
    have cmp:=mul_le_mul_of_nonneg_right high pos.1.le
    change N*(F B c ref).δ≤9*B*(F B c ref).δ at cmp
    nlinarith only [cmp,ff]
  have diff:|clip e-clip ref|≤|e-ref|:=by
    dsimp only [clip]; rcases le_total e ref with er|er
    · have z:max (-μ) (min μ e)≤max (-μ) (min μ ref):=max_le_max_left _ (min_le_min_left _ er)
      rw [abs_of_nonpos (sub_nonpos.mpr er),abs_of_nonpos (sub_nonpos.mpr z)]
      rcases le_total μ e with he|he <;> rcases le_total μ ref with hr|hr <;>
      simp [he,hr] <;> grind
    · have z:max (-μ) (min μ ref)≤max (-μ) (min μ e):=max_le_max_left _ (min_le_min_left _ er)
      rw [abs_of_nonneg (sub_nonneg.mpr er),abs_of_nonneg (sub_nonneg.mpr z)]
      rcases le_total μ e with he|he <;> rcases le_total μ ref with hr|hr <;>
      simp [he,hr] <;> grind
  have f:B*(F B c e).δ-B*(F B c ref).δ=B/N*(clip e-clip ref):=by dsimp only [F,frame,N];ring
  have coeff: B/N≤1:=by rw [div_le_one np];dsimp only [N];linarith only [low,large]
  rw [f,abs_mul,abs_of_nonneg (div_nonneg bp.le np.le)]
  refine ⟨⟨lb,(coefficients large cp (clamp ref)).1⟩,?_⟩
  exact (mul_le_mul_of_nonneg_right coeff (abs_nonneg _)).trans (by simpa using diff.trans close)
end LogisticUniformCollision.Param.Route
