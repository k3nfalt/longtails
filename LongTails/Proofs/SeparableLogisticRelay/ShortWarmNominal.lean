import LongTails.Proofs.SeparableLogisticRelay.ShortWarmFlow

namespace LogisticUniformCollision.ShortSeed

open Real Set

noncomputable def select (Y:ℝ):Bool:=decide (3/16≤Y)

lemma nominal_rates {g:Frame} {Y:ℝ} (G:LowGeometry g) (top:Y≤188/1000) :
    let hi:=select Y;let q:=dose hi g Y;let F:=force hi g Y;let D:=drag hi g Y
    q∈Icc (1/5:ℝ) 1 ∧ F∈Icc (-(3:ℝ)) 1 ∧
    (hi=true → F∈Icc (3/10:ℝ) (1/2) ∧ D∈Icc (-5*g.δ) (-2*g.δ)) ∧
    (hi=false → F∈Icc (-(28/10):ℝ) (-(27/10):ℝ) ∧ D∈Icc (25*g.δ) (27*g.δ)) :=by
  intro hi q F D
  let K:=g.K+g.b/g.a
  have kp:0≤K:=by change 0≤g.K+g.b/g.a;linarith only [G.tilt.1]
  have ku:K≤10:=by change g.K+g.b/g.a≤10;linarith only [G.tilt.2]
  have dp:0≤g.δ:=by linarith only [G.scale.1,G.scale.2]
  have eq:D=g.s*q-K*g.δ*F:=rfl
  have gain:0<g.d:=by linarith only [G.coupling.1]
  by_cases up:3/16≤Y
  · have z:hi=true:=by dsimp only [hi,select];simp [up]
    have p:pivot hi g Y∈Icc (747/1000:ℝ) (752/1000):=by
      rw [z];change (g.b-Y)/g.d∈_
      constructor
      · apply (le_div_iff₀ gain).mpr;linarith only [G.cross.1,top,G.coupling.2]
      · apply (div_le_iff₀ gain).mpr;linarith only [G.cross.2,up,G.coupling.1]
    have v:q∈Icc (329/1000:ℝ) (339/1000):=by
      change (dose hi g Y)∈_;rw [z];change (2*g.a-1-pivot true g Y)/g.d∈_
      rw [z] at p
      constructor
      · apply (le_div_iff₀ gain).mpr;linarith only [G.axial.1,p.2,G.coupling.2]
      · apply (div_le_iff₀ gain).mpr;linarith only [G.axial.2,p.1,G.coupling.1]
    have ff:F∈Icc (3/10:ℝ) (1/2):=by
      change 1+pivot hi g Y-4*q∈_;constructor <;> linarith only [p.1,p.2,v.1,v.2]
    have g0:0≤g.s*q:=mul_nonneg G.scale.1 (by linarith only [v.1])
    have g1:g.s*q≤g.δ/10000:=(mul_le_of_le_one_right G.scale.1 (by linarith only [v.2])).trans G.scale.2
    have K0 : (94999/10000)*(3/10:ℝ)≤K*F:=mul_le_mul G.tilt.1 ff.1 (by norm_num) kp
    have K1 : K*F≤10*(1/2:ℝ):=mul_le_mul ku ff.2 (by linarith only [ff.1]) (by norm_num)
    refine ⟨⟨by linarith only [v.1],by linarith only [v.2]⟩,⟨by linarith only [ff.1],by linarith only [ff.2]⟩,fun _=>⟨ff,?_⟩,by simp [z]⟩
    constructor <;> nlinarith only [eq,g0,g1,mul_le_mul_of_nonneg_left K0 dp,mul_le_mul_of_nonneg_left K1 dp,dp]
  · have z:hi=false:=by dsimp only [hi,select];simp [up]
    have dose0:q=1:=by dsimp only [q];rw [z];rfl
    have ff:F∈Icc (-(2751/1000):ℝ) (-(2749/1000):ℝ):=by
      change (force hi g Y)∈_;rw [z];change 1+(2*g.a-1-g.d)-4*1∈_
      constructor <;> linarith only [G.axial.1,G.axial.2,G.coupling.1,G.coupling.2]
    have K0 : (94999/10000)*(2749/1000:ℝ)≤K*(-F):=mul_le_mul G.tilt.1 (by linarith only [ff.2]) (by norm_num) kp
    have K1 : K*(-F)≤(95001/10000)*(2751/1000:ℝ):=mul_le_mul G.tilt.2 (by linarith only [ff.1]) (by linarith only [ff.2]) (by norm_num)
    refine ⟨by rw [dose0];constructor <;> norm_num,⟨by linarith only [ff.1],by linarith only [ff.2]⟩,by simp [z],
      fun _=>⟨⟨by linarith only [ff.1],by linarith only [ff.2]⟩,?_⟩⟩
    rw [dose0,mul_one] at eq
    constructor <;> nlinarith only [eq,G.scale.1,G.scale.2,mul_le_mul_of_nonneg_left K0 dp,mul_le_mul_of_nonneg_left K1 dp,dp]

end LogisticUniformCollision.ShortSeed
