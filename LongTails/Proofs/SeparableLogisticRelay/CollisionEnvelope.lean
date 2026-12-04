import LongTails.Proofs.SeparableLogisticRelay.CollisionNominal
namespace LogisticUniformCollision
namespace Model
lemma far {r e μ:ℝ} (ep:0≤μ) (ed:|e|≤μ) (r0:0≤r) (below:r≤1-1000*μ) :
    u r e≤ -100*μ ∧ v r e≤ -60*μ := by
  have ru : r≤1 := by linarith only [ep,below]
  have x:= (mul_le_mul_of_nonneg_right (abs_le.mp ed).2 r0).trans (mul_le_of_le_one_right ep ru)
  dsimp only [u,v];constructor <;> nlinarith only [x,below,ep]
lemma early {r μ:ℝ} (ep:0<μ) (sm:μ≤1/10000) (r0:0≤r) (below:r≤1+μ) :
    u r (-μ)≤ -μ ∧ v r (-μ)≤ -μ := by
  have e:=mul_nonneg ep.le r0
  dsimp only [u,v]
  by_cases near : 1/2≤r
  · have h:=mul_le_mul_of_nonneg_left near ep.le
    constructor <;> nlinarith only [e,below,h,ep]
  · push Not at near;constructor <;> nlinarith only [e,near,sm]
lemma fringe {r e μ:ℝ} (ep:0≤μ) (sm:μ≤1/10000) (ed:|e|≤μ) (r0:1-1001*μ≤r)
    (r1:r≤1) (d:ℝ) (d0:0≤d) (d1:d≤1) :
    -252*μ≤v r e+d*(u r e) := by
  have rp:0≤r:=by linarith only [r0,sm]
  have low := (abs_le.mp ed).1
  have x := mul_le_mul_of_nonneg_right low rp
  have y := mul_le_of_le_one_right ep r1
  have ua : -129*μ≤u r e := by dsimp only [u];nlinarith only [x,y,r0,ep]
  have va : -121*μ≤v r e := by dsimp only [v];nlinarith only [x,y,r0,ep]
  have lb:=mul_le_mul_of_nonneg_left ua d0
  have cmp:=mul_le_mul_of_nonneg_right d1 ep
  nlinarith only [lb,cmp,va,ep]
lemma high {μ d:ℝ} (ep:0≤μ) (d0:0≤d) : 26*μ≤v 1 μ+d*u 1 μ := by
  dsimp only [u,v];nlinarith only [mul_nonneg d0 ep,ep]
end Model
end LogisticUniformCollision
