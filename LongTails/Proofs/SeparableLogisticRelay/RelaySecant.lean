import Mathlib.Tactic
namespace LogisticUniformRelay
lemma high_secant {u t v D ρ z B e : ℝ} (ud:0≤u) (_td:0≤t) (vd:0≤v) (sl:0≤D)
    (rp:0≤ρ) (zp:0≤z) (bp:10000≤B) (_ep:0≤e)
    (odds:u≤16*t) (firstError:e≤(D+ρ)/100+(u/B)/100+(t+v)/1000)
    (fast:(7/10)*v≤t+z/B+u/B+5*e+2*ρ)
    (middle:(7/10)*t≤12*(D+ρ)+2*(u/B)+20*(v/B)+4*e) :
    u≤600*(D+ρ)+600*(z/B) ∧ t+v≤130*(D+ρ)+130*(z/B) :=by
  have b:0<B:=by linarith only [bp]
  let Z:=z/B
  have nz:0≤Z:=div_nonneg zp b.le
  have uu:u/B≤u/10000:=(div_le_div_iff₀ b (by norm_num)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right bp ud])
  have vv:v/B≤v/10000:=(div_le_div_iff₀ b (by norm_num)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right bp vd])
  change 7/10*v≤t+Z+u/B+5*e+2*ρ at fast
  change u≤600*(D+ρ)+600*Z ∧ t+v≤130*(D+ρ)+130*Z
  constructor <;> linarith only [ud,vd,sl,rp,nz,odds,firstError,fast,middle,uu,vv]
lemma low_secant {u t v D ρ z B e : ℝ} (ud:0≤u) (_td:0≤t) (_vd:0≤v) (sl:0≤D)
    (rp:0≤ρ) (zp:0≤z) (bp:10000≤B) (_ep:0≤e)
    (odds:u≤16*t) (firstError:e≤(D+ρ)/100+(u/B)/100+(t+v)/1000)
    (fast:t≤v+z/B+u/B+5*e+2*ρ)
    (middle:v≤(t+D+ρ+u/B+4*e)/100):
    u≤100*(D+ρ)+100*(z/B) ∧ t+v≤10*(D+ρ)+10*(z/B) :=by
  have b:0<B:=by linarith only [bp]
  let Z:=z/B
  have nz:0≤Z:=div_nonneg zp b.le
  have uu:u/B≤u/10000:=(div_le_div_iff₀ b (by norm_num)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right bp ud])
  change t≤v+Z+u/B+5*e+2*ρ at fast
  change u≤100*(D+ρ)+100*Z ∧ t+v≤10*(D+ρ)+10*Z
  constructor <;> linarith only [ud,sl,rp,nz,odds,firstError,fast,middle,uu]
end LogisticUniformRelay
