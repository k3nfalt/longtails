import Mathlib.Tactic
namespace LogisticUniformRelay
lemma one_cost {N B δ d u z t v ρ e k D E:ℝ} (n:10^6≤N) (b:10^8≤B)
    (δ0:0≤δ) (mass:1/200≤N*δ) (dp:0≤d) (up:0≤u) (zp:0≤z) (tp:0≤t) (_vp:0≤v)
    (ep:0≤e) (_gp:0≤ρ) (rs:ρ≤100*e/N) (sk:k≤e/N)
    (fast:u≤6000*(d+ρ)+600*(z/B)) (pivot:t+v≤1300*(d+ρ)+130*(z/B))
    (ghost:E≤(13*d+3*(u/B)+13*ρ+t+v)/10^6)
    (slow:D≤d+δ*(t+5*v+5*E)+18*k):
    u≤12000*(d+e)+(12000/B)*z ∧
      D≤(1+12000*δ)*d+(12000*δ/B)*z+12000*δ*e:=by
  have np:0<N:=by linarith only [n]
  have bp:0<B:=by linarith only [b]
  have re:ρ≤e:=rs.trans ((div_le_iff₀ np).mpr (by nlinarith only [mul_le_mul_of_nonneg_right n ep,ep]))
  have ss:k≤200*δ*e:=sk.trans ((div_le_iff₀ np).mpr (by nlinarith only [mul_le_mul_of_nonneg_right mass ep]))
  let Z:=z/B
  have z0:0≤Z:=div_nonneg zp bp.le
  change u≤6000*(d+ρ)+600*Z at fast
  change t+v≤1300*(d+ρ)+130*Z at pivot
  have uu:u/B≤u/10^8:=((div_le_div_iff₀ bp (by norm_num)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right b up]))
  have eg:E≤(d+e+Z)/10:=by linarith only [ghost,uu,fast,pivot,dp,ep,z0,re,tp]
  have all:t+5*v+5*E≤6501*(d+e)+651*Z:=by linarith only [pivot,eg,tp,dp,z0,ep,re]
  have exp:=mul_le_mul_of_nonneg_left all δ0
  constructor
  · rw [show 12000/B*z=12000*Z by dsimp [Z];ring]
    linarith only [fast,re,dp,ep,z0]
  · rw [show 12000*δ/B*z=12000*δ*Z by dsimp [Z];ring]
    nlinarith only [slow,exp,ss,mul_nonneg δ0 dp,mul_nonneg δ0 ep,mul_nonneg δ0 z0]
end LogisticUniformRelay
