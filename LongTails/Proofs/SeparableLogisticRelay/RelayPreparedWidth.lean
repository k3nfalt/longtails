import Mathlib.Tactic
namespace LogisticUniformRelay
lemma narrow {B δ ρ d D:ℝ} {T m:ℕ} (large:10^50≤B) (δ0:0<δ) (pitch:B*δ≤1/1000)
    (size:1/2000≤B*δ) (lo:B/200000≤(T:ℝ)) (rp:0≤ρ)
    (width:ρ≤2/(2:ℝ)^(T+m)) (seed:d≤10^6*ρ*Real.exp (B/10^6))
    (dist:D≤(1+48000*δ)^(T+10*m)*(d+ρ)+4*(12000*δ/B)*16):
    D≤δ/100000:=by
  have b:0<B:=by linarith only [large]
  have ex:1≤Real.exp (B/10^6):=Real.one_le_exp_iff.mpr (by positivity)
  have init:d+ρ≤(10^6+1)*ρ*Real.exp (B/10^6):=by nlinarith only [seed,mul_le_mul_of_nonneg_left ex rp]
  have mm:0<1+48000*δ:=by positivity
  let k:=T+10*m
  have power:(1+48000*δ)^k≤Real.exp ((k:ℝ)*(48000*δ)):=by
    rw [Real.exp_nat_mul];apply pow_le_pow_left₀ mm.le;linarith only [Real.add_one_le_exp (48000*δ)]
  have halv:ρ≤2*Real.exp (-((T:ℝ)+(m:ℝ))*Real.log 2):=by
    have id:Real.exp (-((T:ℝ)+(m:ℝ))*Real.log 2)=((2:ℝ)^(T+m))⁻¹:=by
      rw [neg_mul,Real.exp_neg,←Nat.cast_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [id];simpa only [div_eq_mul_inv] using width
  have hδ:48000*δ≤1/100:=by
    by_contra! no
    nlinarith only [mul_lt_mul_of_pos_left no b,pitch,large]
  have neg:(k:ℝ)*(48000*δ)+B/10^6-((T:ℝ)+(m:ℝ))*Real.log 2≤ -(B/10^6):=by
    have h2:(1/2:ℝ)≤Real.log 2:=by have h:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2);norm_num at h ⊢;linarith only [h]
    have l:=mul_le_mul_of_nonneg_left h2 (by positivity:0≤(T:ℝ)+(m:ℝ))
    have p:=mul_le_mul_of_nonneg_left hδ (by positivity:0≤(k:ℝ))
    dsimp only [k] at p ⊢;push_cast at p ⊢
    nlinarith only [p,l,lo,Nat.cast_nonneg m (α:=ℝ)]
  have lim:Real.exp (-(B/10^6))≤1/B^2:=by
    rw [Real.exp_neg,←one_div,one_div_le_one_div (Real.exp_pos _) (by positivity)]
    have z:=Real.add_one_le_exp (B/(3*10^6))
    have p:=pow_le_pow_left₀ (by positivity : 0≤B/(3*10^6)) (show B/(3*10^6)≤Real.exp (B/(3*10^6)) by linarith only [z]) 3
    rw [←Real.exp_nat_mul] at p
    norm_num at p
    rw [show 3*(B/3000000)=B/10^6 by ring] at p
    have h:=mul_le_mul_of_nonneg_right large (sq_nonneg B)
    nlinarith only [p,h,sq_nonneg B]
  have A: (1+48000*δ)^k*(d+ρ)≤2*(10^6+1)*Real.exp (-(B/10^6)):=by
    have a:=mul_le_mul_of_nonneg_left init (pow_nonneg mm.le k)
    have a':=mul_le_mul_of_nonneg_right power (show 0≤(10^6+1)*ρ*Real.exp (B/10^6) by positivity)
    have y:=mul_le_mul_of_nonneg_left halv (show 0≤(10^6+1)*Real.exp ((k:ℝ)*(48000*δ))*Real.exp (B/10^6) by positivity)
    have eq:Real.exp ((k:ℝ)*(48000*δ))*Real.exp (B/10^6)*Real.exp (-((T:ℝ)+(m:ℝ))*Real.log 2)=Real.exp ((k:ℝ)*(48000*δ)+B/10^6-((T:ℝ)+(m:ℝ))*Real.log 2):=by rw [←Real.exp_add,←Real.exp_add];congr 1;ring
    have e:=Real.exp_le_exp.mpr neg
    rw [←eq] at e
    nlinarith only [a,a',y,e]
  have bound:=mul_le_mul_of_nonneg_left lim (by norm_num:0≤(2:ℝ)*(10^6+1))
  change D≤(1+48000*δ)^k*(d+ρ)+_ at dist
  have rough:D≤2*(10^6+1)*(1/B^2)+4*(12000*δ/B)*16:=by linarith only [dist,A,bound]
  apply rough.trans
  field_simp [b.ne']
  nlinarith only [mul_le_mul_of_nonneg_right size b.le,large,pitch]
end LogisticUniformRelay
