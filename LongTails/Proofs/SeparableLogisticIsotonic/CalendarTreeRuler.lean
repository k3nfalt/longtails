import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeScale
import LongTails.Proofs.SeparableLogisticIsotonic.CutRuler
import LongTails.Proofs.SeparableLogisticIsotonic.CutWidth
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource.PriceTree
noncomputable section
open CutTree LogisticRenewal.Thermal

lemma heavy {K q v:ℝ} (d:ℕ) (k1:1≤K) (q1:1≤q) (lg:1≤Real.log q)
    (large:(8*(4*K^6)^(d+1))^2≤q) (cost:9*(2:ℝ)^d*Real.log q*(1+32*(2:ℝ)^d)^2≤v):
    threshold K q d<W (width K q d) v:=by
  let s:ℝ:=(2:ℝ)^d
  let y:=span q d
  let G:=(4*K^6)^(d+1)
  let T:=threshold K q d
  let x:=2*(T+1)
  let δ:=1/(32*s)
  have s1:1≤s:=one_le_pow₀ (by norm_num)
  have sp:=zero_lt_one.trans_le s1
  have dp:0<δ:=by dsimp only [δ];positivity
  have kp:=zero_lt_one.trans_le k1
  have qp:=zero_lt_one.trans_le q1
  have y1:=q1.trans (span_lower q1 d)
  have yp:0<y:=zero_lt_one.trans_le y1
  have G1:1≤G:=one_le_pow₀ (by nlinarith only [one_le_pow₀ (n:=6) k1] : 1≤4*K^6)
  have t1:1≤T:=(one_le_pow₀ (n:=2) y1).trans (threshold_lower k1 q1 d)
  have x1:1≤x:=by dsimp only [x];linarith only [t1]
  have x4:x≤4*T:=by dsimp only [x];linarith only [t1]
  have sqrt:8*G≤Real.sqrt q:=(Real.le_sqrt (by nlinarith only [G1]) qp.le).mpr large
  have sq:=Real.sq_sqrt qp.le
  have small:4*G≤q:=by nlinarith only [sqrt,sq,G1,Real.sqrt_nonneg q,mul_nonneg (Real.sqrt_nonneg q) (show 0≤Real.sqrt q-1 by linarith only [sqrt,G1])]
  have shape:T=G*y^4/q:=rfl
  have xu:x≤y^4:=by
    apply x4.trans
    rw [shape,mul_div_assoc',div_le_iff₀ qp]
    nlinarith only [mul_le_mul_of_nonneg_right small (pow_nonneg yp.le 4)]
  let j:=⌈Real.log x/Real.log 2⌉₊
  obtain ⟨cover,upper,num⟩:=CutWidth.dyadic_cover x1
  have logy:Real.log y=s*Real.log q:=by simp [y,span,Real.log_pow,s]
  have logx:=Real.log_le_log (zero_lt_one.trans_le x1) xu
  rw [Real.log_pow,logy] at logx
  have sl:1≤s*Real.log q:=one_le_mul_of_one_le_of_one_le s1 lg
  have jc:(j:ℝ)≤9*s*Real.log q:=by push_cast at logx;linarith only [num,logx,sl]
  have drift:(j:ℝ)*δ≤Real.log q/2:=by
    dsimp only [δ];rw [←div_eq_mul_one_div,div_le_iff₀ (by positivity : 0<32*s)]
    nlinarith only [jc,sl]
  have eh:Real.exp (Real.log q/2)=Real.sqrt q:=by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos qp];congr 1;ring
  have cap:(2+δ)^j≤width K q d:=by
    have smallRate:2+δ≤2*Real.exp δ:=by linarith only [Real.add_one_le_exp δ,dp]
    have pow:=pow_le_pow_left₀ (by linarith only [dp]:0≤2+δ) smallRate j
    rw [mul_pow,←Real.exp_nat_mul] at pow
    have growth:Real.exp ((j:ℝ)*δ)≤Real.sqrt q:=eh ▸ Real.exp_le_exp.mpr drift
    have endcap:8*G*Real.sqrt q≤q:=by nlinarith only [mul_le_mul_of_nonneg_right sqrt (Real.sqrt_nonneg q),sq]
    have cap':2*x*Real.sqrt q≤y^4:=by
      calc
        _ ≤ 8*T*Real.sqrt q:=mul_le_mul_of_nonneg_right (by linarith only [x4]) (Real.sqrt_nonneg q)
        _ = y^4*(8*G*Real.sqrt q)/q:=by rw [shape];ring
        _ ≤ y^4:=(div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left endcap (pow_nonneg yp.le 4))
    exact (pow.trans (mul_le_mul upper growth (Real.exp_pos _).le (by positivity : 0≤2*x))).trans
      (cap'.trans (pow_le_pow_left₀ yp.le (le_mul_of_one_le_left yp.le k1) 4))
  have fee:(j:ℝ)*(1+1/((2+δ)-2))^2≤v:=by
    rw [show 2+δ-2=δ by ring,show 1/δ=32*s by simp [δ]]
    exact (mul_le_mul_of_nonneg_right jc (sq_nonneg _)).trans cost
  have word:=CutRuler.supply (show 2<2+δ by linarith only [dp]) cap fee
  have one:1≤(2:ℕ)^j:=one_le_pow₀ (by decide)
  have count:(2:ℝ)^j-1≤W (width K q d) v:=by unfold W;exact_mod_cast word
  dsimp only [x] at cover
  linarith only [cover,count,t1]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarSource.PriceTree
