import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes
noncomputable def theta (g d b₀ b₁ : ℝ) := g*d-2*g^2*(b₀+b₁)
noncomputable def corrected (A g x y : ℝ) := A-4*g^2*(x+y)

lemma basal_step (A g d x y f e p q h seed b₀ b₁ z : ℝ) :
    corrected (A+h*g^2*(4*p+4*q)+g*d*seed) g
      (x+h*(p+f)+b₀*seed/2) (y+h*(q+e)+b₁*seed/2)-theta g d b₀ b₁*(z+seed)=
    (corrected A g x y-theta g d b₀ b₁*z)-4*h*g^2*(f+e) := by
  unfold corrected theta; ring

lemma raw (g₀ g₁ g₂ d₀ d₁ d₂ z b₀ b₁ c₀ c₁ M U V X Y C D private' a : ℝ)
    (h₀ : g₀≠0) (h₁ : g₁≠0) (h₂ : g₂≠0) :
    let θ₁ := theta g₁ d₁ b₀ b₁
    let θ₂ := theta g₂ d₂ c₀ c₁
    let A := M+g₀*d₀*z
    let B := U+θ₁*z+4*g₁^2*(X+Y)
    let E := V+θ₂*z+4*g₂^2*(C+D)
    let w := private'+a*z
    d₀*(A/g₀)+d₁*(B/g₁)+d₂*(E/g₂)+2*(b₀*X+b₁*Y+c₀*C+c₁*D)+a*w=
      (d₀*(M/g₀)+d₁*(U/g₁+4*g₁*(X+Y))+d₂*(V/g₂+4*g₂*(C+D))+
        2*(b₀*X+b₁*Y+c₀*C+c₁*D)+a*private')+
      (d₀^2+d₁*(θ₁/g₁)+d₂*(θ₂/g₂)+a^2)*z := by
  dsimp only
  field_simp
  ring

lemma slope_bounds {g b₀ b₁ : ℝ} (hp : 0<g) (hg : g≤1/8) (h₀ : |b₀|≤1/6) (h₁ : |b₁|≤1/6) :
    theta g (1/8) b₀ b₁/g ∈ Set.Icc (1/32:ℝ) (1/4) := by
  rw [theta,Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  have H := abs_add_le b₀ b₁
  have hm : |b₀+b₁|≤1/3 := by linarith only [H,h₀,h₁]
  have hs := mul_le_mul_of_nonneg_left hg hp.le
  constructor <;> nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hm).1 (sq_nonneg g),
    mul_le_mul_of_nonneg_left (abs_le.mp hm).2 (sq_nonneg g),hs,hp]

lemma logarithmic_leak {g h K : ℝ} (hg : 0<g) (hk : 0<K)
    (hh : h ≤ K*Real.log (1/g^2)) :
    g*Real.log (1/g^2)≤2*Real.exp (-h/(4*K)) := by
  let t := Real.log (1/g)
  have he : Real.exp t=1/g := Real.exp_log (by positivity)
  have hlog : Real.log (1/g^2)=2*t := by dsimp only [t]; rw [one_div,Real.log_inv,Real.log_pow,one_div,Real.log_inv]; ring
  rw [hlog] at hh ⊢
  have hhalf : t ≤ Real.exp (t/2) := by
    have H := Real.add_one_le_exp (t/2-Real.log 2)
    have H' : Real.exp (t/2-Real.log 2) = Real.exp (t/2)/2 := by
      rw [Real.exp_sub,Real.exp_log (by norm_num)]
    rw [H'] at H
    linarith only [H,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hneg : Real.exp (-(t/2))≤Real.exp (-h/(4*K)) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity)]
    linarith only [hh]
  have eq : g*Real.exp (t/2)=Real.exp (-(t/2)) := by
    have H : Real.exp (-(t/2))*Real.exp t=Real.exp (t/2) := by rw [←Real.exp_add]; congr 1; ring
    rw [he] at H; field_simp at H; linarith only [H]
  nlinarith only [mul_le_mul_of_nonneg_left hhalf hg.le,eq,hneg]

end LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes

lemma log_room {h : ℝ} (hh : (2:ℝ)^16384≤h) : (2:ℝ)^150*Real.log h≤h := by
  have hp : 0<h := lt_of_lt_of_le (by positivity) hh
  have x := Real.sqrt_nonneg h
  have sq := Real.sq_sqrt hp.le
  have low : (2:ℝ)^151≤Real.sqrt h :=
    (Real.le_sqrt (by positivity) hp.le).mpr ((show ((2:ℝ)^151)^2≤2^16384 by rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hh)
  have logx := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp)
  rw [Real.log_sqrt hp.le] at logx
  nlinarith only [mul_le_mul_of_nonneg_left low x,sq,mul_le_mul_of_nonneg_left logx (show 0≤(2:ℝ)^151 by positivity)]

lemma leak_budget {h g a : ℝ} (T : ℕ) (hh : (2:ℝ)^16384≤h) (hg : 0<g) (hc : g≤1)
    (cutoff : h≤2^130*Real.log (1/g^2)) (ha : a∈Set.Icc (0:ℝ) h) (timecap : (T:ℝ)*g^2≤2*h) :
    g*(1+Real.log (1+a*(T:ℝ)))≤1/h^4096 := by
  have hp : 0<h := lt_of_lt_of_le (by positivity) hh
  have h16 : 16≤h := (show (16:ℝ)≤2^16384 by calc (16:ℝ)=(2:ℝ)^4 := by norm_num
                                          _≤2^16384 := pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hh
  have room := log_room hh
  have hln := Real.log_nonneg (by linarith only [h16] : 1≤h)
  have G : 1≤Real.log (1/g^2) := by
    have q : (2:ℝ)^130≤h := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by norm_num : 130≤16384)).trans hh
    linarith only [q,cutoff]
  have l : Real.log h≤Real.log (1/g^2) := by linarith only [room,cutoff,hln]
  have g2 : g^2≤1 := pow_le_one₀ hg.le hc
  have fac : 1+a*(T:ℝ)≤h^3/g^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hg)]
    have H := mul_le_mul_of_nonneg_left timecap ha.1
    have J := mul_le_mul_of_nonneg_right ha.2 (show 0≤2*h by positivity)
    have K := mul_le_mul_of_nonneg_right (show 3≤h by linarith only [h16]) (sq_nonneg h)
    nlinarith only [H,J,K,g2,sq_nonneg (h-1),h16]
  have lp : 0<1+a*(T:ℝ) := by positivity [ha.1]
  have M := Real.log_le_log lp fac
  rw [div_eq_mul_inv, Real.log_mul (pow_ne_zero _ hp.ne') (inv_ne_zero (sq_pos_of_pos hg).ne'),Real.log_pow,←one_div] at M
  have U : 1+Real.log (1+a*(T:ℝ))≤5*Real.log (1/g^2) := by linarith only [M,l,G]
  have leak := logarithmic_leak hg (by norm_num : (0:ℝ)<2^130) cutoff
  have E : Real.exp (-h/(4*2^130))≤1/h^4097 := by
    rw [show -h/(4*2^130)= -(h/(4*2^130)) by ring,Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (pow_pos hp _)
    have H' : (4097:ℝ)*Real.log h≤h/(4*2^130) := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<4*2^130)]
      linarith only [room,hln]
    have H := Real.exp_le_exp.mpr H'
    rw [show (4097:ℝ)*Real.log h=(4097:ℕ)*Real.log h by norm_num,Real.exp_nat_mul,Real.exp_log hp] at H
    exact H
  have J : (10:ℝ)*(1/h^4097)≤1/h^4096 := by
    rw [show h^4097=h*h^4096 by ring];field_simp
    linarith only [h16]
  apply ((mul_le_mul_of_nonneg_left U hg.le).trans _).trans J
  linarith only [leak,E]

end LongTails.Proofs.SeparableLogisticExtremeMargin.SeedAxes
