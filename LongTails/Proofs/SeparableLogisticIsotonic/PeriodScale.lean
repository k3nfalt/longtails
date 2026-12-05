import LongTails.Proofs.SeparableLogisticIsotonic.PeriodCost
namespace LogisticRenewal.Period.Size
noncomputable section
def gain (L:ℝ):ℝ:=1024*L^3
def d (L:ℝ):ℝ:=1/(4*L)
def a (L:ℝ):ℝ:=1-d L
lemma gains {L:ℝ} (l:2≤L):0<gain L ∧ 0<d L ∧ 0<a L ∧ a L≤1 ∧ a L^2+2*(d L)^2+d L≤1:=by
  have l0:0<L:=by linarith
  have d0:0<d L:=by unfold d;positivity
  have d1:d L≤1/8:=by unfold d;apply one_div_le_one_div_of_le (by norm_num);linarith
  refine ⟨by unfold gain;positivity,d0,by unfold a;linarith,by unfold a;linarith,?_⟩
  unfold a;nlinarith only [mul_nonneg d0.le (show 0≤1/8-d L by linarith)]
lemma axis {L c cost:ℝ} (ll:2≤L) (cc:c≤L) (room:cost+18≤c):
    16+cost/(a L)^2≤c:=by
  have al:0<a L:=(gains ll).2.2.1
  have hn:0<4*L:=by linarith
  have Δ:d L*(4*L)=1:=by rw [d,one_div_mul_cancel hn.ne']
  have small:=mul_le_mul_of_nonneg_right cc ((gains ll).2.1.le)
  have n:(d L)^2≥0:=sq_nonneg _
  have lo:cost≤(c-16)*(a L)^2:=by
    by_cases c0:16≤c
    · unfold a
      nlinarith only [small,Δ,room,(gains ll).2.1.le,mul_nonneg (sub_nonneg.mpr c0) n]
    · have al1: (a L)^2≤1:=by nlinarith only [(gains ll).2.2.2.1,mul_nonneg al.le (sub_nonneg.mpr (gains ll).2.2.2.1)]
      nlinarith only [mul_nonneg (show 0≤16-c by linarith) (sub_nonneg.mpr al1),room]
  linarith only [(div_le_iff₀ (sq_pos_of_pos al)).mpr lo]
lemma flags {L f g κ Z:ℝ} (ll:2≤L) (ff:1≤f) (next:g≤L*f^2)
    (cover:Z≤L*f^2) (kn:0≤κ) (kl:κ≤L) :
    κ*(gain L*f+gain L*g)+κ*gain L*Z≤ d L*(gain L*f)^2:=by
  have gp:0<gain L:=(gains ll).1
  have facil:f≤f^2:=by nlinarith only [sq_nonneg (f-1),ff]
  have both:f+g+Z≤(1+2*L)*f^2:=by linarith only [facil,next,cover]
  have amt:=mul_le_mul_of_nonneg_left both kn
  have κcap:=mul_le_mul_of_nonneg_right kl (show 0≤(1+2*L)*f^2 by positivity)
  have lemma1 : L*(1+2*L)≤d L*gain L:=by
    unfold gain d;field_simp; nlinarith only [mul_nonneg (show 0≤L by linarith) (show 0≤L-1 by linarith),ll,
      mul_nonneg (sq_nonneg L) (show 0≤L-1 by linarith)]
  have bound:=mul_le_mul_of_nonneg_right lemma1 (sq_nonneg f)
  have get:κ*(f+g+Z)≤d L*gain L*f^2:=by linarith only [amt,κcap,bound]
  nlinarith only [mul_le_mul_of_nonneg_left get gp.le]
lemma warm_polynomial {L b K O:ℝ} {n m:ℕ} (ll:2≤L) (b0:1≤b) (f:n≤L*b) (o:m≤L*b)
    (gc:0≤O) (oc:O≤L) (kc:0≤K) (kk:K≤8*gain L*L*b) :
    (n:ℝ)*(O+K)^2+m*(2*(O+K))^2 ≤
      (128*(gain L)*L^3*b*Real.sqrt b)^2*(d L)^2:=by
  have lminus:0≤L-1:=by linarith
  have l405:0≤1024*L-405:=by linarith
  have gp:1≤gain L:=by unfold gain; nlinarith only [ll,show 0≤L^2*(L-1) by positivity,sq_nonneg (L-1)]
  have lb:0≤L*b:=by positivity
  have o1:L≤gain L*L*b:=calc
    L≤L*b:=by nlinarith only [mul_nonneg (show 0≤L by linarith) (sub_nonneg.mpr b0)]
    _≤gain L*L*b:=by nlinarith only [mul_nonneg (sub_nonneg.mpr gp) lb]
  have top:O+K≤9*gain L*L*b:=by linarith only [oc,kk,o1]
  have factor:(O+K)^2≤(9*gain L*L*b)^2:=pow_le_pow_left₀ (add_nonneg gc kc) top 2
  have u:=mul_le_mul f factor (sq_nonneg (O+K)) lb
  have v:=mul_le_mul o factor (sq_nonneg (O+K)) lb
  have hn:0<4*L:=by linarith
  have eq:d L*(4*L)=1:=by rw [d,one_div_mul_cancel hn.ne']
  have red:128*gain L*L^3*b*Real.sqrt b*d L=32*gain L*L^2*b*Real.sqrt b:=by linear_combination 32*gain L*L^2*b*Real.sqrt b*eq
  rw [←mul_pow,red];have bs:=Real.sq_sqrt (by linarith:0≤b)
  have t:0≤(1024*L-405)*(gain L)^2*L^3*b^3:=by positivity
  nlinarith only [u,v,t,congrArg (fun x:ℝ=>1024*(gain L)^2*L^4*b^2*x) bs]
end
end LogisticRenewal.Period.Size
