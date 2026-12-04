import LongTails.Proofs.SeparableLogisticRelay.RelayRemainder
namespace LogisticUniformCollision.RelayLip
open Replay Warm LogisticUniformRelay Set
lemma exact_sums (f:Frame) (w:State) {B:ℝ} (b:0<B) (a:f.a≠0):
    let Q:=r B f w
    let x:=w.X f B/B
    let z:=(orbit B f w 3).X f B/B
    let m:=(orbit B f w 1).third f
    Q 0 1+f.d*Q 1 2=x-z+2*f.a-1+(f.a*e₁ Q-e₂ Q-f.d*e₃ Q) ∧
    m-f.d*Q 0 1=W w f-f.b-f.b/f.a*x+(f.b*(1-Q 0 0)+f.z*Q 0 2):=by
  intro Q x z m
  constructor
  · have h:=(three w f B).1
    change (orbit B f w 3).X f B=w.X f B+B*(2*f.a-1-Q 0 1-f.d*Q 1 2+f.a*e₁ Q-e₂ Q-f.d*e₃ Q) at h
    dsimp only [x,z];rw [h];field_simp [b.ne'];ring
  · have h:=third_next w f B a
    change B*m=B*(W w f-f.b+f.d*Q 0 1)-f.b/f.a*w.X f B+B*(f.b*(1-Q 0 0)+f.z*Q 0 2) at h
    dsimp only [x];field_simp [b.ne',a] at h ⊢;linear_combination h
lemma signed_fast {d d' x x' z z' a a' e e' t t' v v' ρ E:ℝ}
    (F:t+d*v=x-z+2*a-1+e) (G:t'+d'*v'=x'-z'+2*a'-1+e')
    (ag:|a-a'|≤ρ) (dg:|d-d'|≤ρ) (rest:|e-e'|≤E+ρ/50) (q:|v'|≤1):
    |(t-t')+d*(v-v')|≤|x-x'|+|z-z'|+E+4*ρ:=by
  have id:(t-t')+d*(v-v')=(x-x')-(z-z')+2*(a-a')+(e-e')-(d-d')*v':=by linear_combination F-G
  have m:|(d-d')*v'|≤ρ:=by rw [abs_mul];simpa only [mul_one] using mul_le_mul dg q (abs_nonneg _) ((abs_nonneg _).trans dg)
  rw [id]
  have u:=abs_sub (x-x') (z-z')
  have v:=abs_add_le ((x-x')-(z-z')) (2*(a-a'))
  rw [abs_mul (2:ℝ),abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at v
  have v1:=abs_add_le ((x-x')-(z-z')+2*(a-a')) (e-e')
  have v2:=abs_sub ((x-x')-(z-z')+2*(a-a')+(e-e')) ((d-d')*v')
  nlinarith only [u,v,v1,v2,rest,m,ag,abs_nonneg (a-a')]
lemma signed_middle {d d' x x' m m' w w' b b' φ φ' e e' t t' D ρ E:ℝ}
    (F:m-d*t=w-b-φ*x+e) (G:m'-d'*t'=w'-b'-φ'*x'+e')
    (wg:|w-w'|≤11*D+ρ) (bb:|b-b'|≤ρ) (fr:|φ-φ'|≤3*ρ) (f:|φ|≤1)
    (sx:|x'|≤1/100) (dg:|d-d'|≤ρ) (q:|t'|≤1) (rest:|e-e'|≤E+ρ/50):
    |(m-m')-d*(t-t')|≤11*D+|x-x'|+E+4*ρ:=by
  have zb:=product_change f sx fr (le_refl |x-x'|)
  have v:=diff_add (diff_sub (diff_sub wg bb) zb) rest
  have ma:|(d-d')*t'|≤ρ:=by rw [abs_mul];simpa only [mul_one] using mul_le_mul dg q (abs_nonneg _) ((abs_nonneg _).trans dg)
  have id:(m-m')-d*(t-t')=((w-b-φ*x+e)-(w'-b'-φ'*x'+e'))+(d-d')*t':=by linear_combination F-G
  rw [id];apply (abs_add_le _ _).trans
  nlinarith only [v,ma,abs_nonneg (d-d'),dg]
end LogisticUniformCollision.RelayLip
