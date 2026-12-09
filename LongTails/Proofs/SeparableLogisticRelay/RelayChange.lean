import Mathlib.Tactic
namespace LogisticUniformRelay
lemma product_change {a b p q A Q E F:ℝ} (aw:|a|≤A) (qu:|q|≤Q) (ab:|a-b|≤E) (pq:|p-q|≤F):
    |a*p-b*q|≤A*F+Q*E:=by
  calc |a*p-b*q|=|a*(p-q)+q*(a-b)|:=by congr 1;ring
       _≤|a*(p-q)|+|q*(a-b)|:=abs_add_le _ _
       _≤A*F+Q*E:=by simp only [abs_mul];exact add_le_add (mul_le_mul aw pq (abs_nonneg _) ((abs_nonneg _).trans aw)) (mul_le_mul qu ab (abs_nonneg _) ((abs_nonneg _).trans qu))
lemma diff_add {a b p q A B:ℝ} (h:|a-b|≤A) (k:|p-q|≤B):
    |(a+p)-(b+q)|≤A+B:=by
  rw [show (a+p)-(b+q)=(a-b)+(p-q) by ring]
  exact (abs_add_le _ _).trans (add_le_add h k)
lemma diff_sub {a b p q A B:ℝ} (h:|a-b|≤A) (k:|p-q|≤B):
    |(a-p)-(b-q)|≤A+B:=by
  rw [show (a-p)-(b-q)=(a-b)-(p-q) by ring]
  exact (abs_sub _ _).trans (add_le_add h k)
lemma diff_div {B:ℝ} (b:0<B) (x y:ℝ):|x/B-y/B|=|x-y|/B:=by rw [←sub_div,abs_div,abs_of_pos b]
lemma diff_rearrange {x y p q a b c d D V W:ℝ}
    (eq1:x=a+b+p+c) (eq2:y=d+q) (res:|(a+b+c)-d|≤D) (out:|x-y|≤V) (slack:0≤W):
    |p-q|≤D+V+W:=by
  have e: p-q=(x-y)-((a+b+c)-d):=by rw [eq1,eq2];ring
  rw [e];apply (abs_sub _ _).trans;linarith only [out,res,slack]
end LogisticUniformRelay
