import LongTails.Proofs.SeparableLogisticMarked.Determinant
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Chebyshev

namespace LongTails.Proofs.SeparableLogisticMarked

open Matrix
open scoped RealInnerProductSpace MatrixOrder
namespace ObtuseClock
noncomputable section
variable {I E E':Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
omit [Fintype I] in
lemma monotoneRows (x:I→E)(z:I→E')(dom:∀i j,⟪z i,z j⟫≤⟪x i,x j⟫)
    {q B m:ℝ}{F:Finset I}{n:ℕ}(tree:WeightedReturn.MarkTree z q B m F n):
    WeightedReturn.MarkTree x q B m F n:=by
  induction tree with
  | empty=>exact .empty
  | extend _ len ih=>exact ih.extend len
  | layer F b H Hmax σ K sp su kp bn sum hm support rates _ ih=>
    have gain j:WeightedReturn.gain z F b j≤WeightedReturn.gain x F b j:=Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (dom j i) (bn i hi)
    have price j:WeightedReturn.price x F b H j≤WeightedReturn.price z F b H j:=by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (max_le_max_left _ (neg_le_neg (dom j i))) (mul_nonneg (bn i hi) (Nat.cast_nonneg _))
    exact .layer F b H Hmax σ K sp su kp bn sum hm (fun i hi=>(support i hi).trans (gain i))
      (fun i hi=>(price i).trans ((rates i hi).trans (mul_le_mul_of_nonneg_left (gain i) kp))) ih
lemma realizeMatrix (H:Matrix I I ℝ)(pd:H.PosDef):
    ∃z:I→EuclideanSpace ℝ I,∀i j,⟪z i,z j⟫=H i j:=by
  obtain ⟨A,e⟩:=CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pd.posSemidef.nonneg
  refine ⟨fun i=>WithLp.toLp 2 (A.col i),?_⟩
  intro i j
  rw [e,Matrix.star_eq_conjTranspose]
  simp [PiLp.inner_apply,Matrix.mul_apply,Matrix.col_apply,mul_comm]
end
end ObtuseClock

open Matrix
open scoped RealInnerProductSpace
namespace ObtuseClock
noncomputable section
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def clipped (G:Matrix I I ℝ):Matrix I I ℝ:=Matrix.of fun i j=>if i=j then G i j else min 0 (G i j)
lemma clippedEnergy (G:Matrix I I ℝ)(δ:ℝ)(dn:0≤δ)(small:∀i j,i≠j→G i j≤δ)(v:I→ℝ)(vn:∀i,0≤v i):
    energy G v≤energy (clipped G) v+δ*(∑i,v i)^2:=by
  have le(i j):G i j≤clipped G i j+δ:=by
    change _ ≤(if i=j then G i j else min 0 (G i j))+δ
    by_cases ij:i=j
    · simp [ij,dn]
    · simp only [ij,↓reduceIte]
      rcases le_total 0 (G i j) with ge|ge
      · simpa [ge] using small i j ij
      · simp [ge,dn]
  have cell(i j):v i*(G i j*v j)≤v i*((clipped G i j)*v j)+δ*v i*v j:=by
    have z:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le i j) (vn j)) (vn i)
    linarith only [z]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>cell i j))
  have rhs:(∑ i, v i*(∑j,v j))=(∑i,v i)^2:=by rw [←Finset.sum_mul,pow_two]
  simpa only [energy,dotProduct,mulVec,Finset.sum_add_distrib,←Finset.mul_sum,mul_assoc,rhs] using all
end
end ObtuseClock

open Matrix
open scoped RealInnerProductSpace MatrixOrder
namespace ObtuseClock
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma tightSurrogate {n:ℕ}(np:0<n)(x:Fin n→E)(H:Matrix (Fin n) (Fin n) ℝ)(herm:H.IsHermitian)
    (diag:∀i,H i i≤1)(off:∀i j,i≠j→H i j≤0)(dom:∀i j,H i j≤⟪x i,x j⟫)
    (g q B m:ℝ)(gp:0<g)(gu:g≤1)
    (sep:∀v:Fin n→ℝ,(∀i,0≤v i)→g^2*(∑i,v i)^2≤energy H v)
    (qh:1≤q)(bp:0<B)(mp:0<m)(temp:16*q≤B*m*g^2):
    WeightedReturn.MarkTree x q B m Finset.univ ⌈(10000*((n:ℝ)+1)*(q+1))^n/(g^2*(2-g^2))^(n/2)⌉₊:=by
  have pd:=definite H herm off g gp sep
  obtain ⟨z,eq⟩:=realizeMatrix H pd
  let one:Fin n→ℝ:=fun _=>1
  let a:=H⁻¹ *ᵥ one
  let u:=g • ∑i,a i • z i
  have ha:H *ᵥ a=one:=by dsimp [a];rw [mulVec_mulVec,H.mul_nonsing_inv (isUnit_iff_ne_zero.mpr pd.det_pos.ne'),one_mulVec]
  have margin(j):⟪u,z j⟫=g:=by
    simp only [u,real_inner_smul_left,sum_inner]
    have t:=congrFun ha j
    change (∑i,H j i*a i)=1 at t
    have aeq:(∑i,a i*⟪z i,z j⟫)=(∑i,H j i*a i):=by
      apply Finset.sum_congr rfl; intro i _
      rw [real_inner_comm (z j) (z i),eq,mul_comm]
    rw [aeq,t,mul_one]
  have un:‖u‖≤1:=by
    have id:‖u‖^2=g^2*energy H⁻¹ one:=by
      rw [←real_inner_self_eq_norm_sq]
      conv_lhs=>rhs;rw [show u=g • ∑i,a i • z i from rfl]
      simp only [real_inner_smul_right,inner_sum,margin]
      simp [energy,dotProduct,one,a,Finset.mul_sum,pow_two,mul_assoc,mul_comm]
    have bound:=inverseMargin H pd off g gp sep
    change energy H⁻¹ one≤1/g^2 at bound
    have b:=(le_div_iff₀ (sq_pos_of_pos gp)).mp bound
    nlinarith only [id,b,sq_nonneg (‖u‖-1)]
  have rad(i):‖z i‖≤1:=by
    have e:=eq i i
    rw [real_inner_self_eq_norm_sq] at e
    nlinarith only [diag i,e,sq_nonneg (‖z i‖-1)]
  apply monotoneRows x z (fun i j=>(eq i j).le.trans (dom i j))
  exact tightData np z u un g q B m gp gu (fun i=>(margin i).ge) rad (fun i j ij=>(eq i j).le.trans (off i j ij)) qh bp mp temp
end
end ObtuseClock

open Matrix
open scoped RealInnerProductSpace
namespace ObtuseClock
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma tightSignedData {n:ℕ}(np:0<n)(x:Fin n→E)(u:E)(un:‖u‖≤1)(g q B m:ℝ)(gp:0<g)(gu:g≤1)
    (margin:∀i,g≤⟪u,x i⟫)(rad:∀i,‖x i‖≤1)(small:∀i j,i≠j→⟪x i,x j⟫≤g^2/2)
    (qh:1≤q)(bp:0<B)(mp:0<m)(temp:64*q≤B*m*g^2):
    WeightedReturn.MarkTree x q B m Finset.univ ⌈(10000*((n:ℝ)+1)*(q+1))^n/((g/2)^2*(2-(g/2)^2))^(n/2)⌉₊:=by
  let G:=gram ℝ x
  let H:=clipped G
  have hu:H.IsHermitian:=by
    ext i j;by_cases ij:i=j
    · subst j;simp [H,clipped,Matrix.conjTranspose_apply]
    · simp [H,clipped,ij,Ne.symm ij,Matrix.conjTranspose_apply,G,real_inner_comm (x j) (x i)]
  have diag i:H i i≤1:=by
    change (if i=i then G i i else min 0 (G i i))≤1
    simp only [↓reduceIte,G,gram_apply,real_inner_self_eq_norm_sq]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (rad i) 2
  have off i j (ij:i≠j):H i j≤0:=by simp [H,clipped,ij]
  have dom i j:H i j≤⟪x i,x j⟫:=by by_cases ij:i=j <;> simp [H,clipped,G,ij]
  have sep(v)(vn:∀i,0≤v i):(g/2)^2*(∑i,v i)^2≤energy H v:=by
    have low:=marginEnergy x u un g gp.le margin v vn
    have upper:=clippedEnergy G (g^2/2) (by positivity) small v vn
    change energy G v≤energy H v+_ at upper
    change _≤energy G v at low
    nlinarith only [low,upper,mul_nonneg (sq_nonneg g) (sq_nonneg (∑i,v i))]
  exact tightSurrogate np x H hu diag off dom (g/2) q B m (by positivity) (by linarith only [gu]) sep qh bp mp (by nlinarith only [temp])
end
end ObtuseClock

open Matrix
open scoped RealInnerProductSpace
namespace ObtuseClock
noncomputable section
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def block {k:ℕ}(p:I→Fin k)(G:Matrix I I ℝ):Matrix I I ℝ:=Matrix.of fun i j=>if p i=p j then G i j else 0
omit [DecidableEq I] in
private lemma expanded (G:Matrix I I ℝ)(v:I→ℝ):
    energy G v=∑i,∑j,v i*(G i j*v j):=by simp [energy,mulVec,dotProduct,Finset.mul_sum]
lemma blockMargin {k:ℕ}(p:I→Fin k)(G:Matrix I I ℝ)(g:ℝ)
    (sep:∀w:I→ℝ,(∀i,0≤w i)→g^2*(∑i,w i)^2≤energy G w)
    (small:∀i j,i≠j→p i=p j→G i j≤g^2/2)(v:I→ℝ)(vn:∀i,0≤v i):
    g^2*(∑i,v i)^2≤2*(k:ℝ)*energy (clipped (block p G)) v:=by
  let A:=block p G
  let H:=clipped A
  let w:=fun (a:Fin k) (i:I)=>if p i=a then v i else 0
  have wn a i:0≤w a i:=by dsimp [w];split <;> first | exact vn i | exact le_rfl
  have old a:energy A (w a)=energy G (w a):=by
    simp only [expanded];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
    by_cases e:p i=a <;> by_cases e':p j=a <;> simp [w,A,block,e,e']
  have sm' i j (ij:i≠j):A i j≤g^2/2:=by
    by_cases e:p i=p j
    · simpa [A,block,e] using small i j ij e
    · simp [A,block,e]; positivity
  have localPay(a):g^2*(∑i,w a i)^2≤2*energy H (w a):=by
    have l:=sep (w a) (wn a)
    rw [←old] at l
    have h:=clippedEnergy A (g^2/2) (by positivity) sm' (w a) (wn a)
    dsimp [H];linarith only [l,h]
  have cells(i j):(∑a,w a i*(H i j*w a j))=v i*(H i j*v j):=by
    by_cases e:p i=p j
    · simp [w,e,Finset.sum_ite_eq,ite_mul,mul_ite]
    · have ij:i≠j:=fun eq=>e (congrArg p eq)
      simp [w,H,A,clipped,block,e,ij]
  have summ:(∑a,energy H (w a))=energy H v:=by
    simp only [expanded]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _;exact cells i j
  have W:(∑a,∑i,w a i)=∑i,v i:=by rw [Finset.sum_comm];simp [w]
  have agg:=Finset.sum_le_sum (s:=Finset.univ) (fun a _=>localPay a)
  rw [←Finset.mul_sum,←Finset.mul_sum,summ] at agg
  have cs:=sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun a:Fin k=>∑i,w a i)
  rw [W] at cs;simp only [Finset.card_univ,Fintype.card_fin] at cs
  have work:=mul_le_mul_of_nonneg_left cs (sq_nonneg g)
  have charge:=mul_le_mul_of_nonneg_left agg (Nat.cast_nonneg k:0≤(k:ℝ))
  exact work.trans (by linarith only [charge])
end
end ObtuseClock
namespace ObtuseClock
open Matrix
open scoped RealInnerProductSpace
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma partitionData {n k:ℕ}(np:0<n)(kp:0<k)(p:Fin n→Fin k)(x:Fin n→E)
    (u:E)(un:‖u‖≤1)(g h q B m:ℝ)(gp:0<g)(hp:0<h)(hu:h≤1)
    (scale:2*(k:ℝ)*h^2≤g^2)(margin:∀i,g≤⟪u,x i⟫)(rad:∀i,‖x i‖≤1)
    (inside:∀i j,i≠j→p i=p j→⟪x i,x j⟫≤g^2/2)
    (outside:∀i j,p i≠p j→0≤⟪x i,x j⟫)
    (qh:1≤q)(bp:0<B)(mp:0<m)(temp:16*q≤B*m*h^2):
    WeightedReturn.MarkTree x q B m Finset.univ ⌈(10000*((n:ℝ)+1)*(q+1))^n/(h^2*(2-h^2))^(n/2)⌉₊:=by
  let G:=gram ℝ x
  let H:=clipped (block p G)
  have her:H.IsHermitian:=by
    ext i j
    by_cases e:i=j
    · subst j;simp [H,clipped,block,Matrix.conjTranspose_apply]
    · by_cases s:p i=p j
      · simp [H,G,clipped,block,e,Ne.symm e,s,Matrix.conjTranspose_apply,real_inner_comm (x j) (x i)]
      · simp [H,G,clipped,block,e,Ne.symm e,s,Ne.symm s,Matrix.conjTranspose_apply]
  have diag i:H i i≤1:=by
    simpa [H,clipped,block,G] using pow_le_pow_left₀ (norm_nonneg _) (rad i) 2
  have off i j (ne:i≠j):H i j≤0:=by simp [H,clipped,ne]
  have dom i j:H i j≤⟪x i,x j⟫:=by
    by_cases e:i=j
    · subst j;simp [H,clipped,block,G]
    by_cases s:p i=p j
    · simp [H,clipped,block,G,e,s]
    · simpa [H,clipped,block,G,e,s] using outside i j s
  apply tightSurrogate np x H her diag off dom h q B m hp hu _ qh bp mp temp
  intro v vn
  have agg:=blockMargin p G g (marginEnergy x u un g gp.le margin) inside v vn
  have pos:0<2*(k:ℝ):=by exact_mod_cast (by omega:0<2*k)
  apply (mul_le_mul_iff_right₀ pos).mp
  change _≤2*(k:ℝ)*energy (clipped (block p G)) v
  apply le_trans _ agg
  nlinarith only [mul_le_mul_of_nonneg_right scale (sq_nonneg (∑i,v i))]
end
end ObtuseClock

end LongTails.Proofs.SeparableLogisticMarked
