import LongTails.Proofs.SeparableLogisticMarked.Resolvent
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Order.Interval.Finset.Fin

namespace LongTails.Proofs.SeparableLogisticMarked

open Matrix
namespace ObtuseClock
noncomputable section
lemma cofactor {n:ℕ}(G:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)(i:Fin (n+1)):
    G⁻¹ i i=(G.submatrix i.succAbove i.succAbove).det/G.det:=by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, adjugate_fin_succ_eq_det_submatrix]
  simp [pow_add, ←mul_pow,div_eq_inv_mul]
end
end ObtuseClock
namespace ObtuseClock
open Matrix
noncomputable section
lemma deleteCost {n:ℕ}(G:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)(pd:G.PosDef)
    (diag:∀i,G i i=1)(i:Fin (n+1)):
    G.det≤(G.submatrix i.succAbove i.succAbove).det:=by
  let e:Fin (n+1)→ℝ:=Pi.single i 1
  have v:=coord G pd i e
  have ee:energy G e=1:=by simp [energy,e,diag]
  rw [ee,mul_one,cofactor] at v
  have q:1≤(G.submatrix i.succAbove i.succAbove).det/G.det:=by simpa [e] using v
  simpa using (le_div_iff₀ pd.det_pos).mp q
lemma detCap {n:ℕ}(G:Matrix (Fin n) (Fin n) ℝ)(pd:G.PosDef)(diag:∀i,G i i=1):G.det≤1:=by
  induction n with
  | zero=>simp
  | succ k ih=>
    let i:Fin (k+1):=0
    exact (deleteCost G pd diag i).trans (ih _ (pd.submatrix (Fin.succAbove_right_injective)) (fun j=>diag _))
end
end ObtuseClock

open Matrix
namespace ObtuseClock
noncomputable section
private def line (r:ℝ)(k:ℕ)(s:ℝ):ℝ:=r^k*(1+(r-1)*(s-k))
private lemma intercept (r:ℝ)(rp:1≤r)(k:ℕ):line r k 0≤1:=by
  induction k with
  | zero=>simp [line]
  | succ j ih=>
    apply le_trans _ ih
    have pos:0≤r^j*(r-1)^2*((j:ℝ)+1):=by positivity
    simp only [line,pow_succ,Nat.cast_succ] at *
    linarith only [pos]
private lemma supportProduct {I:Type*}(s:Finset I)(p:I→ℝ)(r:ℝ)(rp:1≤r)
    (lower:∀i,0≤p i)(upper:∀i,p i≤1)(k:ℕ):
    line r k (∑i∈s,p i)≤∏i∈s,(1+(r-1)*p i):=by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty=>simpa using intercept r rp k
  | @insert i s fresh ih=>
    let S:=∑j∈s,p j
    let V:=∏j∈s,(1+(r-1)*p j)
    have sn:0≤S:=Finset.sum_nonneg (fun j _=>lower j)
    rw [Finset.sum_insert fresh,Finset.prod_insert fresh]
    change line r k (p i+S)≤(1+(r-1)*p i)*V
    cases k with
    | zero=>
      have lov:=ih 0
      change line r 0 S≤V at lov
      have work:=mul_le_mul_of_nonneg_left lov (show 0≤1+(r-1)*p i by nlinarith only [mul_nonneg (sub_nonneg.mpr rp) (lower i)])
      have cap:0≤(r-1)^2*p i*S:=mul_nonneg (mul_nonneg (sq_nonneg _) (lower i)) sn
      simp only [line,pow_zero,Nat.cast_zero,sub_zero,one_mul] at work ⊢;nlinarith only [work,cap]
    | succ j=>
      have a:=mul_le_mul_of_nonneg_left (ih (j+1)) (sub_nonneg.mpr (upper i))
      have b:=mul_le_mul_of_nonneg_left (ih j) (mul_nonneg (lower i) (zero_le_one.trans rp))
      change (1-p i)*line r (j+1) S≤(1-p i)*V at a
      change (p i*r)*line r j S≤(p i*r)*V at b
      simp only [line,pow_succ,Nat.cast_succ] at a b ⊢
      linarith only [a,b]
lemma balancedProduct {n:ℕ}(f:Fin n→ℝ)(a:ℝ)(ap:0<a)(au:a≤1)
    (lo:∀i,a≤f i)(hi:∀i,f i≤2-a)(mass:(∑i,f i)=n):
    (a*(2-a))^(n/2)≤∏i,f i:=by
  rcases lt_or_eq_of_le au with lt|eq
  · let r:ℝ:=(2-a)/a
    let p:=fun i=>(f i-a)/(2-2*a)
    have den:0<2-2*a:=by linarith only [lt]
    have rp:1≤r:=by apply (le_div_iff₀ ap).2;linarith only [lt]
    have low i:0≤p i:=div_nonneg (sub_nonneg.mpr (lo i)) den.le
    have high i:p i≤1:=by apply (div_le_iff₀ den).2;linarith only [hi i]
    have val(i):1+(r-1)*p i=f i/a:=by dsimp [r,p];field_simp [ap.ne',den.ne'];ring
    have count:(∑i,p i)=(n:ℝ)/2:=by
      dsimp [p];rw [←Finset.sum_div,Finset.sum_sub_distrib,mass]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply (div_eq_iff den.ne').2;ring
    have prod:=supportProduct Finset.univ p r rp low high (n/2)
    simp only [val,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,count,line] at prod
    rw [le_div_iff₀ (pow_pos ap _)] at prod
    let h:=n/2
    change r^h*(1+(r-1)*((n:ℝ)/2-h))*a^n≤∏i,f i at prod
    rcases Nat.even_or_odd n with ⟨v,hv⟩|⟨v,hv⟩
    · have hh:h=v:=by dsimp [h];omega
      have hn:n=2*v:=by omega
      simpa only [hn,show 2*v/2=v by omega] using (show (a*(2-a))^v≤∏i,f i from by
        apply le_trans _ prod;apply le_of_eq;rw [hh,show (n:ℝ)=2*v by exact_mod_cast hn,hn,pow_mul];dsimp [r];simp only [mul_div_cancel_left₀ _ (by norm_num: (2:ℝ)≠0),sub_self,mul_zero,add_zero,mul_one,←mul_pow];field_simp)
    · have hh:h=v:=by dsimp [h];omega
      have hn:n=2*v+1:=by omega
      have dif:(n:ℝ)/2-(h:ℝ)=1/2:=by rw [hh,show (n:ℝ)=2*v+1 by exact_mod_cast hn];ring
      change (a*(2-a))^h≤_
      apply le_trans _ prod
      rw [dif,hh,show a^n=a^(2*v)*a by rw [hn,pow_succ],pow_mul]
      have adjust:(1+(r-1)*(1/2))*a=1:=by dsimp [r];field_simp;ring
      apply le_of_eq
      calc (a*(2-a))^v= (r*a^2)^v:=by congr 1;dsimp [r];field_simp
           _=r^v*(1+(r-1)*(1/2))*((a^2)^v*a):=by rw [mul_pow];linear_combination -(r^v*(a^2)^v)*adjust
  · subst a
    have eq(i):f i=1:=le_antisymm (by linarith only [hi i]) (lo i)
    norm_num [eq]
end
end ObtuseClock

open Matrix
open scoped Matrix
namespace ObtuseClock
noncomputable section
variable {I:Type*} [Fintype I] [DecidableEq I]
lemma sharpBounds (G:Matrix I I ℝ) (diag:∀i,G i i=1) (off:∀i j,i≠j→G i j≤0)
    (g:ℝ)(sep:∀v:I→ℝ,(∀i,0≤v i)→g^2*(∑i,v i)^2≤energy G v)
    (x:I→ℝ): g^2*(∑i,(x i)^2)≤energy G x ∧ energy G x≤(2-g^2)*(∑i,(x i)^2):=by
  let v:=fun i=>|x i|
  have sv:=sep v (fun _=>abs_nonneg _)
  have lo(i j):G i j*v i*v j≤G i j*x i*x j:=by
    by_cases ij:i=j
    · subst j;simp [v,mul_assoc,←sq, sq_abs]
    · simp only [v,mul_assoc,←abs_mul];exact mul_le_mul_of_nonpos_left (le_abs_self _) (off i j ij)
  have both(i j):G i j*x i*x j+G i j*v i*v j≤ (if i=j then 2*(x i)^2 else 0):=by
    by_cases ij:i=j
    · subst j;simp [v,diag,←sq,sq_abs,two_mul]
    · simp only [ij,↓reduceIte,mul_assoc,←mul_add,v,←abs_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (off i j ij) (by linarith only [neg_abs_le (x i*x j)])
  have unfoldE (w:I→ℝ):energy G w=∑i,∑j,G i j*w i*w j:=by
    unfold energy dotProduct
    apply Finset.sum_congr rfl;intro i _
    change w i*(∑j,G i j*w j)=_
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
  have vlo:energy G v≤energy G x:=by
    simp only [unfoldE];apply Finset.sum_le_sum;intro i _;exact Finset.sum_le_sum fun j _=>lo i j
  have vhi:energy G x+energy G v≤2*∑i,(x i)^2:=by
    have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>Finset.sum_le_sum (s:=Finset.univ) (fun j _=>both i j))
    simpa only [Finset.sum_add_distrib,←unfoldE,Finset.sum_ite_eq,Finset.mem_univ,ite_true,←Finset.mul_sum] using z
  have small:∑i,(x i)^2≤(∑i,v i)^2:=by
    have sm:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=v) (fun j _=>abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg (x i))
    simpa [←Finset.sum_mul,v,←sq] using sm
  exact ⟨(mul_le_mul_of_nonneg_left small (sq_nonneg g)).trans (sv.trans vlo),by nlinarith only [vhi,sv,mul_le_mul_of_nonneg_left small (sq_nonneg g)]⟩

lemma sharpEigen (G:Matrix I I ℝ)(herm:G.IsHermitian) (g:ℝ)
    (quad:∀x:I→ℝ,g^2*(∑i,(x i)^2)≤energy G x ∧ energy G x≤(2-g^2)*(∑i,(x i)^2))
    (j:I):g^2≤herm.eigenvalues j ∧ herm.eigenvalues j≤2-g^2:=by
  let x:=herm.eigenvectorBasis j
  have xx:(∑i,(x i)^2)=1:=by
    have v:=herm.eigenvectorBasis.orthonormal.1 j
    have id:x.ofLp ⬝ᵥ x.ofLp = 1:=by
      have e:=EuclideanSpace.inner_eq_star_dotProduct x x
      rw [real_inner_self_eq_norm_sq] at e
      simpa [x,v] using e.symm
    simpa [dotProduct,pow_two] using id
  have e:=herm.eigenvalues_eq j
  have ee:herm.eigenvalues j=energy G x:=by simpa [energy,x] using e
  have r:=quad x
  simpa [xx,←ee] using r
lemma sharpDet {n:ℕ}(G:Matrix (Fin n) (Fin n) ℝ)(herm:G.IsHermitian)(diag:∀i,G i i=1)
    (off:∀i j,i≠j→G i j≤0)(g:ℝ)(gp:0<g)(gu:g≤1)
    (sep:∀v:Fin n→ℝ,(∀i,0≤v i)→g^2*(∑i,v i)^2≤energy G v):
    (g^2*(2-g^2))^(n/2)≤G.det:=by
  have tr:G.trace=∑i,herm.eigenvalues i:=by simpa using herm.trace_eq_sum_eigenvalues
  have de:G.det=∏i,herm.eigenvalues i:=by simpa using herm.det_eq_prod_eigenvalues
  have spec:=sharpEigen G herm g (sharpBounds G diag off g sep)
  have mass:(∑i,herm.eigenvalues i)=n:=by rw [←tr];simp [Matrix.trace,Matrix.diag,diag]
  rw [de]
  exact balancedProduct _ _ (sq_pos_of_pos gp) (by nlinarith only [mul_self_le_mul_self gp.le gu])
    (fun i=>(spec i).1) (fun i=>(spec i).2) mass
end
end ObtuseClock

open Matrix
open scoped RealInnerProductSpace
namespace ObtuseClock
noncomputable section
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [DecidableEq I] in
lemma marginEnergy (x:I→E)(u:E)(un:‖u‖≤1)(g:ℝ)(gp:0≤g)(support:∀i,g≤⟪u,x i⟫)
    (v:I→ℝ)(vn:∀i,0≤v i):g^2*(∑i,v i)^2≤energy (gram ℝ x) v:=by
  let w:=∑i,v i • x i
  have s:g*(∑i,v i)≤⟪u,w⟫:=by
    simp only [w,inner_sum,real_inner_smul_right,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (support i) (vn i)
  have b:=s.trans ((real_inner_le_norm u w).trans (mul_le_of_le_one_left (norm_nonneg _) un))
  have eq:energy (gram ℝ x) v=‖w‖^2:=by simpa [energy,w,real_inner_self_eq_norm_sq] using star_dotProduct_gram_mulVec x v v
  rw [eq,←mul_pow];exact pow_le_pow_left₀ (mul_nonneg gp (Finset.sum_nonneg (fun i _=>vn i))) b 2
lemma definite (G:Matrix I I ℝ)(h:G.IsHermitian)(off:∀i j,i≠j→G i j≤0)
    (g:ℝ)(gp:0<g)(sep:∀v:I→ℝ,(∀i,0≤v i)→g^2*(∑i,v i)^2≤energy G v):G.PosDef:=by
  apply PosDef.of_dotProduct_mulVec_pos h
  intro x x0
  let v:=fun i=>|x i|
  have some:∃i,x i≠0:=by simpa [funext_iff] using x0
  obtain ⟨i,xi⟩:=some
  have vp:0<∑j,v j:=Finset.sum_pos' (fun j _=>abs_nonneg _) ⟨i,Finset.mem_univ _,abs_pos.mpr xi⟩
  have ee:energy G v≤energy G x:=by
    unfold energy dotProduct
    apply Finset.sum_le_sum;intro i _
    change v i*(∑j,G i j*v j)≤x i*(∑j,G i j*x j)
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum;intro j _
    by_cases eq:i=j
    · subst j;dsimp [v];nlinarith only [sq_abs (x i),congrArg (fun k:ℝ=>k*G i i) (sq_abs (x i))]
    · have nn:=mul_le_mul_of_nonpos_left (le_abs_self (x i*x j)) (off i j eq)
      dsimp [v];rw [abs_mul] at nn;linarith only [nn]
  simp only [star_trivial]
  exact lt_of_lt_of_le (show 0<g^2*(∑j,v j)^2 by positivity) ((sep v (fun _=>abs_nonneg _)).trans ee)
lemma inverseMargin (G:Matrix I I ℝ)(pd:G.PosDef)(off:∀i j,i≠j→G i j≤0)
    (g:ℝ)(gp:0<g)(sep:∀v:I→ℝ,(∀i,0≤v i)→g^2*(∑i,v i)^2≤energy G v):
    energy G⁻¹ (fun _=>1)≤1/g^2:=by
  let one:I→ℝ:=fun _=>1
  let v:=G⁻¹ *ᵥ one
  have eq:G *ᵥ v=one:=by dsimp [v];rw [mulVec_mulVec,G.mul_nonsing_inv (isUnit_iff_ne_zero.mpr pd.det_pos.ne'),one_mulVec]
  have vn:=positiveSolve G pd off v (fun i=>by rw [eq];exact zero_le_one)
  have s:=sep v vn
  have ee:energy G v=∑i,v i:=by simp [energy,eq,one,dotProduct]
  have pe:energy G⁻¹ one=∑i,v i:=by simp [energy,dotProduct,v,one]
  rw [ee] at s
  change energy G⁻¹ one≤_
  rw [pe,le_div_iff₀ (sq_pos_of_pos gp)]
  by_contra! b
  have p:0<∑i,v i:=by by_contra! lo;exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg lo (sq_nonneg g))) (zero_lt_one.trans b)
  nlinarith only [s,mul_lt_mul_of_pos_right b p]
lemma scaledDiagonal (G R:Matrix I I ℝ)(l:I→ℝ)(lp:∀i,0<l i)
    (scale:∀i j,G i j=l i*R i j*l j)(diag:∀i,R i i=1)(j:I):
    G⁻¹ j j*G j j=R⁻¹ j j:=by
  have de:G=diagonal l*R*diagonal l:=by ext i j;simp [diagonal_mul,mul_diagonal,scale]
  have ie:(diagonal l)⁻¹=diagonal (fun i=>1/l i):=by
    apply Matrix.inv_eq_right_inv
    ext i k
    by_cases h:i=k
    · subst k;simp [(lp i).ne']
    · simp [h]
  rw [de,Matrix.mul_inv_rev,Matrix.mul_inv_rev,ie]
  simp [diagonal_mul,mul_diagonal,diag]
  field_simp [(lp j).ne']
end
end ObtuseClock

end LongTails.Proofs.SeparableLogisticMarked
