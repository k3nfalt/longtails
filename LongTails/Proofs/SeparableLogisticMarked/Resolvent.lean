import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticMarked

open Matrix
open scoped Matrix
namespace ObtuseClock
noncomputable section
variable {I:Type*} [Fintype I] [DecidableEq I]
def energy (G:Matrix I I ℝ)(x:I→ℝ):ℝ:=x ⬝ᵥ (G *ᵥ x)
lemma coord (G:Matrix I I ℝ)(pd:G.PosDef)(i:I)(x:I→ℝ):
    (x i)^2≤G⁻¹ i i*energy G x:=by
  let e:I→ℝ:=Pi.single i (1:ℝ)
  let v:=G⁻¹ *ᵥ e
  have eq:G *ᵥ v=e:=by dsimp [v];rw [mulVec_mulVec,G.mul_nonsing_inv (isUnit_iff_ne_zero.mpr pd.det_pos.ne'),one_mulVec]
  have sym:x ⬝ᵥ (G *ᵥ v)=v ⬝ᵥ (G *ᵥ x):=by
    simpa using pd.isHermitian.star_dotProduct_mulVec_comm x v
  have s:v ⬝ᵥ (G *ᵥ x)=x i:=by rw [←sym,eq];simp [e]
  have vi:v i=G⁻¹ i i:=by simp [v,e]
  have z:=pd.star_dotProduct_mulVec_mul_le v x
  simp only [star_trivial,s,eq] at z
  simp [e,vi] at z
  simpa [energy,pow_two] using z
lemma diagonalLoss (G:Matrix I I ℝ)(pd:G.PosDef)(d:I→ℝ)(dn:∀i,0≤d i)
    (small:∑i,G⁻¹ i i*d i≤1/2)(x:I→ℝ):
    energy G x/2≤energy (G-diagonal d) x:=by
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (coord G pd i x) (dn i))
  have eq:energy (G-diagonal d) x=energy G x-∑i,d i*(x i)^2:=by
    dsimp [energy];rw [sub_mulVec,dotProduct_sub];congr 1
    unfold dotProduct;apply Finset.sum_congr rfl;intro i _
    simp [mulVec_diagonal,pow_two];ring
  have b:=mul_le_mul_of_nonneg_right small (show 0≤energy G x by simpa [energy] using pd.posSemidef.dotProduct_mulVec_nonneg x)
  have rhs:(∑i,d i*(G⁻¹ i i*energy G x))=(∑i,G⁻¹ i i*d i)*energy G x:=by rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;ring
  rw [rhs] at s;rw [eq];linarith only [s,b]
lemma shifted (G:Matrix I I ℝ)(pd:G.PosDef)(d:I→ℝ)(dn:∀i,0≤d i)
    (small:∑i,G⁻¹ i i*d i≤1/2):(G-diagonal d).PosDef:=by
  apply PosDef.of_dotProduct_mulVec_pos (pd.isHermitian.sub (isHermitian_diagonal_iff.mpr (fun _=>rfl)))
  intro x x0
  have e:=pd.dotProduct_mulVec_pos x0
  simp only [star_trivial] at e ⊢
  change 0<energy (G-diagonal d) x
  linarith only [diagonalLoss G pd d dn small x,show 0<energy G x from e]
end
end ObtuseClock

open Matrix
open scoped Matrix
namespace ObtuseClock
noncomputable section
variable {I:Type*} [Fintype I] [DecidableEq I]
lemma positiveSolve (A:Matrix I I ℝ)(pd:A.PosDef)(off:∀i j,i≠j→A i j≤0)
    (y:I→ℝ)(pos:∀i,0≤(A *ᵥ y) i):∀i,0≤y i:=by
  let neg:I→ℝ:=fun i=>max 0 (-(y i))
  let pp:I→ℝ:=fun i=>max 0 (y i)
  have nn i:0≤neg i:=le_max_left ..
  have pn i:0≤pp i:=le_max_left ..
  have eq:y=pp-neg:=by ext i;change y i=max 0 (y i)-max 0 (-y i);rcases le_total 0 (y i) with h|h <;> simp [h,neg_nonpos.mpr,neg_nonneg.mpr]
  have cross:neg ⬝ᵥ (A *ᵥ pp)≤0:=by
    apply Finset.sum_nonpos
    intro i _
    change neg i*(∑j,A i j*pp j)≤0
    rw [Finset.mul_sum]
    apply Finset.sum_nonpos
    intro j _
    by_cases e:i=j
    · subst j;dsimp [neg,pp];rcases le_total 0 (y i) with h|h <;> simp [h,neg_nonpos.mpr,neg_nonneg.mpr]
    · exact mul_nonpos_of_nonneg_of_nonpos (nn _) (mul_nonpos_of_nonpos_of_nonneg (off i j e) (pn _))
  have ge:0≤neg ⬝ᵥ (A *ᵥ y):=Finset.sum_nonneg fun i _=>mul_nonneg (nn i) (pos i)
  rw [eq,mulVec_sub,dotProduct_sub] at ge
  by_contra! bad
  obtain ⟨i,hi⟩:=bad
  have n0:neg≠0:=fun z=>by have a:=congrFun z i;change max 0 (-y i)=0 at a;linarith only [hi,le_max_right 0 (-y i),a]
  have pp0:=pd.dotProduct_mulVec_pos n0
  simp only [star_trivial] at pp0
  linarith only [ge,cross,pp0]

lemma coordinatePrice (G:Matrix I I ℝ)(pd:G.PosDef)(v:I→ℝ)(K:ℝ)(kp:0<K)
    (d:∀i,0≤v i)(small:2*(∑i,G⁻¹ i i*(G i i*v i))≤K):
    let tax:=fun i=>G i i*v i/(K+v i)
    ∑i,G⁻¹ i i*tax i≤1/2:=by
  intro tax
  have each j:G⁻¹ j j*tax j≤1/K*(G⁻¹ j j*(G j j*v j)):=by
    have gp:0≤G j j:=pd.diag_pos.le
    have qp:0≤G⁻¹ j j:=pd.inv.diag_pos.le
    have lo:0≤G j j*v j:=mul_nonneg gp (d j)
    have z:=div_le_div_of_nonneg_left lo kp (le_add_of_nonneg_right (d j))
    dsimp [tax];calc
      _ ≤ G⁻¹ j j*(G j j*v j/K):=mul_le_mul_of_nonneg_left z qp
      _ = _:=by ring
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  rw [←Finset.mul_sum] at s
  apply s.trans
  rw [one_div_mul_eq_div,div_le_iff₀ kp];linarith only [small]

lemma tilted (G:Matrix I I ℝ)(pd:G.PosDef)(off:∀i j,i≠j→G i j≤0)
    (v:I→ℝ)(K:ℝ)(kp:0<K)(d:∀i,0≤v i)(small:2*(∑i,G⁻¹ i i*(G i i*v i))≤K):
    ∃y:I→ℝ,(∀i,0≤y i) ∧ (∀i,(G *ᵥ y) i=1+G i i*v i/(K+v i)*y i) ∧
       (∑i,y i)≤2*energy G⁻¹ (fun _=>1):=by
  let tax:=fun i=>G i i*v i/(K+v i)
  let A:=G-diagonal tax
  have tn i:0≤tax i:=div_nonneg (mul_nonneg pd.diag_pos.le (d i)) (by linarith only [kp,d i])
  have pay:=coordinatePrice G pd v K kp d small
  have pp:A.PosDef:=shifted G pd tax tn pay
  let one:I→ℝ:=fun _=>1
  let y:=A⁻¹ *ᵥ one
  have sol:A *ᵥ y=one:=by dsimp [y];rw [mulVec_mulVec,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr pp.det_pos.ne'),one_mulVec]
  have nn:=positiveSolve A pp (fun i j ij=>by simpa [A,ij] using off i j ij) y (fun i=>by rw [sol];exact zero_le_one)
  have eq(i): (G *ᵥ y) i=1+tax i*y i:=by
    have z:=congrFun sol i
    dsimp only [A] at z;rw [sub_mulVec] at z
    simpa [Pi.sub_apply,mulVec_diagonal,sub_eq_iff_eq_add,one] using z
  let u:=G⁻¹ *ᵥ one
  have gu:G *ᵥ u=one:=by dsimp [u];rw [mulVec_mulVec,G.mul_nonsing_inv (isUnit_iff_ne_zero.mpr pd.det_pos.ne'),one_mulVec]
  have lower:=diagonalLoss G pd tax tn pay y
  have aeq:energy A y=∑i,y i:=by dsimp only [energy];rw [sol];simp [dotProduct,one]
  change energy G y/2≤energy A y at lower
  rw [aeq] at lower
  have cs:=pd.star_dotProduct_mulVec_mul_le y u
  simp only [star_trivial,gu] at cs
  have co1:y ⬝ᵥ one=∑i,y i:=by simp [one,dotProduct]
  have co2:u ⬝ᵥ one=energy G⁻¹ one:=by simp only [energy,u];rw [dotProduct_comm]
  rw [co1,co2] at cs
  change (∑i,y i)*(∑i,y i)≤energy G y*energy G⁻¹ one at cs
  have ez:0≤energy G⁻¹ one:=by simpa only [star_trivial,energy] using pd.inv.posSemidef.dotProduct_mulVec_nonneg one
  refine ⟨y,nn,eq,?_⟩
  by_contra! neg
  have p:0<∑i,y i:=by linarith only [neg,ez]
  nlinarith only [cs,mul_le_mul_of_nonneg_right lower ez,mul_pos p (sub_pos.mpr neg)]
end
end ObtuseClock

open Matrix
open scoped Matrix
namespace ObtuseClock
noncomputable section
variable {I:Type*} [Fintype I] [DecidableEq I] [Nonempty I]
lemma priced (G:Matrix I I ℝ)(pd:G.PosDef)(off:∀i j,i≠j→G i j≤0)
    (H:I→ℝ)(K:ℝ)(kp:0<K)(hd:∀i,0≤H i)(pay:2*(∑i,G⁻¹ i i*(G i i*H i))≤K):
    ∃b:I→ℝ,(∀i,0≤b i) ∧ (∑i,b i)=1 ∧ ∀j,
      1/(2*energy G⁻¹ (fun _=>1))≤(G *ᵥ b) j ∧
      (∑i,b i*H i*max 0 (-G j i))≤K*(G *ᵥ b) j:=by
  obtain ⟨y,yn,gy,ys⟩:=tilted G pd off H K kp hd pay
  let z:=fun i=>K*y i/(K+H i)
  have den i:0<K+H i:=by linarith only [kp,hd i]
  have zn i:0≤z i:=div_nonneg (mul_nonneg kp.le (yn i)) (den i).le
  have zs i:z i≤y i:=by
    apply (div_le_iff₀ (den i)).2
    nlinarith only [mul_nonneg (yn i) (hd i)]
  have yp:∃i,0<y i:=by
    by_contra! no
    have zero:y=0:=funext fun i=>le_antisymm (no i) (yn i)
    have contra:=gy (Classical.arbitrary I)
    simp [zero] at contra
  obtain ⟨i,yi⟩:=yp
  have zp:0<∑i,z i:=Finset.sum_pos' (fun j _=>zn j) ⟨i,Finset.mem_univ i,div_pos (mul_pos kp yi) (den i)⟩
  have cap:∑i,z i≤2*energy G⁻¹ (fun _=>1):=(Finset.sum_le_sum fun j _=>zs j).trans ys
  have eq(j):K*(G *ᵥ z) j-(∑i,z i*H i*max 0 (-G j i))=K:=by
    have e(i):K*z i*G j i-z i*H i*max 0 (-G j i)=
        K*G j i*y i - (if j=i then G j j*H j*z j else 0):=by
      by_cases he:j=i
      · subst i
        simp only [↓reduceIte]; rw [max_eq_left (neg_nonpos.mpr pd.diag_pos.le)]
        dsimp [z];field_simp [(den j).ne'];ring
      · simp only [he, ↓reduceIte];rw [max_eq_right (neg_nonneg.mpr (off j i he))]
        dsimp [z];field_simp [(den i).ne'];ring
    have s:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>e i)
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at s
    have f:(∑i,K*z i*G j i)=K*(G *ᵥ z) j:=by
      change _=K*(∑i,G j i*z i)
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    have f' : (∑i,K*G j i*y i)=K*(G *ᵥ y) j:=by
      change _=K*(∑i,G j i*y i)
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
    rw [f,f',gy j] at s
    rw [s];dsimp [z];field_simp [(den j).ne'];ring
  let b:=fun i=>z i/(∑k,z k)
  refine ⟨b,fun i=>div_nonneg (zn i) zp.le,?_,?_⟩
  · dsimp [b];rw [←Finset.sum_div,div_self zp.ne']
  intro j
  have gzb:(G *ᵥ b) j=(G *ᵥ z) j/(∑i,z i):=by
    change (∑i,G j i*(z i/(∑k,z k)))=(∑i,G j i*z i)/(∑k,z k)
    simp only [mul_div_assoc',Finset.sum_div]
  have pzb:(∑i,b i*H i*max 0 (-G j i))=(∑i,z i*H i*max 0 (-G j i))/(∑k,z k):=by
    rw [Finset.sum_div];apply Finset.sum_congr rfl;intro i _;dsimp [b];ring
  have n:0≤∑i,z i*H i*max 0 (-G j i):=Finset.sum_nonneg fun i _=>mul_nonneg (mul_nonneg (zn i) (hd i)) (le_max_left ..)
  have g1:1≤(G *ᵥ z) j:=by nlinarith only [eq j,n,kp]
  rw [gzb,pzb,mul_div_assoc']
  constructor
  · exact (one_div_le_one_div_of_le zp cap).trans ((div_le_div_iff_of_pos_right zp).2 g1)
  · apply (div_le_div_iff_of_pos_right zp).2
    linarith only [eq j,kp]
end
end ObtuseClock

end LongTails.Proofs.SeparableLogisticMarked
