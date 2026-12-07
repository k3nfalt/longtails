import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ObtuseExecution
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticObtuse LongTails.Proofs.SeparableLogisticHelper
namespace LongTails.Proofs.SeparableLogisticExactCalendar.Calibration
variable {I E:Type*} [Fintype I] [DecidableEq I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma solution (H:I→I→ℝ){s:ℝ}(sp:0<s)(off:∀i j,j≠i → H i j≤0)(sum:∀i,∑j,H i j=s):
    ∃A:(I→ℝ)→L[ℝ](I→ℝ),(∀p,operator H (A p)=p) ∧
      ∀p U,(∀i,0≤p i ∧ p i≤U) → ∀i,0≤A p i ∧ A p i≤U/s:=by
  have inj:Function.Injective (operator H):=by
    intro x y eq
    have ord (a b:I→ℝ)(eq':operator H a=operator H b)(i:I):b i≤a i:=by
      have z:operator H (a-b)=0:=by rw [map_sub,eq',sub_self]
      exact sub_nonneg.mp (minimum_principle off sum sp (x:=a-b) (fun j=>by rw [z];rfl) i)
    exact funext fun i=>le_antisymm (ord y x eq.symm i) (ord x y eq i)
  let e: (I→ℝ) ≃ₗ[ℝ] (I→ℝ):=LinearEquiv.ofBijective (operator H) ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  let A: (I→ℝ)→L[ℝ](I→ℝ):=e.symm.toLinearMap.toContinuousLinearMap
  have right (p:I→ℝ):operator H (A p)=p:=e.apply_symm_apply p
  refine ⟨A,right,?_⟩
  intro p U h
  obtain ⟨x,equal,ok⟩:=bounded_solution sp off sum p h
  rwa [show A p=x from inj ((right p).trans equal.symm)]

lemma calibration {r:ℕ}[NeZero r](u:E)(v:Fin r→E){m g s:ℝ}(mp:0<m)(sp:0<s)
    (unit:‖u‖=1)(uv:∀i,⟪u,v i⟫=0)
    (off:∀i j,j≠i → ⟪v i,v j⟫≤0)(total:∀i,∑j,⟪v i,v j⟫=s):
    ∃ t:(Fin r→ℝ)→(Fin r→ℝ),Continuous t ∧ ∀w,
      (∀i,0≤w i ∧ 2*w i≤s+r*g^2) →
      (∀i,0≤t w i) ∧ (∀i,⟪make u v (t w) g,g • u+v i⟫=(2*w i-(s+r*g^2))/m) ∧
      ‖make u v (t w) g‖^2≤g^2+r*(g^2+(s+r*g^2)/m)^2/s:=by
  let H:=fun i j=>⟪v i,v j⟫
  obtain ⟨A,eq,bds⟩:=solution H sp off total
  let p: (Fin r→ℝ)→(Fin r→ℝ):=fun w i=>g^2+(s+(r:ℝ)*g^2-2*w i)/m
  let t:=fun w=>A (p w)
  have pc:Continuous p:=by dsimp only [p];fun_prop
  refine ⟨t,A.continuous.comp pc,?_⟩
  intro w ok
  obtain ⟨y,yn,cross,norm⟩:=helper u v w mp unit uv off total sp ok
  have vv(i):⟪v i,u⟫=0:=(real_inner_comm u (v i)).trans (uv i)
  have axis:⟪make u v y g,u⟫=g:=by simp [make,inner_sub_left,sum_inner,real_inner_smul_left,vv,unit]
  have raw:operator H y=p w:=by
    ext i
    have a:=cross i
    rw [inner_add_right,real_inner_smul_right,axis] at a
    simp only [make,inner_sub_left,real_inner_smul_left,sum_inner,uv,mul_zero,zero_sub] at a
    change (∑j,H i j*y j)=_
    have ex:(∑j,H i j*y j)=∑j,y j*⟪v j,v i⟫:=by apply Finset.sum_congr rfl;intro j _;dsimp [H];rw [real_inner_comm (v i),mul_comm]
    rw [ex];dsimp only [p];field_simp at a ⊢;nlinarith only [a]
  have uniq(a b:Fin r→ℝ)(h:operator H a=operator H b)(i):a i≤b i:=by
    have z:operator H (b-a)=0:=by rw [map_sub,h,sub_self]
    exact sub_nonneg.mp (minimum_principle off total sp (x:=b-a) (fun j=>by rw [z];rfl) i)
  have same:t w=y:=by
    have e:operator H (t w)=operator H y:=(eq _).trans raw.symm
    exact funext fun i=>le_antisymm (uniq _ _ e i) (uniq _ _ e.symm i)
  simpa only [same] using And.intro yn (And.intro cross norm)
end LongTails.Proofs.SeparableLogisticExactCalendar.Calibration
