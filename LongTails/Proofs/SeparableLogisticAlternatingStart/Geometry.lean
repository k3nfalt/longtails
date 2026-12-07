import LongTails.Proofs.SeparableLogisticHelperInvariant
import LongTails.Proofs.SeparableLogisticSimplexFrame

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelperInvariant

namespace LongTails.Proofs.SeparableLogisticAlternatingStart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma coreChart (x : I → E) (z : I → ℝ) {a s M : ℝ} (size : 0 < Fintype.card I)
    (ha : 0≤a) (ss : s=1-((Fintype.card I:ℝ)-1)*a)
    (sl : 9/10 ≤ s) (su : s≤1) (mp : 0<M)
    (z0 : ∀i, 0≤z i) (small : (∑ i,z i)≤1/64)
    (gram : ∀j i,⟪x j,x i⟫=column a j i) :
    ∃d : I → ℝ, (∀i, d i≤0) ∧ (∀i,|d i|≤1/M) ∧
      let v:=∑j,d j • x j
      (∀i,⟪v,x i⟫=(z i-s/2)/M) ∧
      ‖v‖^2 ≤ (Fintype.card I:ℝ)/(2*M^2) := by
  let d := fun i => projection a s z i/(2*M)
  have rp : (0:ℝ)<Fintype.card I := by exact_mod_cast size
  have r1 : (1:ℝ)≤Fintype.card I := by exact_mod_cast size
  have sp : 0<s := by linarith
  have each (i) : z i≤1/64 :=
    (Finset.single_le_sum (s:=Finset.univ) (fun j _ => z0 j) (Finset.mem_univ i)).trans small
  have am : (∑ i,|z i|) ≤ 1/64 := by simpa only [abs_of_nonneg (z0 _)] using small
  have neg (i) : projection a s z i≤0 := by
    have hm : |LongTails.Proofs.SeparableLogisticSimplexParameters.mean z|≤1/64 :=
      LongTails.Proofs.SeparableLogisticSimplexParameters.mean_bound am |>.trans
        ((div_le_iff₀ rp).mpr (by nlinarith))
    have hlow : 2*LongTails.Proofs.SeparableLogisticSimplexParameters.mean z/s ≤ 1/4 := by
      apply (div_le_iff₀ sp).mpr
      linarith [(abs_le.mp hm).2]
    have hsub : 2*(z i-LongTails.Proofs.SeparableLogisticSimplexParameters.mean z)/(1+a) ≤ 1/4 := by
      apply (div_le_iff₀ (by linarith)).mpr
      linarith [each i,(abs_le.mp hm).1]
    unfold projection
    linarith
  have bank (i) : |d i|≤1/M := by
    have h := projection_bound r1 ha sp (by linarith : 1/64≤s/8) le_rfl am i
    dsimp [d]
    rw [abs_div,abs_of_pos (by positivity : 0<2*M),div_le_div_iff₀ (by positivity) mp]
    nlinarith only [mul_le_mul_of_nonneg_right h mp.le]
  have dot (i) : ⟪∑ j,d j • x j,x i⟫=(z i-s/2)/M := by
    rw [sum_inner]
    simp_rw [real_inner_smul_left,gram,d,div_mul_eq_mul_div]
    rw [← Finset.sum_div,projection_eq size ss sp.ne' (by linarith)]
    ring
  refine ⟨d,fun i => div_nonpos_of_nonpos_of_nonneg (neg i) (by positivity),bank,dot,?_⟩
  let v := ∑ j,d j • x j
  change ‖v‖^2 ≤ _
  have sq : ‖v‖^2=∑ j,d j*((z j-s/2)/M) := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪v,∑ j,d j • x j⟫=_
    simp only [inner_sum,real_inner_smul_right,v,dot]
  rw [sq]
  have wd (i) : |(z i-s/2)/M|≤1/(2*M) := by
    rw [abs_div,abs_of_pos mp,div_le_div_iff₀ mp (by positivity)]
    have small' : |z i-s/2|≤1/2 := abs_le.mpr ⟨by linarith [z0 i],by linarith [each i]⟩
    nlinarith [mul_le_mul_of_nonneg_right small' mp.le]
  have each' (i) : d i*((z i-s/2)/M) ≤ 1/(2*M^2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul (bank i) (wd i) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have total := Finset.sum_le_sum (s:=Finset.univ) fun j _ => each' j
  simpa [div_eq_mul_inv] using total

end LongTails.Proofs.SeparableLogisticAlternatingStart

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticFiring
namespace LongTails.Proofs.SeparableLogisticAlternatingStart

lemma frame {n r : ℕ} (room : r+3≤n) (rpos : 0<r) {a s : ℝ}
    (ha : 0≤a) (ss : s=1-((r:ℝ)-1)*a) (pos : 0≤s) :
    ∃ (x : Fin r → EuclideanSpace ℝ (Fin n)) (e f z : EuclideanSpace ℝ (Fin n)),
      (∀i j, ⟪x i,x j⟫=column a i j) ∧ ‖e‖=1 ∧ ‖f‖=1 ∧ ⟪e,f⟫=0 ∧
      ‖z‖=1 ∧ ⟪e,z⟫=0 ∧ ⟪f,z⟫=0 ∧ (∀i,⟪z,x i⟫=0) ∧ (∀i,⟪e,x i⟫=0) ∧ (∀i,⟪f,x i⟫=0) := by
  let emb : Fin r ↪ Fin n := Fin.castLEEmb (by omega)
  let E : Fin n := ⟨r,by omega⟩
  let F : Fin n := ⟨r+1,by omega⟩
  have extra (i : Fin r) : E≠emb i ∧ F≠emb i := by
    constructor <;> intro h <;> have eq:=congrArg Fin.val h
    · change r=i.val at eq;omega
    · change r+1=i.val at eq;omega
  have ef : E≠F := by intro h;have eq:=congrArg Fin.val h;change r=r+1 at eq;omega
  let Z : Fin n := ⟨r+2,by omega⟩
  have ez:E≠Z:=by intro h;have a:=congrArg Fin.val h;change r=r+2 at a;omega
  have fz:F≠Z:=by intro h;have a:=congrArg Fin.val h;change r+1=r+2 at a;omega
  have zx(i:Fin r):Z≠emb i:=by intro h;have a:=congrArg Fin.val h;change r+2=i.val at a;omega
  let A:=Real.sqrt (1+a)
  let b:=(Real.sqrt s-A)/r
  have rp : 0<(r:ℝ) := by exact_mod_cast rpos
  have A2 : A^2=1+a := Real.sq_sqrt (by linarith)
  have bind : b*r=Real.sqrt s-A := div_mul_cancel₀ _ rp.ne'
  have coef : 2*A*b+(r:ℝ)*b^2= -a := by
    apply mul_right_cancel₀ rp.ne'
    have eq:=congrArg (fun v:ℝ=>(A+v)^2) bind
    rw [add_sub_cancel,Real.sq_sqrt pos] at eq
    nlinarith only [eq,A2,ss]
  refine ⟨tangent emb A b,base E,base F,base Z,?_,by simp [base],by simp [base],by simp [base_inner,ef],by simp [base],by simp [base_inner,ez],by simp [base_inner,fz],?_,?_,?_⟩
  · intro i j
    rw [tangent_gram]
    by_cases h:i=j
    · subst j;simp [column,A2];linarith
    · simp [column,Ne.symm h];linarith
  · intro i
    simp [tangent,inner_add_right,real_inner_smul_right,inner_sum,base_inner,zx]
  · intro i
    simp [tangent,inner_add_right,real_inner_smul_right,inner_sum,base_inner,(extra _).1]
  · intro i
    simp [tangent,inner_add_right,real_inner_smul_right,inner_sum,base_inner,(extra _).2]

end LongTails.Proofs.SeparableLogisticAlternatingStart

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelper
namespace LongTails.Proofs.SeparableLogisticAlternatingStart
variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma coreSeparator (x : I → E) {a s : ℝ} (ss : s=1-((Fintype.card I:ℝ)-1)*a)
    (sp : 0<s) (gram : ∀j i,⟪x j,x i⟫=column a j i) :
    let u := s⁻¹ • ∑ i,x i
    (∀i,⟪u,x i⟫=1) ∧ ‖u‖^2=(Fintype.card I:ℝ)/s := by
  intro u
  have one (i) : ⟪u,x i⟫=1 := by
    have sum := gram_sum a (fun _:I => (1:ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at sum
    dsimp [u]
    simp_rw [real_inner_smul_left,sum_inner,gram,sum]
    rw [show 1+a-a*(Fintype.card I:ℝ)=s by linarith];field_simp
  refine ⟨one,?_⟩
  rw [← real_inner_self_eq_norm_sq]
  change ⟪u,s⁻¹ • ∑ i,x i⟫=_
  simp only [real_inner_smul_right,inner_sum,one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  ring

lemma dual (x : I → E) (e f : E) {a s N : ℝ} (ss : s=1-((Fintype.card I:ℝ)-1)*a)
    (sp : 0<s) (gram : ∀j i,⟪x j,x i⟫=column a j i)
    (d : I → ℝ) (dn : ∀i,d i≤0) (ee : ‖e‖=1) (ef : ⟪e,f⟫=0)
    (ex : ∀i,⟪e,x i⟫=0) (fx : ∀i,⟪f,x i⟫=0)
    (D : ℝ) (room : 0<N-(Fintype.card I:ℝ)/s) :
    let v := ∑i,d i • x i
    let u := s⁻¹ • ∑i,x i
    let w := Real.sqrt (N-(Fintype.card I:ℝ)/s)
    let b := (1-⟪u,v⟫)/w
    let A := v+b • e
    let Y := fun σ:Bool => A + (if σ then D else -D) • f
    let U := u+w • e
    0<b ∧ (∀i,⟪U,x i⟫=1) ∧ (∀σ,⟪U,Y σ⟫=1) ∧ ‖U‖^2=N ∧
      ∃c:I→ℝ, ∃ q:ℝ, (∀i,0≤c i) ∧ 0≤q ∧ U=(∑i,c i • x i)+q • Y true+q • Y false := by
  intro v u w b A Y U
  obtain ⟨one,nrm⟩ := coreSeparator x ss sp gram
  change (∀i,⟪u,x i⟫=1) at one
  change ‖u‖^2=(Fintype.card I:ℝ)/s at nrm
  have dot : ⟪u,v⟫=∑i,d i := by dsimp only [v];simp only [inner_sum,real_inner_smul_right,one,mul_one]
  have minus : ⟪u,v⟫≤0 := dot.trans_le (Finset.sum_nonpos fun i _ => dn i)
  have wp : 0<w := Real.sqrt_pos.mpr room
  have wp2 : w^2=N-(Fintype.card I:ℝ)/s := Real.sq_sqrt room.le
  have bp : 0<b := div_pos (by linarith) wp
  have bw : b*w=1-⟪u,v⟫ := div_mul_cancel₀ _ wp.ne'
  have ue : ⟪u,e⟫=0 := by
    dsimp [u];simp only [real_inner_smul_left,sum_inner,fun i => (real_inner_comm e (x i)).trans (ex i),Finset.sum_const_zero,mul_zero]
  have uf : ⟪u,f⟫=0 := by
    dsimp [u];simp only [real_inner_smul_left,sum_inner,fun i => (real_inner_comm f (x i)).trans (fx i),Finset.sum_const_zero,mul_zero]
  have ev : ⟪e,v⟫=0 := by dsimp only [v];simp [inner_sum,real_inner_smul_right,ex]
  refine ⟨bp,?_,?_,?_,?_⟩
  · intro i;change ⟪u+w • e,x i⟫=1;rw [inner_add_left,one,real_inner_smul_left,ex];ring
  · intro σ
    dsimp only [U,Y,A];simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      ue,uf,ev,ef,real_inner_self_eq_norm_sq,ee,one_pow,mul_zero,mul_one,zero_add,add_zero]
    linarith only [bw]
  · rw [← real_inner_self_eq_norm_sq]
    have eu : ⟪e,u⟫=0 := (real_inner_comm u e).trans ue
    dsimp only [U];simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      ue,eu,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos wp,ee,nrm,mul_zero,mul_one,zero_add,add_zero]
    linarith [wp2]
  · let q:=w/b
    have qn : 0≤q := (div_pos wp bp).le
    refine ⟨fun i=>s⁻¹-q*d i,q/2,fun i=>sub_nonneg_of_le (le_trans (mul_nonpos_of_nonneg_of_nonpos qn (dn i)) (inv_nonneg.mpr sp.le)),by positivity,?_⟩
    have prod : q*b=w := div_mul_cancel₀ _ bp.ne'
    have coale : (∑i,(s⁻¹-q*d i) • x i)= u-q • v := by
      dsimp only [u,v]
      simp only [sub_smul,Finset.sum_sub_distrib,Finset.smul_sum,smul_smul]
    rw [coale]
    change u+w • e=(u-q • v)+(q/2) • ((v+b • e)+D • f)+(q/2) • ((v+b • e)+(-D) • f)
    rw [← prod]
    module

end LongTails.Proofs.SeparableLogisticAlternatingStart
