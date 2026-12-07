import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ObtuseExecution
import LongTails.Proofs.SeparableLogisticSimplexFrame

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticObtuse
namespace LongTails.Proofs.SeparableLogisticSparseCycle
variable {I E:Type*} [Fintype I] [DecidableEq I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma chart (x:I→E)(G:I→I→ℝ) (z:I→ℝ) {s M:ℝ} (sp:0 < s)(su:s ≤ 1)(mp:0 < M)
    (gram:∀i j,⟪x i,x j⟫=G i j)(total:∀i,∑j,G i j=s)(off:∀i j,j≠i → G i j ≤ 0)
    (z0:∀i,0 ≤ z i)(low:∀i,z i ≤ s/2):
    ∃d:I→ℝ,(∀i,d i ≤ 0) ∧ (∀i,|d i| ≤ 1/M) ∧
      let v:=∑i,d i • x i
      (∀i,⟪v,x i⟫=(z i-s/2)/M) ∧ ‖v‖^2 ≤ (Fintype.card I:ℝ)/(2*M^2):=by
  let w:=fun i=>(s/2-z i)/M
  have bounds(i):0 ≤ w i ∧ w i ≤ s/(2*M):=by
    dsimp only [w];refine ⟨div_nonneg (sub_nonneg.mpr (low i)) mp.le,?_⟩
    rw [show s/(2*M)=s/2/M by ring]
    exact div_le_div_of_nonneg_right (sub_le_self _ (z0 i)) mp.le
  obtain ⟨e,eq,range⟩:=bounded_solution (H:=G) sp off total w bounds
  let d:=fun i=> -e i
  have ebd(i):e i ≤ 1/(2*M):=(range i).2.trans_eq (by field_simp)
  have db(i):|d i| ≤ 1/M:=by
    simp only [d,abs_neg,abs_of_nonneg (range i).1]
    exact (ebd i).trans (one_div_le_one_div_of_le mp (by linarith only [mp]))
  let v:=∑i,d i • x i
  have proj(i):⟪v,x i⟫=(z i-s/2)/M:=by
    have g(j):⟪x j,x i⟫=G i j:=(real_inner_comm (x i) (x j)).trans (gram i j)
    have wval:∑j,G i j*e j=w i:=congrFun eq i
    dsimp only [v,d];simp only [sum_inner,real_inner_smul_left,g,neg_mul,Finset.sum_neg_distrib]
    simp_rw [mul_comm (e _)];rw [wval];dsimp only [w];ring
  refine ⟨d,fun i=>neg_nonpos.mpr (range i).1,db,proj,?_⟩
  have sq:‖v‖^2=∑i,e i*w i:=by
    rw [←real_inner_self_eq_norm_sq]
    calc
      ⟪v,v⟫=∑i,d i*⟪v,x i⟫:=by change ⟪v,∑i,d i • x i⟫=_;simp only [inner_sum,real_inner_smul_right]
      _=∑i,e i*w i:=by apply Finset.sum_congr rfl;intro i _;rw [proj];dsimp only [d,w];ring
  change ‖v‖^2 ≤ _
  rw [sq]
  have W(i):w i ≤ 1/M:=((bounds i).2.trans (div_le_div_of_nonneg_right su (by positivity))).trans (one_div_le_one_div_of_le mp (by linarith only [mp]))
  calc
    _ ≤ ∑_i:I,(1/(2*M))*(1/M) := Finset.sum_le_sum fun i _=>mul_le_mul (ebd i) (W i) (bounds i).1 (by positivity)
    _ = _ := by simp [nsmul_eq_mul];ring
end LongTails.Proofs.SeparableLogisticSparseCycle


open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticFiring
namespace LongTails.Proofs.SeparableLogisticSparseCycle

lemma frameThree {n r : ℕ} (room : r+3≤n) (G:Matrix (Fin r) (Fin r) ℝ)(ps:G.PosSemidef) :
    ∃ (x : Fin r → EuclideanSpace ℝ (Fin n)) (e f z : EuclideanSpace ℝ (Fin n)),
      (∀i j, ⟪x i,x j⟫=G i j) ∧ ‖e‖=1 ∧ ‖f‖=1 ∧ ⟪e,f⟫=0 ∧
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

  obtain ⟨w, gram⟩:=LongTails.Proofs.SeparableLogisticPeriodicGram.realize G ps
  let x (i:Fin r):EuclideanSpace ℝ (Fin n):=∑j,(w i j) • base (emb j)
  have read_i (i j:Fin r):⟪base (emb i),x j⟫=w j i:=by
    simp [x,inner_sum,real_inner_smul_right,base_inner,emb.injective.eq_iff]
  refine ⟨x,base E,base F,base Z,?_,by simp [base],by simp [base],by simp [base_inner,ef],by simp [base],by simp [base_inner,ez],by simp [base_inner,fz],?_,?_,?_⟩
  · intro i j
    rw [show ⟪x i,x j⟫=∑l,w i l*w j l by change ⟪∑l,(w i l) • base (emb l),x j⟫=_;simp [sum_inner,real_inner_smul_left,read_i],←gram]
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  · intro i;simp [x,inner_sum,real_inner_smul_right,base_inner,zx]
  · intro i;simp [x,inner_sum,real_inner_smul_right,base_inner,(extra _).1]
  · intro i;simp [x,inner_sum,real_inner_smul_right,base_inner,(extra _).2]

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [DecidableEq I] in
lemma coreSeparator (x : I → E) {s:ℝ}(sp:0 < s)(total:∀i,∑j,⟪x j,x i⟫=s) :
    let u := s⁻¹ • ∑ i,x i
    (∀i,⟪u,x i⟫=1) ∧ ‖u‖^2=(Fintype.card I:ℝ)/s := by
  intro u
  have one (i) : ⟪u,x i⟫=1 := by
    dsimp [u];simp only [real_inner_smul_left,sum_inner,total];field_simp
  refine ⟨one,?_⟩
  rw [← real_inner_self_eq_norm_sq]
  change ⟪u,s⁻¹ • ∑ i,x i⟫=_
  simp only [real_inner_smul_right,inner_sum,one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  ring

omit [DecidableEq I] in
lemma dual (x : I → E) (e f : E) {s N:ℝ}(sp:0 < s)(total:∀i,∑j,⟪x j,x i⟫=s)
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
  obtain ⟨one,nrm⟩ := coreSeparator x sp total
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

end LongTails.Proofs.SeparableLogisticSparseCycle
