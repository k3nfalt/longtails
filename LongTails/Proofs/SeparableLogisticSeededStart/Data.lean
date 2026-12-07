import LongTails.Proofs.SeparableLogisticSeededStart.Calendar
import LongTails.Proofs.SeparableLogisticInstances

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticInstances
namespace LongTails.Proofs.SeparableLogisticSeededStart

lemma actualData {p:Params} {I:Type*} [Fintype I] {x:I→Point p}
    {θ:I→ℝ} {c σ s m M:ℝ} (K:Kit x θ c σ s m M) (tag:Fin p.n→I ⊕ Option Bool)
    (onto:Function.Surjective tag)(rp:0<p.R)(gp:0<p.γ)(size:∀i,‖x i‖=1)(price:‖K.V‖=p.R/p.γ):
    ∃D:Instance p,∀i,signed D.val i=p.R • rows K (tag i):=by
  classical
  let X := rows K
  let Z:=fun j => X (tag j)
  let D : Data p := ⟨fun i => p.R • Z i, fun _=>true⟩
  have real (i) : signed D i=p.R • Z i := by simp [D,signed]
  let g:=p.γ/p.R
  have gpos : 0<g := div_pos gp rp
  have gpR : p.R*g=p.γ := by dsimp [g];field_simp
  have ng : ‖K.V‖*g=1 := by rw [price];dsimp [g];field_simp
  have vals (i) : ⟪K.V,X i⟫=1 := by
    cases i with
    | inl i => exact K.target i
    | inr b => cases b with | none => exact K.seedRead | some b => exact K.helper b
  have siz (i) : ‖X i‖≤1 := by
    cases i with
    | inl i => exact (size i).le
    | inr b => cases b with | none => exact K.unit.le | some b => exact K.bounded b
  have rad : radius D=p.R := by
    obtain ⟨j,jm⟩ := onto (.inr none)
    refine radius_of_witness D (fun j=>?_) j ?_
    · change ‖p.R • Z j‖≤p.R
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
      exact mul_le_of_le_one_right rp.le (siz _)
    · change p.R ≤ ‖p.R • X (tag j)‖
      rw [jm,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
      change _≤p.R*‖K.seed‖
      rw [K.unit,mul_one]
  obtain ⟨c,q,cn,qn,dual⟩:=K.cone
  let t : I ⊕ Option Bool → ℝ := Sum.elim c (fun b=>if b.isSome then q else 0)
  let ind (j : I ⊕ Option Bool) := (onto j).choose
  have code (j) : tag (ind j)=j := (onto j).choose_spec
  have tn (j) : 0≤t j := by cases j with | inl i => exact cn i | inr b => cases b with | none => exact le_rfl | some _ => exact qn
  have sum : ∑j,t j • X j=K.V := by
    rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_bool]
    dsimp [t,X,rows];simp only [zero_smul,zero_add];rw [dual];abel
  have sumT : (∑j,t j)=‖K.V‖^2 := by
    have h:=congrArg (fun w:Point p=>⟪K.V,w⟫) sum
    simpa only [inner_sum,real_inner_smul_right,vals,mul_one,real_inner_self_eq_norm_sq] using h
  have marg : margin D=p.γ := by
    refine margin_of_barycenter D (g • K.V) ind (fun j=>g^2*t j) gp.le ?_ ?_ (fun j=>mul_nonneg (sq_nonneg _) (tn j)) ?_ ?_
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos gpos,mul_comm,ng]
    · intro j
      rw [real,real_inner_smul_left,real_inner_smul_right]
      change p.γ≤g*(p.R*⟪K.V,X (tag j)⟫)
      rw [vals,mul_one,mul_comm,gpR]
    · rw [← Finset.mul_sum,sumT,←mul_pow,mul_comm g,ng,one_pow]
    · simp_rw [real,Z,code,smul_smul]
      calc
        (∑ j,((g^2*t j)*p.R) • X j) = (p.R*g^2) • ∑ j,t j • X j := by
          rw [Finset.smul_sum];simp_rw [smul_smul];apply Finset.sum_congr rfl;intro j _;congr 1;ring
        _=p.γ • g • K.V := by rw [sum,smul_smul,←gpR];congr 1;ring
      rw [smul_smul]
  exact ⟨⟨D,marg,rad⟩,real⟩

end LongTails.Proofs.SeparableLogisticSeededStart
