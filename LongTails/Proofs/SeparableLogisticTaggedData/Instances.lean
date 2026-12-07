import LongTails.Proofs.SeparableLogisticTaggedData.Execution
import LongTails.Proofs.SeparableLogisticTwoTypeHorizon
import LongTails.Proofs.SeparableLogisticExactCalendar.Execution

section
open Real
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs
open LongTails.Proofs.SeparableLogisticNormalization LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticPlane LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticActiveData
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTaggedData
lemma twoTag {p:Params}{k:ℕ}(index:(Fin k ⊕ Unit) ≃ Fin p.n)(e:Fin 2 ↪Fin p.n)
    {g b s R:ℝ}(kp:0<(k:ℝ))(gp:0<g)(bp:0<b)(sp:0<s)(sb:s≤b)
    (unit:g^2+b^2=1)(cross:g^2-b*s≤0)(rp:0<R)(mar:R*g=p.γ)
    (sq:(k:ℝ)*R^2=p.R^2)(positive:0≤p.R)(rk:1≤(k:ℝ)):
    let D:=two index e g b s R
    ∃J:Instance p,obtuse J.val ∧ ∀B t j,
      ⟪SeparableLogisticTrajectory.point (signed J.val) B t,signed J.val j⟫=
      ⟪SeparableLogisticTrajectory.point (signed D) B t,signed D j⟫:=by
  classical
  let a:=plane e g (-s)
  let h:=plane e g b
  let i: (Unit ⊕ Fin k) ≃ Fin p.n:=(Equiv.sumComm _ _).trans index
  let d:= b/(b+s)
  let u:=plane e 1 0
  have nz:b+s≠0:=by positivity
  have hn:‖h‖=1:=by
    have z:⟪h,h⟫=1:=by dsimp only [h];rw [inner_plane];nlinarith only [unit]
    rw [real_inner_self_eq_norm_sq] at z;nlinarith [norm_nonneg h]
  have an:‖a‖≤1:=by
    have e':⟪a,a⟫=g^2+s^2:=by dsimp only [a];rw [inner_plane];ring
    rw [real_inner_self_eq_norm_sq] at e';nlinarith [sq_le_sq₀ sp.le bp.le |>.mpr sb]
  have hnorm:‖R • h‖=R:=by simp [norm_smul,abs_of_pos rp,hn]
  have sum:d+s/(b+s)=1:=by dsimp [d];field_simp
  have mid:d • a+(s/(b+s)) • h=g • u:=by
    dsimp only [d,a,h,u];rw [plane_smul,plane_smul,plane_smul,plane_add];congr 1
    · field_simp
    · field_simp;ring
  have rx:∀j,signed (two index e g b s R) j=raw i (fun _=>R • a) (R • h) j:=by
    intro j;obtain ⟨j,rfl⟩:=index.surjective j
    cases j <;>simp [two,signed_row,normalized,raw,i,a,h]
  obtain ⟨J,jg,js⟩:=asData i kp (fun _=>R • a) (R • h) (fun _=>d) (s/(b+s))
    (fun _=>div_nonneg bp.le (by positivity)) (by positivity) (by simpa using sum)
    u (mar ▸ mul_pos rp gp) (fun _=>by simp [u,a,real_inner_smul_right,inner_plane,mar])
    (by simp [u,h,real_inner_smul_right,inner_plane,mar])
    (by simp only [Fintype.sum_unique];rw [smul_comm d R,smul_comm (s/(b+s)) R,←smul_add,mid,smul_smul,mar])
    positive (fun _=>by rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp];exact
      (mul_le_of_le_one_right rp.le an).trans ((sq_le_sq₀ rp.le positive).mp
        (by rw [←sq];exact le_mul_of_one_le_left (sq_nonneg _) rk)))
    (by rw [hnorm,sq]) (.inr (by rw [hnorm,sq])) (fun _ _ ne=>False.elim (ne (Subsingleton.elim _ _)))
    (fun _=>by rw [real_inner_smul_left,real_inner_smul_right];dsimp only [a,h];rw [inner_plane]
               exact mul_nonpos_of_nonneg_of_nonpos rp.le (mul_nonpos_of_nonneg_of_nonpos rp.le (by linarith only [cross])))
  exact ⟨J,jg,by simpa only [funext rx] using js⟩
end LongTails.Proofs.SeparableLogisticTaggedData
end

section
open Real
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs
open LongTails.Proofs.SeparableLogisticNormalization LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticRepeatedData LongTails.Proofs.SeparableLogisticHelper
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTaggedData
lemma helperTag {p:Params}{r m:ℕ}(index:(Fin r ⊕ Fin m) ≃ Fin p.n)(mp:0<(m:ℝ))
    (key:Fin r)(u:Point p)(v:Fin r→Point p)(t:Fin r→ℝ){g:ℝ}
    (gp:0<g)(uni:‖u‖=1)(perp:∀i,⟪u,v i⟫=0)(tn:∀i,0≤t i)
    (unit:∀i,‖g • u+v i‖=1)(rp:0<p.R)(mar:p.R*g=p.γ)
    (cap:(m:ℝ)*‖make u v t g‖^2≤1)
    (off:∀i j,i≠j → ⟪g • u+v i,g • u+v j⟫≤0)
    (cr:∀i,⟪make u v t g,g • u+v i⟫≤0):
    let D:=data index (fun i=>g • u+v i) (make u v t g) p.R
    ∃J:Instance p,obtuse J.val ∧ ∀B t j,
      ⟪SeparableLogisticTrajectory.point (signed J.val) B t,signed J.val j⟫=
      ⟪SeparableLogisticTrajectory.point (signed D) B t,signed D j⟫:=by
  classical
  let y:=fun i=>g • u+v i
  let h:=make u v t g
  let d:=(1+∑i,t i)⁻¹
  obtain ⟨dp,one,ctr⟩:=helper_bary u v t g tn
  have yread i:⟪u,y i⟫=g:=by simp [y,inner_add_right,real_inner_smul_right,uni,perp]
  have hread:⟪u,h⟫=g:=by simp [h,make,inner_sub_right,real_inner_smul_right,inner_sum,uni,perp]
  have nr (z:Point p):‖p.R • z‖=p.R*‖z‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
  have same: signed (data index y h p.R)= raw index (fun i=>p.R • y i) (p.R • h):=by
    ext1 j;obtain ⟨j,rfl⟩:=index.surjective j
    cases j <;>simp [signed_row,normalized,raw]
  obtain ⟨J,jo,tr⟩:=asData index mp (fun i=>p.R • y i) (p.R • h)
    (fun i=>d*t i) d (fun i=>mul_nonneg dp.le (tn i)) dp.le one
    u (mar ▸ mul_pos rp gp) (fun i=>by rw [real_inner_smul_right,yread,mar])
    (by rw [real_inner_smul_right,hread,mar])
    (by
        simp_rw [smul_comm _ p.R];rw [←Finset.smul_sum,←smul_add,ctr,smul_smul,mar])
    rp.le (fun i=>by rw [nr,unit,mul_one])
    (by rw [nr,mul_pow];calc _ = p.R^2*((m:ℝ)*‖h‖^2):=by ring
                             _ ≤ _:=mul_le_of_le_one_right (sq_nonneg _) cap)
    (.inl ⟨key,by rw [nr,unit,mul_one]⟩)
    (fun i j ne=>by rw [real_inner_smul_left,real_inner_smul_right];exact mul_nonpos_of_nonneg_of_nonpos rp.le (mul_nonpos_of_nonneg_of_nonpos rp.le (off i j ne)))
    (fun i=>by rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm];exact mul_nonpos_of_nonneg_of_nonpos rp.le (mul_nonpos_of_nonneg_of_nonpos rp.le (cr i)))
  exact ⟨J,jo,by simpa only [←same] using tr⟩
end LongTails.Proofs.SeparableLogisticTaggedData
end
