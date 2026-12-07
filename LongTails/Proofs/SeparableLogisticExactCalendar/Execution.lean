import LongTails.Proofs.SeparableLogisticExactCalendar.Replay
import LongTails.Proofs.SeparableLogisticExactCalendar.Calibration
open LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRepeatedData
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTrajectory (point)
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticExactCalendar

lemma physicalRows {p:Params}{r m:ℕ}[NeZero r](index:(Fin r ⊕ Fin m) ≃ Fin p.n)
    (k:Fin m)(embed:Fin r ↪ Fin p.n)(free:Fin p.n)(fresh:∀i,embed i≠free)
    (G:Matrix (Fin r) (Fin r) ℝ){s f g B ζ δ M:ℝ}(net:Network G f s)(gap:0<s-r*g^2)
    (C:Gates r f s ((p.n:ℝ)*g^2/2) B ζ δ M)(hg:0≤g)(hr:0<p.R)
    (v0:Fin r→ℝ)(vn:∀j,0≤v0 j)(mass:∑j,v0 j≤M)(T:ℕ)(act:ℕ→Fin r)
    (pivot:∀t<T,δ≤plan ζ G v0 act t (act t))(miss:(p.n:ℝ)*p.ε<δ/2)(start:p.ε<Real.log 2):
    ∃ (u:Point p) (v:Fin r→Point p) (t:Fin r→ℝ),
      ‖u‖=1 ∧ (∀i,⟪u,v i⟫=0) ∧ (∀i,0≤t i) ∧
      (∀i,‖g • u+v i‖=1) ∧
      ‖make u v t g‖^2≤g^2+r*(g^2+s/m)^2/(s-r*g^2) ∧
      (∀i j,i≠j→⟪g • u+v i,g • u+v j⟫≤0) ∧
      (∀i,⟪make u v t g,g • u+v i⟫≤0) ∧
      let D := data index (fun i=>g • u+v i) (make u v t g) p.R
      ∀j≤T,p.ε<loss D ((step D (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  classical
  have off(i j)(ne:j≠i):G i j≤0:=(net.floor i j ne).trans (neg_nonpos.mpr net.angle)
  let H : Matrix (Fin r) (Fin r) ℝ := fun i j => G i j-g^2
  have hs i : ∑ j, H i j=s-r*g^2 := by simp [H,Finset.sum_sub_distrib,net.row]
  have hps := laplacian (H:=H) (fun i j => by simp only [H,net.symmetric i j])
    (fun i j hj => sub_nonpos.mpr ((off i j hj).trans (sq_nonneg g))) hs gap.le
  obtain ⟨u,v,hu,perp,hv⟩ := coordinate embed free fresh H hps
  have mp : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  obtain ⟨w,cw,cert⟩:=Calibration.calibration (g:=g) u v mp gap hu perp
    (fun i j hj => by rw [hv];exact sub_nonpos.mpr ((off i j hj).trans (sq_nonneg g)))
    (fun i=>by simpa only [hv] using hs i)
  simp only [sub_add_cancel] at cert
  have inputs(a:Fin r→ℝ)(h:∀i,0≤a i ∧ a i≤M):∀i,0≤a i ∧ 2*a i≤s:=fun i=>⟨(h i).1,by linarith only [C.core,(h i).2]⟩
  obtain ⟨z,good,endpoint,fire⟩:=scores net (by simpa only [Fintype.card_fin] using C) v0 vn mass T act pivot mp.le g w cw
    (fun a h=>(cert a (inputs a h)).1)
  let a:=anchor z
  let t:=w a
  obtain ⟨tp,cross,hcap⟩:=cert a (inputs a good)
  let h := make u v t g
  let y := fun i => g • u+v i
  have hgram (i j : Fin r) : ⟪y i,y j⟫=G i j := by
    have hp : ⟪v i,u⟫=0 := (real_inner_comm u (v i)).trans (perp i)
    simp [y,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hg,hu,hv,H,perp,hp]
  have unit (i : Fin r) : ‖y i‖=1 := by
    have eq := (hgram i i).trans (net.unit i)
    rw [real_inner_self_eq_norm_sq] at eq
    nlinarith [norm_nonneg (y i)]
  let D:=data index y h p.R
  let x := normalized index y h
  let ψ (j : ℕ) (i : Fin r) := ⟪point x B (j+1),y i⟫
  have init (i : Fin r) : ψ 0 i = a i := by
    have csum : ∑ j, G j i=s := by simpa only [net.symmetric _ i] using net.row i
    simp only [ψ,point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,sum_inner,real_inner_smul_left]
    rw [←Finset.mul_sum,sum_rows index y h (fun z=>⟪z,y i⟫)]
    simp only [hgram,csum,nsmul_eq_mul,h,y,t,cross]
    field_simp; ring

  let l:ℕ→ℝ:=fun j=>g*⟪point x B (j+1),u⟫
  have ax(b:Fin p.n):⟪x b,u⟫=g:=by
    obtain ⟨v',rfl⟩:=index.surjective b
    cases v' <;> simp [x,y,h,normalized,make,inner_add_left,inner_sub_left,sum_inner,real_inner_smul_left,fun i=>(real_inner_comm u (v i)).trans (perp i),hu]
  have initL:l 0=(p.n:ℝ)*g^2/2:=by
    dsimp only [l];simp [point,sum_inner,real_inner_smul_left,ax,nsmul_eq_mul];ring
  have changeScore(W:Point p):⟪W,h⟫=helperScore t (fun i=>⟪W,y i⟫) (g*⟪W,u⟫):=by
    dsimp only [h,make,helperScore,y]
    simp only [inner_sub_right,real_inner_smul_right,inner_sum,inner_add_right]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,←Finset.sum_mul]
    ring
  have hcal:=replay (G:=G) (s:=s) (m:=(m:ℝ)) (g:=g) (A:=(p.n:ℝ)*g^2/2) z endpoint fire ψ l (funext init) initL
  have hit:∀j<T,∃i,δ/2≤Real.sigmoid (-(B*ψ j i)):=by
    apply hcal
    intro j hj
    let W:=point x B (j+1)
    let Q:=(fun i=>Real.sigmoid (-(B*⟪W,y i⟫)))
    let ξ:=Real.sigmoid (-(B*⟪W,h⟫))
    have helper:Real.sigmoid (-(B*helperScore t (ψ j) (l j)))=ξ:=by rw [←changeScore W]
    change (∀i,ψ (j+1) i=ψ j i+(∑k,Q k*G k i)+(2*a i-s)*Real.sigmoid (-(B*helperScore t (ψ j) (l j)))) ∧
      l (j+1)=l j+g^2*((∑k,Q k)+(m:ℝ)*Real.sigmoid (-(B*helperScore t (ψ j) (l j))))
    rw [helper]
    constructor
    · intro i
      change ⟪W+∑ b,Real.sigmoid (-(B*⟪W,x b⟫)) • x b,y i⟫=_
      rw [inner_add_left,sum_inner]
      simp only [real_inner_smul_left]
      rw [sum_rows index y h (fun k=>Real.sigmoid (-(B*⟪W,k⟫))*⟪k,y i⟫)]
      simp only [hgram,nsmul_eq_mul]
      have fee:(m:ℝ)*⟪h,y i⟫=2*a i-s:=by change (m:ℝ)*⟪make u v (w a) g,g • u+v i⟫=_;rw [cross];field_simp
      change ⟪W,y i⟫+((∑k,Q k*G k i)+(m:ℝ)*(ξ*⟪h,y i⟫))=⟪W,y i⟫+(∑k,Q k*G k i)+(2*a i-s)*ξ
      linear_combination ξ*fee
    · change g*⟪W+∑ b,Real.sigmoid (-(B*⟪W,x b⟫)) • x b,u⟫=_
      rw [inner_add_left,sum_inner];simp only [real_inner_smul_left,ax,←Finset.sum_mul]
      rw [sum_rows index y h (fun k=>Real.sigmoid (-(B*⟪W,k⟫)))]
      dsimp only [l,Q,ξ,W];simp only [nsmul_eq_mul];ring
  have failure (j : ℕ) (hj : j<T) : p.ε<loss D ((step D (B*(p.n:ℝ)/p.R^2))^[j+1] 0) := by
    obtain ⟨i,seen⟩ := hit j hj
    let b := index (Sum.inl i)
    have risk := miss.trans_le seen
    have scaled := signed_row index y h p.R
    have lower := LongTails.Proofs.SeparableLogisticActiveData.row_loss D ((B/p.R) • point x B (j+1)) b
    rw [score_scaled D x hr.ne' scaled B (point x B (j+1)) b] at lower
    rw [path_scaled D x hr.ne' scaled]
    apply lt_of_lt_of_le _ lower
    rw [lt_div_iff₀ (by exact_mod_cast p.n.pos : 0<(p.n:ℝ))]
    simpa only [mul_comm,x,b,normalized,Equiv.symm_apply_apply,Sum.elim_inl] using risk
  refine ⟨u,v,t,hu,perp,tp,unit,hcap,fun i j ne=>?_,fun i=>?_,?_⟩
  · rw [show ⟪g • u+v i,g • u+v j⟫=G i j from hgram i j];exact off i j ne.symm
  · change ⟪make u v (w a) g,g • u+v i⟫≤0
    rw [cross]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (inputs a good i).2) mp.le
  · intro _ j hj
    cases j with
    | zero=>simpa only [Function.iterate_zero_apply,loss_zero] using start
    | succ j=>exact failure j (by omega)

lemma physical {p:Params}{r m:ℕ}[NeZero r](index:(Fin r ⊕ Fin m) ≃ Fin p.n)
    (k:Fin m)(key:Fin r)(embed:Fin r ↪ Fin p.n)(free:Fin p.n)(fresh:∀i,embed i≠free)
    (G:Matrix (Fin r) (Fin r) ℝ){s f g B ζ δ M:ℝ}(net:Network G f s)(gap:0<s-r*g^2)
    (fit:g^2+r*(g^2+s/m)^2/(s-r*g^2)≤1)
    (C:Gates r f s ((p.n:ℝ)*g^2/2) B ζ δ M)(hg:0≤g)(hr:0<p.R)(margin:p.R*g=p.γ)
    (v0:Fin r→ℝ)(vn:∀j,0≤v0 j)(mass:∑j,v0 j≤M)(T:ℕ)(act:ℕ→Fin r)
    (pivot:∀t<T,δ≤plan ζ G v0 act t (act t))(miss:(p.n:ℝ)*p.ε<δ/2)(start:p.ε<Real.log 2):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  obtain ⟨u,v,t,hu,perp,tp,unit,radius,_,_,raw⟩:=
    physicalRows index k embed free fresh G net gap C hg hr v0 vn mass T act pivot miss start
  let y:=fun i=>g • u+v i
  let h:=make u v t g
  have norm:‖h‖≤1:=by nlinarith only [radius,fit,norm_nonneg h,sq_nonneg (‖h‖-1)]
  let I:Instance p:=⟨data index y h p.R,(exact_margin index k u v t p.R g hr.le hg hu perp tp).trans margin,
    exact_radius index y h p.R hr.le norm unit key⟩
  refine ⟨I,fun j hj=>?_⟩
  rw [stopped_of_miss I.val _ j (fun t ht=>raw t (ht.le.trans hj))]
  exact raw j hj

end LongTails.Proofs.SeparableLogisticExactCalendar
