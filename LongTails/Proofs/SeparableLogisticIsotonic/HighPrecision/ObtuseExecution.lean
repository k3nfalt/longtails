import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ObtuseFrame
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.ObtuseTrace
import LongTails.Proofs.SeparableLogisticRepeatedHorizon

namespace LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticRepeatedData
open SeparableLogisticHelper (make)
open SeparableLogisticNormalization (score_scaled path_scaled)
open SeparableLogisticExecution
open SeparableLogisticTrajectory (point)
open scoped RealInnerProductSpace

lemma witness {p : Params} {r m : ℕ} [NeZero r] (index : (Fin r ⊕ Fin m) ≃ Fin p.n)
    (k : Fin m) (key : Fin r) (embed : Fin r ↪ Fin p.n) (free : Fin p.n) (fresh : ∀ i, embed i ≠ free)
    (G : Matrix (Fin r) (Fin r) ℝ) {s g B d M E : ℝ}
    (sym : ∀ i j, G i j=G j i) (diag : ∀ i, G i i=1) (off : ∀ i j, j≠i → G i j≤0)
    (entry : ∀ i j, |G i j|≤1) (total : ∀ i, ∑ j, G i j=s) (s1 : s≤1)
    (gap : 0<s-r*g^2) (small : 2*M≤s) (mg : g^2+r*(g^2+s/m)^2/(s-r*g^2) ≤ 1)
    (hg : 0 ≤ g) (hr : 0 < p.R) (margin : p.R*g=p.γ) (hB : 0 ≤ B)
    (l : List (Fin r)) (v0 w : Fin r → ℝ) (pos : ∀ i, 0≤w i) (mass : ∑ i,w i≤M)
    (trace : Trace G B d M E l v0 w) (err : ℕ → ℝ) (zero : 0≤err 0)
    (growth : ∀ j<l.length, Real.exp (-(B*((p.n:ℝ)*g^2/2)))+(1+r*B)*err j+E≤err (j+1))
    (room : ∀ j<l.length, M+err j≤(p.n:ℝ)*g^2/2)
    (miss : ∀ j<l.length, (p.n:ℝ)*p.ε<d-B*err j) (start : p.ε<Real.log 2) :
    ∃ I : Instance p, ∀ j≤l.length, p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  classical
  let H : Matrix (Fin r) (Fin r) ℝ := fun i j => G i j-g^2
  have hs i : ∑ j, H i j=s-r*g^2 := by simp [H,Finset.sum_sub_distrib,total]
  have hps := laplacian (H:=H) (fun i j => by simp only [H,sym i j])
    (fun i j hj => sub_nonpos.mpr ((off i j hj).trans (sq_nonneg g))) hs gap.le
  obtain ⟨u,v,hu,perp,hv⟩ := coordinate embed free fresh H hps
  have wmax (i : Fin r) : w i ≤ M := (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)).trans mass
  have mp : 0 < (m:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  obtain ⟨t,tp,cross,hcap⟩ := helper (g:=g) u v w mp hu perp (fun i j hj => by rw [hv];exact sub_nonpos.mpr ((off i j hj).trans (sq_nonneg g)))
    (fun i => by simpa only [hv] using hs i) gap (fun i=>⟨pos i,by linarith [wmax i]⟩)
  simp only [sub_add_cancel] at cross hcap
  let h := make u v t g
  let y := fun i => g • u+v i
  have hgram (i j : Fin r) : ⟪y i,y j⟫=G i j := by
    have hp : ⟪v i,u⟫=0 := (real_inner_comm u (v i)).trans (perp i)
    simp [y,inner_add_right,inner_add_left,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hg,hu,hv,H,perp,hp]
  have unit (i : Fin r) : ‖y i‖=1 := by
    have eq := (hgram i i).trans (diag i)
    rw [real_inner_self_eq_norm_sq] at eq
    nlinarith [norm_nonneg (y i)]
  have hradius : ‖h‖≤1 := by nlinarith only [hcap,mg,sq_nonneg (‖h‖-1),norm_nonneg h]
  let I : Instance p := ⟨data index y h p.R, (exact_margin index k u v t p.R g hr.le hg hu perp tp).trans margin,
    exact_radius index y h p.R hr.le hradius unit key⟩
  let x := normalized index y h
  let ψ (j : ℕ) (i : Fin r) := ⟪point x B (j+1),y i⟫
  have init (i : Fin r) : ψ 0 i = w i := by
    have csum : ∑ j, G j i=s := by simpa only [sym _ i] using total i
    simp only [ψ,point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,sum_inner,real_inner_smul_left]
    rw [←Finset.mul_sum,sum_rows index y h (fun z=>⟪z,y i⟫)]
    simp only [hgram,csum,nsmul_eq_mul,h,y,cross]
    field_simp; ring
  have ghost (i : Fin r) : (m:ℝ)*|⟪h,y i⟫|≤1 := by
    rw [show ⟪h,y i⟫=(2*w i-s)/m from cross i,abs_div,abs_of_pos mp,
      abs_of_nonpos (by linarith [wmax i] : 2*w i-s≤0)]
    field_simp
    linarith [pos i]
  obtain ⟨_,hit⟩ := trace.replay (ghost:=Real.exp (-(B*((p.n:ℝ)*g^2/2)))) entry hB ψ err (fun i => by simpa only [init,sub_self,abs_zero] using zero)
    (fun j hj warm i => by
      have hstep := physical_step index u v t hg tp hu perp hB ghost j (fun k=>(warm k).trans (room j hj)) i
      change |ψ (j+1) i-advance (fun k l=>⟪y k,y l⟫) B (ψ j) i| ≤ _ at hstep
      simpa only [hgram] using hstep)
    (fun j hj => by simpa using growth j hj)
  have failure (j : ℕ) (hj : j<l.length) : p.ε<loss I.val ((step I.val (B*(p.n:ℝ)/p.R^2))^[j+1] 0) := by
    obtain ⟨i,seen⟩ := hit j hj
    let b := index (Sum.inl i)
    have risk := (miss j hj).trans_le seen
    have scaled := signed_row index y h p.R
    have lower := SeparableLogisticActiveData.row_loss I.val ((B/p.R) • point x B (j+1)) b
    rw [score_scaled I.val x hr.ne' scaled B (point x B (j+1)) b] at lower
    rw [path_scaled I.val x hr.ne' scaled]
    apply lt_of_lt_of_le _ lower
    rw [lt_div_iff₀ (by exact_mod_cast p.n.pos : 0<(p.n:ℝ))]
    simpa only [mul_comm,x,b,normalized,Equiv.symm_apply_apply,Sum.elim_inl] using risk
  refine ⟨I,fun j hj => ?_⟩
  have failed (i : ℕ) (hi : i≤j) : p.ε<loss I.val ((step I.val (B*(p.n:ℝ)/p.R^2))^[i] 0) := by
    cases i with
    | zero => simpa only [Function.iterate_zero_apply,loss_zero] using start
    | succ i => exact failure i (by omega)
  rw [stopped_of_miss I.val _ j (fun i hi=>failed i hi.le)]
  exact failed j le_rfl

end LongTails.Proofs.SeparableLogisticObtuse

namespace LongTails.Proofs.SeparableLogisticObtuse
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution
open SeparableLogisticShadowScale (cumulative_errors)

variable {ι : Type*} [Fintype ι]

structure Network (G : ι→ι→ℝ) (f s : ℝ) : Prop where
  symmetric : ∀ i j, G i j = G j i
  unit : ∀ i, G i i = 1
  row : ∀ i, ∑ j, G i j=s
  floor : ∀ i j, j ≠ i → G i j ≤ -f
  bounded : ∀ i j, |G i j| ≤ 1
  slack : 0≤s
  angle : 0≤f

lemma horizon {p : Params} {r m : ℕ} (hn : r+m=p.n.val) (hr : 2≤r) (hm : 1≤m)
    (key : Fin r) (l : List (Fin r)) {G : Matrix (Fin r) (Fin r) ℝ}
    {f s g B δ D V Z : ℝ} (net : Network G f s) (s1 : s≤1)
    (ready : pivots G (2*δ) l (fun i=>if i=key then D/2 else 0))
    (hg : 0<g) (gap : 0<s-r*g^2) (fit : g^2+r*(g^2+s/m)^2/(s-r*g^2) ≤ 1)
    (sD : D≤s/8) (D1 : D≤1/64) (Dpos : 0<D)
    (margin : p.R*g=p.γ) (rp : 0<p.R) (hp : 1≤B) (dp : 0<δ) (d1 : δ≤1)
    (risk : (p.n:ℝ)*p.ε<δ/4) (start : p.ε<Real.log 2)
    (card : (r:ℝ)+2≤Z) (dz : 8≤δ*Z) (DZ : 4≤D*Z)
    (room : V+6*D≤(m:ℝ)*g^2/2) (cold : V≤f*δ/4) (vp : 0<V)
    (thermal : ((l.length:ℝ)+4)*Real.log (Z*B)≤B*V)
    (numerical : (l.length:ℝ)*(2*Real.log (2/δ)/B)≤δ)
    (scale : Real.log (2/δ)/B≤δ/2) :
    ∃ I : Instance p, ∀ j≤l.length, p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  classical
  let : NeZero r := ⟨by omega⟩
  let index : (Fin r ⊕ Fin m) ≃ Fin p.n := Fintype.equivOfCardEq (by simp;omega)
  let v (i : Fin r) := if i=key then D/2 else 0
  have init (i : Fin r) : 0≤v i := by dsimp [v];split <;> positivity
  have mass : ∑ i, v i=D/2 := by simp [v]
  have small : 1/2+(l.length:ℝ)*(Real.log (2/δ)/B/δ)≤1 := by
    apply (mul_le_mul_iff_left₀ dp).mp
    have id : (1/2+(l.length:ℝ)*(Real.log (2/δ)/B/δ))*δ = δ/2 + (l.length:ℝ)*(2*Real.log (2/δ)/B)/2 := by field_simp
    rw [id,one_mul];linarith only [numerical]
  have bp : 0<B := by linarith
  obtain ⟨w,nw,mw,trace⟩ := inverse net.unit net.floor (fun i=>net.row i ▸ net.slack)
    net.bounded bp dp net.angle d1 (by linarith only [D1] : D/2 ≤ 1/2) scale l v v ready
    init init mass.le 1 (by simp) le_rfl small
  let E := (r:ℝ)*Real.exp (-(B*(f*δ/2)))
  let ghost := Real.exp (-(B*((p.n:ℝ)*g^2/2)))
  have np : (m:ℝ)≤(p.n:ℝ) := by exact_mod_cast (by omega : m≤p.n.val)
  have base : V≤(p.n:ℝ)*g^2/2 := by
    nlinarith only [room,Dpos,mul_le_mul_of_nonneg_right np (sq_nonneg g)]
  have ghost_bound : ghost ≤ Real.exp (-(B*V)) := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left base bp.le))
  have energy : E ≤ r*Real.exp (-(B*V)) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith only [cold,vp] : V≤f*δ/2) bp.le))
  have sum : ghost+E≤(r+1)*Real.exp (-(B*V)) := by linarith only [ghost_bound,energy]
  obtain ⟨e,e0,grow,bounded⟩ := cumulative_errors l.length hp (by linarith only [card,Nat.cast_nonneg (α:=ℝ) r] : 2≤Z)
    (Nat.cast_nonneg r) card dz DZ (show 0≤ghost from (Real.exp_pos _).le)
    (show 0≤E by dsimp [E];positivity) sum thermal
  let embed : Fin r ↪ Fin p.n := Fin.castLEEmb (by omega)
  let a : Fin p.n := ⟨r,by omega⟩
  have fresh (i : Fin r) : embed i≠a := by
    intro eq
    have f:=congrArg Fin.val eq
    exact i.isLt.ne (show i.val=r from f)
  apply witness index ⟨0,by omega⟩ key embed a fresh G net.symmetric net.unit
    (fun i j h => (net.floor i j h).trans (neg_nonpos.mpr net.angle)) net.bounded net.row s1 gap
    (by linarith only [sD,Dpos]) fit hg.le rp margin bp.le l v w nw mw
    (by simpa only [Fintype.card_fin] using trace) e e0 (fun j _ => grow j) _ _ start
  · intro j hj
    have hbound := (bounded j hj.le).2
    have r1 : 1≤(r:ℝ) := by exact_mod_cast (by omega : 1≤r)
    by_cases he : 0≤e j
    · nlinarith only [hbound,mul_le_mul_of_nonneg_right r1 he,room,vp,Dpos,mul_le_mul_of_nonneg_right np (sq_nonneg g)]
    · nlinarith only [he,room,vp,Dpos,mul_le_mul_of_nonneg_right np (sq_nonneg g)]
  · intro j hj
    linarith only [risk,(bounded j hj.le).1,dp]

end LongTails.Proofs.SeparableLogisticObtuse
