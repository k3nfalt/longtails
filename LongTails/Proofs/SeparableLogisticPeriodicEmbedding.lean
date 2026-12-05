import LongTails.Proofs.SeparableLogisticPeriodicDual

namespace LongTails.Proofs.SeparableLogisticPeriodicEmbedding

open scoped RealInnerProductSpace
open SeparableLogisticPeriodicHelper SeparableLogisticPeriodicGram

variable {J ι:Type*} [Fintype J] [Fintype ι] [DecidableEq ι]

def block (G:ι→ι→ℝ) (aux:ι→ℝ) : Option ι→Option ι→ℝ
  | none,none=>1
  | none,some i=>aux i
  | some i,none=>aux i
  | some i,some j=>G i j

def full (g:ℝ) (K:Option ι→Option ι→ℝ) : Option (Option ι)→Option (Option ι)→ℝ
  | some i,some j=>K i j
  | _,_=>g^2

omit [DecidableEq ι] in
lemma launch_room (m:ι→ℝ) {B k g c:ℝ} (bp:0<B) (kh:8≤k) (mn:∀i,0≤m i) (mass:8*(∑i,m i)≤k)
    (x:ι→EuclideanSpace ℝ J) (xn:∀i,‖x i‖≤1) (U w:EuclideanSpace ℝ J) (one:∀i,⟪U,x i⟫=1)
    (size:16+‖U‖^2≤c) (cg:g^2*c=1) (warm:8*(2/B)*‖w‖*(1+‖U‖)≤k) :
    ‖core m B k g x U w‖≤1/2 ∧ |⟪U,core m B k g x U w⟫|≤1 := by
  have kp:0<k:=by linarith
  have cost:g^2*(16+‖U‖^2)≤1 := (mul_le_mul_of_nonneg_left size (sq_nonneg g)).trans_eq cg
  have small:g^2*‖U‖≤1 := by nlinarith only [cost,sq_nonneg (g*(‖U‖-1/2)),sq_nonneg g]
  have sq:g^2*‖U‖^2≤1:=by nlinarith only [cost,sq_nonneg g]
  have ratio:0≤2/B:=by positivity
  have w0:=mul_nonneg (mul_nonneg ratio (norm_nonneg w)) (norm_nonneg U)
  have w1:=mul_nonneg ratio (norm_nonneg w)
  constructor
  · apply (core_norm m bp kp mn x xn U w).trans
    rw [div_le_iff₀ kp]
    nlinarith only [warm,w0,small,mass,kh]
  · rw [core_axis m B k g x U w one,abs_div,abs_of_pos kp,div_le_one kp]
    have nn:0≤∑i,m i:=Finset.sum_nonneg (fun i _=>mn i)
    have inn:=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm U w) ratio
    have cut:=abs_sub ((2/B)*⟪U,w⟫) (∑i,m i)
    have cut':=abs_sub ((2/B)*⟪U,w⟫-(∑i,m i)) (g^2*‖U‖^2)
    rw [abs_mul,abs_of_nonneg ratio,abs_of_nonneg nn] at cut
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg g) (sq_nonneg ‖U‖))] at cut'
    nlinarith only [cut,cut',inn,warm,w1,mass,sq,kh]

lemma reserve (m:ι→ℝ) {B k g c D e:ℝ} (bp:0<B) (kh:8≤k) (mn:∀i,0≤m i) (mass:8*(∑i,m i)≤k)
    (x d:ι→EuclideanSpace ℝ J) (xn:∀i,‖x i‖≤1) (U w:EuclideanSpace ℝ J) (one:∀i,⟪U,x i⟫=1)
    (size:16+‖U‖^2≤c) (cg:g^2*c=1) (warm:8*(2/B)*‖w‖*(1+‖U‖)≤k)
    (dn:0≤D) (bound:∀i,‖d i‖≤D) (dual:∀i j,⟪d i,x j⟫=if i=j then 1 else 0)
    (H:Option ι→Option ι→ℝ) (sym:∀i j,H i j=H j i) (ep:0≤e)
    (close:∀i j,|H i j-block (fun i j=>⟪x i,x j⟫)
      (SeparableLogisticPeriodicLaunch.helper m B k g (fun i j=>⟪x i,x j⟫) (fun i=>⟪w,x i⟫)) i j|≤e)
    (slack:e*(Fintype.card (Option ι):ℝ)^2*(4*(1+D)*(1+‖U‖))^2≤1) :
    Matrix.PosSemidef (fun i j=>H i j-g^2) := by
  let t:=core m B k g x U w
  have room:=launch_room m bp kh mn mass x xn U w one size cg warm
  obtain ⟨z,α,β,hz,ha,hb,zu,zα,zβ⟩:=choose_axes U t size cg room.1 room.2
  let v:=rows x t α β
  let u:=axis U g z
  obtain ⟨un,uv,ur,vv,hv⟩:=geometry x U t zu one zα zβ
  obtain ⟨d',d'n,d'unit⟩:=SeparableLogisticPeriodicDual.certificate x d U t (g:=g) (by linarith : 1≤z)
    hb (by linarith only [room.1] : ‖t‖≤1) (by linarith : |α|≤1) dn bound dual
  let y:=fun i=>v i-g • u
  have vgram (i j):⟪v i,v j⟫=block (fun i j=>⟪x i,x j⟫)
      (SeparableLogisticPeriodicLaunch.helper m B k g (fun i j=>⟪x i,x j⟫) (fun i=>⟪w,x i⟫)) i j := by
    rcases i with _|i <;> rcases j with _|j
    · change ⟪rows x t α β none,rows x t α β none⟫=(1:ℝ)
      rw [real_inner_self_eq_norm_sq,ur,one_pow]
    · exact (hv j).trans (core_dot m B k g x U w one j)
    · rw [real_inner_comm];exact (hv i).trans (core_dot m B k g x U w one i)
    · exact vv i j
  have subtract (i j):⟪y i,y j⟫=⟪v i,v j⟫-g^2 := by
    have a:⟪u,v j⟫=g:=uv j
    have b:⟪v i,u⟫=g:=(real_inner_comm _ _).trans (uv i)
    have n:⟪u,u⟫=1:=by rw [real_inner_self_eq_norm_sq,show ‖u‖=1 from un,one_pow]
    simp only [y,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,a,b,n];ring
  apply perturb (fun i j=>⟪y i,y j⟫) _ ep (δ:=e*Fintype.card (Option ι)) ?_ le_rfl ?_ (fun i j=>congrArg (fun h:ℝ=>h-g^2) (sym i j))
  · intro i j;rw [subtract,sub_sub_sub_cancel_right,vgram];exact close i j
  · apply dual_floor y d' d'n d'unit (by positivity)
    convert slack using 1
    ring

end LongTails.Proofs.SeparableLogisticPeriodicEmbedding
