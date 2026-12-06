import LongTails.Proofs.SeparableLogisticVirtualFace.Energy
import LongTails.Proofs.SeparableLogisticIntervals.Displacement

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiniteFace LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticIntervals
namespace LongTails.Proofs.SeparableLogisticVirtualFace
variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [Fintype J]

lemma virtualRank (x:I→E) (u:E) (v:J→E) (a:J→I→ℝ) {B c δ:ℝ} (bp:0<B) (cp:0<c)
    (un:‖u‖^2≤c) (sz:∀i,‖x i‖≤1) (sep:∀i,1≤⟪u,x i⟫) (lo:∀j i,0≤a j i)
    (one:∀j,∑i,a j i=1) (mv:∀j,v j=mix x (a j)) (off:∀i j,i≠j→⟪v i,v j⟫≤δ)
    (dp:0≤δ) (du:δ≤1/4) (rr:0<(Fintype.card J:ℝ)) (tiny:(Fintype.card J:ℝ)^2*δ≤1)
    {T:ℕ} (ht:1≤T) (warm:∀s<T,(Fintype.card I:ℝ)/B≤∑i,weight x B s i)
    (touch:∀j,⟪point x B T,v j⟫≤1/c) (n4:4≤(Fintype.card I:ℝ)) :
    0 ≤ c-Fintype.card J+1 ∧
    (Fintype.card I:ℝ)/2-2 ≤
       (c-Fintype.card J+1)*(3*((Fintype.card I:ℝ)-Fintype.card J+17*(c-Fintype.card J)+19)+2) := by
  classical
  let r:ℝ:=Fintype.card J
  let n:ℝ:=Fintype.card I
  let L:=3*(n-r+17*(c-r)+19)
  let M:=total x B T
  let e:=r⁻¹ • ∑ j,v j
  have vs (j:J):‖v j‖≤1:=by rw [mv];exact (mixNorm x _ (lo j) sz).trans_eq (one j)
  have us (j:J):1≤⟪u,v j⟫:=by rw [mv,←one j];exact mixRead x u _ (lo j) sep
  have r1 : 1≤r := by
    have hn : 0<Fintype.card J := by exact_mod_cast rr
    dsimp only [r]
    exact_mod_cast (show 1≤Fintype.card J by omega)
  have rδ : r*δ≤1 := by
    change r^2*δ≤1 at tiny
    nlinarith only [tiny,mul_nonneg (mul_nonneg (sub_nonneg.mpr r1) rr.le) dp]
  choose rep hr using fun j=>closeRow x (a j) (lo j) (one j) sz
  have close (j:J): ‖x (rep j)-v j‖^2≤1-‖v j‖^2:=by simpa only [mv] using hr j
  have defic:=deficit u v cp dp un us off
  have EC : ∀w:I→ℝ,(∀i,0≤w i)→(∀i,w i≤1)→‖mix x w‖^2≤L*∑i,w i:=by
    intro w wp wu
    apply (energy x v rep w wp wu sz vs close dp du off).trans
    apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun i _=>wp i))
    dsimp only [L,n,r] at *
    linarith only [rδ,tiny,defic]
  have nm:=energyAlong x bp EC T warm
  have hit : ⟪point x B T,e⟫ ≤ 1/c := by
    dsimp only [e];rw [real_inner_smul_right,inner_sum,inv_mul_eq_div,div_le_iff₀ rr]
    simpa [r,mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>touch j)
  have eu : 1≤⟪u,e⟫:=by
    dsimp only [e];rw [real_inner_smul_right,inner_sum,inv_mul_eq_div,le_div_iff₀ rr,one_mul]
    simpa [r] using Finset.sum_le_sum (s:=Finset.univ) (fun j _=>us j)
  have ep : 0 < ‖e‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (by intro h;rw [h,inner_zero_right] at eu;linarith))
  have g:=gramUnit v dp off
  have sn := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>pow_le_pow_left₀ (norm_nonneg _) (vs j) 2)
  simp only [one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at sn
  have en : ‖e‖^2 ≤ (r+1)/r^2 := by
    dsimp only [e];rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rr),mul_pow]
    rw [inv_pow,inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    dsimp only [r];linarith only [sn,g,tiny]
  have inv : r-1 ≤ 1/‖e‖^2 := by
    apply (le_div_iff₀ ep).mpr
    have z:=mul_le_mul_of_nonneg_left en (sub_nonneg.mpr r1)
    apply z.trans
    rw [mul_div_assoc',div_le_one (sq_pos_of_pos rr)]
    nlinarith
  have M0 : n/2 ≤ M := by
    have hh:=Finset.sum_le_sum (s:=Finset.univ) fun i _=> start x B ht i
    simpa [M,total,n,div_eq_mul_inv] using hh
  have Mpos:0<M:=by change 4≤n at n4;linarith only [M0,n4]
  have mass : M≤⟪u,point x B T⟫:=by rw [point_eq];exact mixRead x u _ (coeff_nonneg x B T) sep
  have eq : c*(1/c)=1 := by field_simp
  obtain ⟨lf,pr⟩:=tangent u (point x B T) e Mpos.le ep rfl un eu mass hit (by positivity)
    (by rw [eq]; change 4≤n at n4;linarith only [M0,n4])
  rw [eq] at pr
  have le:c-1/‖e‖^2≤c-r+1:=by linarith only [inv]
  have prec:=pr.trans ((mul_le_mul_of_nonneg_right le (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_left nm (lf.trans le)))
  change (M-1)^2 ≤ (c-r+1)*((L+2)*M) at prec
  have go : M-2 ≤ (c-r+1)*(L+2) := by
    apply (mul_le_mul_iff_left₀ Mpos).mp;nlinarith only [prec]
  refine ⟨lf.trans le,?_⟩
  change n/2-2≤(c-r+1)*(L+2)
  linarith only [go,M0]

lemma arcRank (x:I→E) (u:E) {B c δ:ℝ} (bp:0<B) (cp:0<c) (un:‖u‖^2≤c)
    (sz:∀i,‖x i‖≤1) (sep:∀i,1≤⟪u,x i⟫) (t:ℕ) (z:J→ℕ) (time:∀j,z j≤t)
    (pos:∀j,0<total x B t-total x B (z j)) (feas:∀j i,0≤⟪point x B (z j),x i⟫)
    (hot:∀s<t,(Fintype.card I:ℝ)≤B*(∑i,weight x B s i)^2)
    (warm:∀s<t,(Fintype.card I:ℝ)/B≤∑i,weight x B s i)
    (short:∀j,2*c*(total x B t-total x B (z j))≤1)
    (scale:∀i j,i≠j →
      2*(total x B t-total x B (z j))≤δ*(total x B t-total x B (z i)) ∨
      2*(total x B t-total x B (z i))≤δ*(total x B t-total x B (z j)))
    (dp:0≤δ) (du:δ≤1/4) (rr:0<(Fintype.card J:ℝ)) (tiny:(Fintype.card J:ℝ)^2*δ≤1)
    (n4:4≤(Fintype.card I:ℝ)) :
    0 ≤ c-Fintype.card J+1 ∧
    (Fintype.card I:ℝ)/2-2 ≤
       (c-Fintype.card J+1)*(3*((Fintype.card I:ℝ)-Fintype.card J+17*(c-Fintype.card J)+19)+2) := by
  let M:=fun j=>total x B t-total x B (z j)
  let Y:=fun j=>point x B t-point x B (z j)
  let a:=fun j i=> (coeff x B t i-coeff x B (z j) i)/M j
  let v:=fun j=>(M j)⁻¹ • Y j
  have lo j i:0≤a j i:=div_nonneg (sub_nonneg.mpr (coeff_mono x B i (time j))) (pos j).le
  have one j:∑i,a j i=1:=by
    dsimp only [a,M,total];rw [←Finset.sum_div,Finset.sum_sub_distrib];exact div_self (pos j).ne'
  have mv j:v j=mix x (a j):=by
    dsimp only [v,Y,mix,a];rw [arc,Finset.smul_sum]
    apply Finset.sum_congr rfl;intro i _;rw [smul_smul];congr 1;ring
  have paint (i j:J) (order:2*M j≤δ*M i) : ⟪v i,v j⟫≤δ := by
    have ij := pair x bp sz (time j) (feas i) (fun k _ kt=>hot k kt)
    change ⟪Y i,Y j⟫ ≤ 2*(M j)^2 at ij
    dsimp only [v];rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,←mul_inv_rev,inv_mul_eq_div]
    apply (div_le_iff₀ (mul_pos (pos j) (pos i))).mpr
    nlinarith only [ij,mul_le_mul_of_nonneg_right order (pos j).le]
  have off i j (ne:i≠j):⟪v i,v j⟫≤δ:=by
    rcases scale i j ne with h|h
    · exact paint i j h
    · rw [real_inner_comm];exact paint j i h
  have hit j:⟪point x B t,v j⟫≤1/c:=by
    have ih:=pair x bp sz (s:=0) (time j) (by simp [point]) (fun k _ kt=>hot k kt)
    simp only [point,sub_zero] at ih
    change ⟪point x B t,Y j⟫≤2*(M j)^2 at ih
    dsimp only [v];rw [real_inner_smul_right,inv_mul_eq_div,div_le_iff₀ (pos j)]
    apply ih.trans
    have sm:2*M j≤1/c:=(le_div_iff₀ cp).mpr (by nlinarith only [short j])
    nlinarith only [mul_le_mul_of_nonneg_right sm (pos j).le]
  have ht:1≤t:=by
    by_contra! no
    have h:t=0:=by omega
    have posj:Nonempty J:=Fintype.card_pos_iff.mp (by exact_mod_cast rr)
    let j:=Classical.choice posj
    have zz:z j=t:=le_antisymm (time _) (by omega)
    have bad:=pos j;rw [zz,sub_self] at bad;exact lt_irrefl _ bad
  exact virtualRank x u v a bp cp un sz sep lo one mv off dp du rr tiny ht warm hit n4

end LongTails.Proofs.SeparableLogisticVirtualFace
