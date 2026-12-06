import LongTails.Proofs.SeparableLogisticFirstFaceSmallWindow
import LongTails.Proofs.SeparableLogisticCenteredFaceEnergy

namespace LongTails.Proofs.SeparableLogisticFirstCollision

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma aligned {x y u:E}{g:ℝ}(gp:0≤g)(hu:‖u‖=1)(xx:‖x‖≤1)(yy:‖y‖≤1)
    (ux:g≤⟪u,x⟫)(uy:g≤⟪u,y⟫): 2*g^2-1≤⟪x,y⟫:=by
  have low:2*g≤‖x+y‖:=calc
    _≤⟪u,x+y⟫:=by rw [inner_add_right];linarith only [ux,uy]
    _≤‖x+y‖:=by simpa only [hu,one_mul] using real_inner_le_norm u (x+y)
  have h:=pow_le_pow_left₀ (by positivity) low 2
  rw [norm_add_sq_real] at h
  nlinarith only [h,pow_le_pow_left₀ (norm_nonneg _) xx 2,pow_le_pow_left₀ (norm_nonneg _) yy 2]
lemma obstruction (w e u:E){g c q n S:ℝ}(gp:0≤g)(cg:c*g^2=1)(sp:0≤S)
    (un:‖u‖=1)(en:‖e‖≤1)(ue:g≤⟪u,e⟫)(uw:g*S≤⟪u,w⟫)
    (q2:2≤q)(q4:q≤4)
    (reserve:1/100≤1+n*q/2-((n-2)/2)^2-(c-1)*q^2/4)
    (energy:‖w-e‖^2≤((n-2)/2)^2+q*(S-n/2))
    (hit:⟪w,e⟫≤2/2^20):False:=by
  let h:=q/2
  have h1:1≤h:=by dsimp only [h];linarith only [q2]
  have hp:0≤h:=zero_le_one.trans h1
  have low:g*(S+h)≤‖w+h • e‖:=calc
    _≤⟪u,w+h • e⟫:=by rw [inner_add_right,real_inner_smul_right];nlinarith only [uw,mul_le_mul_of_nonneg_left ue hp]
    _≤_:=by simpa only [un,one_mul] using real_inner_le_norm u (w+h • e)
  have sq:=pow_le_pow_left₀ (mul_nonneg gp (add_nonneg sp hp)) low 2
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg hp,real_inner_smul_right] at sq
  rw [norm_sub_sq_real] at energy
  have dual:q*(S+h)-c*q^2/4≤(g*(S+h))^2:=by
    have z:=mul_nonneg (sq_nonneg g) (sq_nonneg (S+h-c*q/2))
    have id(a:ℝ):c*g^2*a=a:=by rw [cg,one_mul]
    nlinarith only [z,id (q*S),id (q*h),id (c*q^2)]
  have hb:h^2-1≥0:=by nlinarith only [sq_nonneg (h-1),h1]
  have eff:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) en 2) hb
  have tiny:=mul_le_mul_of_nonneg_left hit (show 0≤2*(h+1) by positivity)
  dsimp only [h] at eff tiny dual sq
  nlinarith only [reserve,energy,sq,dual,eff,tiny,q4]

lemma work {n:ℕ}(x:Fin n→E)(hx:∀i,‖x i‖≤1)(u:E)(un:‖u‖=1){g B m q:ℝ}
    (gn:0≤g)(sep:∀i,g≤⟪u,x i⟫)(bp:0<B)(heat:2*10^6*(n:ℝ)≤B*m)
    (fee:3-4*g^2+1/100≤q)(t:ℕ)(live:m≤∑i,weight x B t i)
    (one:(∑i,weight x B t i)≤1+1/1000)(a b:Fin n):
    let e:=(1/2:ℝ) • (x a+x b)
    ‖point x B (t+1)-e‖^2≤‖point x B t-e‖^2+q*(∑i,weight x B t i):=by
  intro e
  let M:=∑i,weight x B t i
  have mn:0≤M:=Finset.sum_nonneg (fun i _=>show 0≤weight x B t i from Real.sigmoid_nonneg _)
  have step:=SeparableLogisticIntervalEnergy.update x (0:E) (point x B t) (A:=0) bp hx (fun i=>by simp)
  simp only [sub_zero,neg_zero,Real.exp_zero,zero_mul,zero_add,mul_one,Fintype.card_fin] at step
  change ‖point x B (t+1)‖^2≤‖point x B t‖^2+M^2+2*(n:ℝ)/B at step
  have thermal:2*(n:ℝ)/B≤M/10^6:= (div_le_iff₀ bp).mpr (by nlinarith only [heat,mul_le_mul_of_nonneg_right live bp.le])
  have val i:2*g^2-1≤⟪x i,e⟫:=by
    dsimp only [e];rw [real_inner_smul_right,inner_add_right]
    linarith only [aligned gn un (hx i) (hx a) (sep i) (sep a),aligned gn un (hx i) (hx b) (sep i) (sep b)]
  have shift:⟪point x B t,e⟫+(2*g^2-1)*M≤⟪point x B (t+1),e⟫:=by
    conv_rhs => lhs;rw [point]
    rw [inner_add_left,sum_inner]
    apply add_le_add_right
    dsimp only [M];rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i _
    rw [real_inner_smul_left]
    change (2*g^2-1)*weight x B t i ≤ weight x B t i*⟪x i,e⟫
    nlinarith only [mul_le_mul_of_nonneg_left (val i) (show 0≤weight x B t i from Real.sigmoid_nonneg _)]
  rw [norm_sub_sq_real,norm_sub_sq_real]
  change M≤1+1/1000 at one
  change _≤_+q*M
  nlinarith only [step,thermal,shift,mul_le_mul_of_nonneg_right one mn,mul_le_mul_of_nonneg_right fee mn,mn]
lemma mass {n:ℕ}(x:Fin n→E)(np:0<n){B θ:ℝ}(bp:0<B)(tp:0<θ)(dust:(n:ℝ)*θ≤1/1000)
    (window:1/(B*θ)≤2/2^20)(t:ℕ)
    (no:∀i j,i≠j→⟪point x B t,x i⟫≤2/2^20→⟪point x B t,x j⟫≤2/2^20→False):
    (∑i,weight x B t i)≤1+1/1000:=by
  classical
  let _:Nonempty (Fin n):=⟨⟨0,np⟩⟩
  obtain ⟨a,_,cap⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin n)) (weight x B t) Finset.univ_nonempty
  have small i (hi:i∈Finset.univ.erase a):weight x B t i≤θ:=by
    by_contra! hot
    have one:θ≤weight x B t a:=hot.le.trans (cap i (Finset.mem_univ _))
    exact no i a (Finset.ne_of_mem_erase hi) ((margin_touched x bp tp t i hot.le).trans window)
      ((margin_touched x bp tp t a one).trans window)
  have h:=Finset.sum_le_sum small
  rw [Finset.sum_const,nsmul_eq_mul] at h
  have count:(((Finset.univ.erase a).card:ℕ):ℝ)≤n:=by exact_mod_cast (Finset.card_le_univ (Finset.univ.erase a)).trans_eq (Fintype.card_fin n)
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  have raw:weight x B t a≤1:=Real.sigmoid_le_one _
  linarith only [h,raw,mul_le_mul_of_nonneg_right count tp.le,dust]

lemma initial {n:ℕ}(x:Fin n→E)(hx:∀i,‖x i‖≤1)(B:ℝ){i j:Fin n}(ij:i≠j):
    ‖point x B 1-(1/2:ℝ) • (x i+x j)‖^2≤(((n:ℝ)-2)/2)^2:=by
  let A:=(Finset.univ.erase i).erase j
  obtain ⟨_,card,split⟩:=SeparableLogisticFirstFaceTail.separate ij
  have cc:(A.card:ℝ)+2=n:=by exact_mod_cast card
  have first k:coeff x B 1 k=1/2:=by simp [coeff,weight,point]
  have eq:point x B 1-(1/2:ℝ) • (x i+x j)=∑ k∈A,(1/2:ℝ) • x k:=by
    rw [point_eq,split];simp_rw [first];rw [smul_add];abel
  have b:=(norm_sum_le A (fun k=>(1/2:ℝ) • x k)).trans (Finset.sum_le_sum (s:=A) (fun k _=>show ‖(1/2:ℝ) • x k‖≤1/2 by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))];linarith only [hx k]))
  rw [eq]
  rw [Finset.sum_const,nsmul_eq_mul] at b
  exact pow_le_pow_left₀ (norm_nonneg _) (b.trans_eq (by linarith only [cc])) 2
lemma excluded {n:ℕ}(x:Fin n→E)(hx:∀i,‖x i‖≤1)(u:E)(un:‖u‖=1){g B c q:ℝ}
    (gp:0≤g)(cg:c*g^2=1)(sep:∀i,g≤⟪u,x i⟫)
    (q2:2≤q)(q4:q≤4)(reserve:1/100≤1+(n:ℝ)*q/2-(((n:ℝ)-2)/2)^2-(c-1)*q^2/4)
    (t:ℕ)(i j:Fin n)
    (energy:‖point x B t-(1/2:ℝ) • (x i+x j)‖^2≤(((n:ℝ)-2)/2)^2+q*(total x B t-n/2))
    (hi:⟪point x B t,x i⟫≤2/2^20)(hj:⟪point x B t,x j⟫≤2/2^20):False:=by
  let e:=(1/2:ℝ) • (x i+x j)
  have en:‖e‖≤1:=by
    rw [show ‖e‖=(1/2:ℝ)*‖x i+x j‖ by dsimp only [e];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(1/2:ℝ))]]
    linarith only [norm_add_le (x i) (x j),hx i,hx j]
  have ue:g≤⟪u,e⟫:=by dsimp only [e];rw [real_inner_smul_right,inner_add_right];linarith only [sep i,sep j]
  have sp:0≤total x B t:=Finset.sum_nonneg (fun k _=>coeff_nonneg x B t k)
  have uw:g*total x B t≤⟪u,point x B t⟫:=by
    rw [point_eq,inner_sum,total,Finset.mul_sum]
    apply Finset.sum_le_sum;intro k _
    rw [real_inner_smul_right,mul_comm g]
    exact mul_le_mul_of_nonneg_left (sep k) (coeff_nonneg ..)
  apply obstruction _ e u gp cg sp un en ue uw q2 q4 reserve energy
  dsimp only [e];rw [real_inner_smul_right,inner_add_right];linarith only [hi,hj]
lemma history {n:ℕ}(x:Fin n→E)(hx:∀i,‖x i‖≤1)(u:E)(un:‖u‖=1){g B m c q θ:ℝ}
    (np:0<n)(gp:0≤g)(cg:c*g^2=1)(sep:∀i,g≤⟪u,x i⟫)
    (q2:2≤q)(q4:q≤4)(fee:3-4*g^2+1/100≤q)
    (reserve:1/100≤1+(n:ℝ)*q/2-(((n:ℝ)-2)/2)^2-(c-1)*q^2/4)
    (bp:0<B)(heat:2*10^6*(n:ℝ)≤B*m)(tp:0<θ)(dust:(n:ℝ)*θ≤1/1000)
    (window:1/(B*θ)≤2/2^20){t:ℕ}(ht:1≤t)(live:∀k<t,m≤∑i,weight x B k i):
    ∀i j:Fin n,i≠j→‖point x B t-(1/2:ℝ) • (x i+x j)‖^2≤(((n:ℝ)-2)/2)^2+q*(total x B t-n/2):=by
  induction t,ht using Nat.le_induction with
  | base =>
    intro i j ij
    rw [SeparableLogisticFirstFaceEnergy.initial,Fintype.card_fin,sub_self,mul_zero,add_zero]
    exact initial x hx B ij
  | succ t _ ih =>
    have earlier:=ih (fun k hk=>live k (by omega))
    have one:=mass x np bp tp dust window t (fun i j ij=>excluded x hx u un gp cg sep q2 q4 reserve t i j (earlier i j ij))
    intro i j ij
    have pay:=work x hx u un gp sep bp heat fee t (live t (by omega)) one i j
    rw [total_succ]
    linarith only [earlier i j ij,pay]

end LongTails.Proofs.SeparableLogisticFirstCollision
