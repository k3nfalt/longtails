import LongTails.Proofs.SeparableLogisticFirstFaceTail

open scoped RealInnerProductSpace
open LongTails.Proofs LongTails.Proofs.SeparableLogisticTrajectory

namespace LogisticUniformFaceEntranceEnergy

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma entrance (x : Fin n→E) (hx : ∀ i,‖x i‖≤1) {i j : Fin n} (ij : i≠j)
    {B : ℝ} {t : ℕ} (ht : 1≤t) (norm : ‖x i+x j‖≤142/100)
    (contact : ⟪point x B t,x i+x j⟫≤1/512) :
    ‖point x B 1‖^2 ≤ ((n:ℝ)-2)^2/4+1/512+142/100*(total x B t-n/2) := by
  let y:=(1/2:ℝ) • (x i+x j)
  let A:=(Finset.univ.erase i).erase j
  obtain ⟨_,card,split⟩:=SeparableLogisticFirstFaceTail.separate ij
  have first (k:Fin n) : coeff x B 1 k=1/2 := by simp [coeff,weight,point]
  have id : point x B 1-y=∑ k∈A,(1/2:ℝ) • x k := by
    rw [point_eq,split];simp_rw [first]
    dsimp only [y];rw [smul_add];abel
  have size : ‖point x B 1-y‖≤((n:ℝ)-2)/2 := by
    rw [id]
    have a:= (norm_sum_le _ _).trans <| Finset.sum_le_sum (s:=A) fun k _=> show ‖(1/2:ℝ) • x k‖≤1/2 by
      rw [norm_smul];norm_num;linarith only [hx k]
    rw [Finset.sum_const,nsmul_eq_mul] at a
    have cc : (A.card:ℝ)+2=n := by exact_mod_cast card
    linarith only [a,cc]
  have m:=norm_diff_le x B hx ht
  have start:=SeparableLogisticFirstFaceEnergy.initial x B
  rw [Fintype.card_fin] at start
  rw [start, norm_sub_rev] at m
  have yn : ‖y‖≤71/100 := by dsimp only [y];rw [norm_smul];norm_num;linarith only [norm]
  have bound:= (real_inner_le_norm (point x B 1-point x B t) y).trans (mul_le_mul m yn (norm_nonneg _) (by linarith only [m,norm_nonneg (point x B 1-point x B t)]))
  rw [inner_sub_left] at bound
  have dot : ⟪point x B t,y⟫≤1/1024 := by dsimp only [y];rw [real_inner_smul_right];linarith only [contact]
  have sq:=pow_le_pow_left₀ (norm_nonneg _) size 2
  rw [norm_sub_sq_real] at sq
  nlinarith only [sq,bound,dot,sq_nonneg ‖y‖]

lemma trajectory (x : Fin n→E) (hx : ∀ i,‖x i‖≤1) {B m h : ℝ} (bp : 0<B)
    (heat : 200*n≤B*m) {t : ℕ} (ht : 1≤t)
    (dose : ∀ s,1≤s → s<t → m≤∑ i,weight x B s i)
    (cup : ∀ s,1≤s → s<t → (∑ i,weight x B s i)≤h) :
    ‖point x B t‖^2≤‖point x B 1‖^2+(h+1/100)*(total x B t-(n:ℝ)/2) := by
  have start:=SeparableLogisticFirstFaceEnergy.initial x B
  rw [Fintype.card_fin] at start
  induction t,ht using Nat.le_induction with
  | base => simp [start]
  | succ s hs ih =>
    have prev:=ih (fun j hj lt=>dose j hj (by omega)) (fun j hj lt=>cup j hj (by omega))
    let M:=∑ i,weight x B s i
    have mp : 0≤M:=Finset.sum_nonneg (fun i _=>Real.sigmoid_nonneg _)
    have mn:=cup s hs (by omega)
    change M≤h at mn
    have any:=dose s hs (by omega)
    change m≤M at any
    have step:=SeparableLogisticIntervalEnergy.update x (0:E) (point x B s) (A:=0) bp hx (fun i=>by simp)
    simp only [sub_zero,neg_zero,Real.exp_zero,zero_mul,zero_add,mul_one,Fintype.card_fin] at step
    change ‖point x B (s+1)‖^2 ≤ ‖point x B s‖^2+M^2+2*n/B at step
    have room : 2*n/B≤M/100 := (div_le_iff₀ bp).mpr (by nlinarith only [heat,mul_le_mul_of_nonneg_right any bp.le])
    rw [total_succ]
    change _ ≤ ‖point x B 1‖^2+(h+1/100)*(total x B s+M-n/2)
    nlinarith only [step,room,prev,mul_le_mul_of_nonneg_right mn mp]

lemma bill {n a D S W I h : ℝ} (np : 0<n) (dp : 0≤D) (ap : 0≤a)
    (cost : a^2≥1-403/(100*n)) (mass : S=n/2+D) (nw : a*S≤W)
    (init : I≤(n-2)^2/4+1/512+142/100*D) (grow : W^2≤I+(h+1/100)*D) :
    a^2*D^2≤(h+145/100-n*a^2)*D+2+n/100 := by
  have square:=mul_self_le_mul_self (mul_nonneg ap (by linarith : 0≤S)) nw
  have z:=mul_le_mul_of_nonneg_right cost (sq_nonneg n)
  have id : 403/(100*n)*n^2=403*n/100 := by field_simp
  rw [mass] at square
  nlinarith only [square,z,id,grow,init,dp,np.le]

end LogisticUniformFaceEntranceEnergy
