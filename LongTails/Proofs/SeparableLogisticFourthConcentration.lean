import LongTails.Proofs.SeparableLogisticFourthFrame

namespace LongTails.Proofs.SeparableLogisticFourthConcentration

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma radial_bound {n S W Dmax : ℝ} (large : 10^6≤n) (init : n/2≤S) (wp : 0≤W) (wu : W≤1)
    (energy : (S*W)^2≤n^2/4+(n+1)*(S-n/2))
    (cost : Dmax≤31/5) (loss : n*(1-W^2)≤Dmax) :
    S≤51*n/100 ∧ 99/100≤W ∧ S*(1-W)≤51*Dmax/199 := by
  let D:=S-n/2
  have nr : 0<n := by linarith only [large]
  have sp : 0<S := by linarith only [init,nr]
  have gap : D^2-D ≤ S^2*(1-W^2) := by dsimp only [D];nlinarith only [energy]
  have bill := mul_le_mul_of_nonneg_left gap nr.le
  have loss0 := loss.trans cost
  have fee := mul_le_mul_of_nonneg_right loss0 (sq_nonneg S)
  have small : D≤n/100 := by
    by_contra! no
    have d2 : 2≤D := by linarith only [no,large]
    have sr : S≤51*D := by dsimp only [D] at no ⊢;linarith only [no]
    have prod := mul_nonneg (show 0≤D-2 by linarith only [d2]) (show 0≤D by linarith only [d2])
    have stiff := mul_le_mul_of_nonneg_left prod nr.le
    have bigger:=mul_pos (show 0<n-40000 by linarith only [large]) (sq_pos_of_pos (by linarith only [d2] : 0<D))
    nlinarith only [bill,fee,stiff,pow_le_pow_left₀ sp.le sr 2,bigger]
  have cap : S≤51*n/100 := by dsimp only [D] at small;linarith only [small]
  have high : 99/100≤W := by
    by_contra! no
    have sq:=mul_self_lt_mul_self wp no
    have up:=mul_lt_mul_of_pos_left sq nr
    nlinarith only [loss0,up,large]
  have deficit : 0≤1-W := sub_nonneg.mpr wu
  have low:=mul_le_mul_of_nonneg_right (show 199/100≤1+W by linarith only [high]) (mul_nonneg nr.le deficit)
  have count:=mul_le_mul_of_nonneg_right cap deficit
  exact ⟨cap,high,by nlinarith only [low,count,loss]⟩

lemma radial {n S W : ℝ} (large : 10^6≤n) (init : n/2≤S) (wp : 0≤W) (wu : W≤1)
    (energy : (S*W)^2≤n^2/4+(n+1)*(S-n/2))
    (loss : n*(1-W^2)≤28/5) :
    S≤51*n/100 ∧ 99/100≤W ∧ S*(1-W)≤36/25  := by
  obtain ⟨hS,hW,hD⟩:=radial_bound large init wp wu energy (by norm_num : (28:ℝ)/5≤31/5) loss
  exact ⟨hS,hW,by linarith only [hD]⟩

lemma three {n : ℕ} (x : Fin n → E) (q : Fin n → ℝ) (weights : ∀ k,1/2≤q k)
    (S : ℝ) (ss : ∑ k,q k=S) (W : E) (sum : ∑ k,q k • x k=S • W)
    (hx : ∀ k,‖x k‖≤1) (wp : 99/100≤‖W‖) (cap : S*(1-‖W‖)≤36/25)
    {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ci : ⟪W,x i⟫≤1/100) (cj : ⟪W,x j⟫≤1/100) (ck : ⟪W,x k⟫≤1/100) : False := by
  let h:=fun a=>⟪W,x a⟫/‖W‖
  have pos : 0<‖W‖ := by linarith only [wp]
  have hb a : h a≤1 := (div_le_one pos).mpr ((real_inner_le_norm _ _).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx a) pos.le))
  have upper a (ha : ⟪W,x a⟫≤1/100) : h a≤1/90 := (div_le_iff₀ pos).mpr (by linarith only [ha,wp])
  have ip : (∑ a,q a*⟪W,x a⟫)=S*‖W‖^2 := by
    calc
      _=⟪W,∑ a,q a • x a⟫ := by simp only [inner_sum,real_inner_smul_right]
      _=_ := by rw [sum,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have fee : (∑ a,q a*(1-h a))≤36/25 := by
    simp only [h,mul_sub,mul_one,Finset.sum_sub_distrib,←mul_div_assoc,←Finset.sum_div,ip,ss]
    have cancel : S*‖W‖^2/‖W‖=S*‖W‖ := by field_simp
    rw [cancel];linarith only [cap]
  have qn a : 0≤q a := by linarith only [weights a]
  have sub:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun a=>q a*(1-h a))
    (Finset.subset_univ ({i,j,k}:Finset (Fin n))) (fun a _ _=>mul_nonneg (qn a) (sub_nonneg.mpr (hb a)))
  simp only [Finset.sum_insert (show i∉({j,k}:Finset (Fin n)) by simp [ij,ik]),
    Finset.sum_insert (show j∉({k}:Finset (Fin n)) by simp [jk]),Finset.sum_singleton] at sub
  have low a (ha : h a≤1/90) := mul_le_mul (weights a) (show 89/90≤1-h a by linarith only [ha])
    (by norm_num : (0:ℝ)≤89/90) (qn a)
  linarith only [sub,fee,low i (upper i ci),low j (upper j cj),low k (upper k ck)]

end LongTails.Proofs.SeparableLogisticFourthConcentration
