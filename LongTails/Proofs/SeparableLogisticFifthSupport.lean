import LongTails.Proofs.SeparableLogisticFifthMixture

namespace LongTails.Proofs.SeparableLogisticFifthSupport

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma band (x : ι → E) (G : Finset ι) (card : G.card=4) (hx : ∀ i,‖x i‖≤1)
    (norm : ∀ i∈G,999/1000≤‖x i‖^2) (cross : ∀ i∈G,∀ j∈G,i≠j → |⟪x i,x j⟫|≤1/60) (i : ι) (ig : i∈G) :
    1-1/16≤⟪∑ j∈G,x j,x i⟫ ∧ ⟪∑ j∈G,x j,x i⟫≤1+1/16 := by
  have sz : (G.erase i).card=3 := by rw [Finset.card_erase_of_mem ig,card]
  have phi (j) (hj : j∈G.erase i) := abs_le.mp (cross j (Finset.mem_of_mem_erase hj) i ig (Finset.ne_of_mem_erase hj))
  have lo:=Finset.sum_le_sum (s:=G.erase i) (fun j hj=>(phi j hj).1)
  have hi:=Finset.sum_le_sum (s:=G.erase i) (fun j hj=>(phi j hj).2)
  simp only [Finset.sum_const,sz,nsmul_eq_mul,Nat.cast_ofNat] at lo hi
  rw [sum_inner,←Finset.sum_erase_add G (fun j=>⟪x j,x i⟫) ig,real_inner_self_eq_norm_sq]
  constructor <;> nlinarith only [lo,hi,norm i ig,pow_le_pow_left₀ (norm_nonneg _) (hx i) 2]

omit [Fintype ι] [DecidableEq ι] in
lemma support (x : ι → E) (G : Finset ι) (q : ι → ℝ) (half : ∀ i,1/2≤q i)
    (pos : ∀ i∈G,0≤⟪∑ j∈G,x j,x i⟫) :
    ‖∑ j∈G,x j‖^2/4≤‖∑ j∈G,q j • x j‖^2 := by
  let U:=∑ j∈G,x j
  let V:=∑ j∈G,q j • x j
  let D:=∑ j∈G,(q j-1/2) • x j
  have same : V=(1/2:ℝ) • U+D := by
    dsimp only [U,V,D];simp only [sub_smul,Finset.sum_sub_distrib,←Finset.smul_sum];abel
  have non : 0≤⟪U,D⟫ := by
    simp only [D,inner_sum,real_inner_smul_right]
    exact Finset.sum_nonneg fun i hi=>mul_nonneg (sub_nonneg.mpr (half i)) (pos i hi)
  change ‖U‖^2/4≤‖V‖^2
  rw [same,norm_add_sq_real,norm_smul,real_inner_smul_left,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
  nlinarith only [sq_nonneg ‖D‖,non]

omit [Fintype ι] [DecidableEq ι] in
lemma reserve (x : ι → E) (G : Finset ι) (q : ι → ℝ) (half : ∀ i,1/2≤q i)
    (weights : (∑ i∈G,q i)≤9/4) (w : E) (feas : ∀ i,0≤⟪w,x i⟫)
    (pos : ∀ i∈G,0≤⟪∑ j∈G,x j,x i⟫) {O τ l : ℝ} (lp : 20000≤l) (tn : 0≤τ)
    (outside : ‖w-(∑ i∈G,q i • x i)‖^2≤O) :
    let U:=∑ j∈G,x j
    let D:=4-‖U‖^2
    0≤D+32*τ → ⟪w,U⟫≤2000*(D+32*τ)+2000*τ →
      ‖w+l • U‖^2+l^2/2*(D+32*τ)≤O+4*(l^2-1/4)+40*l^2*τ := by
  intro U D dn margin
  let V:=∑ i∈G,q i • x i
  have credit:=support x G q half pos
  have qn i : 0≤q i := by linarith only [half i]
  have cap i (hi : i∈G) : q i≤3 := by
    have z:=Finset.single_le_sum (f:=q) (fun j _=>qn j) hi
    linarith only [z,weights]
  have charge : ⟪w,V⟫≤3*⟪w,U⟫ := by
    simp only [V,U,inner_sum,real_inner_smul_right,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_right (cap i hi) (feas i))
  change ‖w-V‖^2≤O at outside
  change ‖U‖^2/4≤‖V‖^2 at credit
  rw [norm_sub_sq_real] at outside
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith only [lp]),real_inner_smul_right,mul_pow]
  have ln : 0≤l := by linarith only [lp]
  have stiff : 0≤l^2/2-4000*l-12001 := by nlinarith only [sq_nonneg (l-10000),lp]
  have toll : 0≤8*l^2-4000*l-12020 := by nlinarith only [sq_nonneg (l-10000),lp]
  have identity : ‖U‖^2=4-D := by dsimp only [D];ring
  rw [identity] at credit ⊢
  nlinarith only [outside,credit,charge,margin,mul_le_mul_of_nonneg_left margin ln,
    mul_nonneg stiff dn,mul_nonneg toll tn,dn,tn,real_inner_comm V w]

lemma price {n S c D τ V : ℝ} (large : 10^6≤n) (initial : n/2≤S) (cl : 1≤c) (cu : c≤6)
    (tn : 0≤τ) (dn : 0≤D+32*τ) :
    let k:=n-4
    let l:=(k^2-4)/(2*n)
    let C:=4+n^2/(k^2-4)
    V+l^2/2*(D+32*τ)≤k^2/4+(n+1)*τ+4*(l^2-1/4)+40*l^2*τ →
      (S+4*l)^2≤c*V → D+32*τ≤4096*(max 0 (c-C)+τ) := by
  intro k l C reserve cone
  have cp : 0<c := by linarith only [cl]
  have np : 0<n := by linarith only [large]
  have kd : 0<k^2-4 := by dsimp only [k];nlinarith only [sq_nonneg (n-5),large]
  have ln : n/4≤l := (le_div_iff₀ (by positivity)).mpr (by dsimp only [k];nlinarith only [sq_nonneg (n-16),large])
  have lu : l≤n := (div_le_iff₀ (by positivity)).mpr (by dsimp only [k];nlinarith only [sq_nonneg n,large])
  let P:=(k^2-4)/4+4*l^2
  have eq : (n/2+4*l)^2=C*P := by dsimp only [P,l,C];field_simp [np.ne',kd.ne'];ring
  have cash : C*P≤c*V := by
    rw [←eq]
    exact (pow_le_pow_left₀ (by linarith only [ln,large]) (by linarith only [initial] : n/2+4*l≤S+4*l) 2).trans cone
  let d:=max 0 (c-C)
  have dp : 0≤d:=le_max_left _ _
  have eqP : P=k^2/4+4*(l^2-1/4) := by dsimp only [P];ring
  have kl : k^2≤n^2 := by dsimp only [k];nlinarith only [large]
  have cube:=pow_le_pow_left₀ (by linarith only [ln,large] : 0≤l) lu 2
  have Pu : P≤5*n^2 := by dsimp only [P];nlinarith only [kl,cube]
  have pn : 0≤P := by dsimp only [P];nlinarith only [kd,sq_nonneg l]
  have get : c*l^2/2*(D+32*τ)≤d*P+c*(n+1+40*l^2)*τ := by
    nlinarith only [cash,mul_le_mul_of_nonneg_left reserve cp.le,
      mul_le_mul_of_nonneg_right (le_max_right 0 (c-C)) pn,congrArg (fun z:ℝ=>c*z) eqP]
  have lo : n^2/32≤l^2/2 := by nlinarith only [pow_le_pow_left₀ (by positivity : 0≤n/4) ln 2]
  have tax : n+1+40*l^2≤42*l^2 := by
    nlinarith only [lo,sq_nonneg (n-100),large]
  have a:=mul_le_mul_of_nonneg_right cl (mul_nonneg (sq_nonneg l) dn)
  have pay:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tax tn) cp.le
  have extra:=mul_le_mul_of_nonneg_right cu (mul_nonneg (sq_nonneg l) tn)
  have pL : P≤80*l^2 := by linarith only [Pu,lo]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (by linarith only [ln,large] : 0<l))).mp
  nlinarith only [get,a,pay,extra,mul_le_mul_of_nonneg_left pL dp,mul_nonneg (sq_nonneg l) tn,mul_nonneg (sq_nonneg l) dp]

end LongTails.Proofs.SeparableLogisticFifthSupport
