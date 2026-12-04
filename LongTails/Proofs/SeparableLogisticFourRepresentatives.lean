import LongTails.Proofs.SeparableLogisticFirstFaceTail

namespace LongTails.Proofs.SeparableLogisticFourRepresentatives

open scoped RealInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma fourth {n:ℕ} (hn:n=4) {i j z:Fin n} (ij:i≠j) (iz:i≠z) (jz:j≠z) :
    ∃ k:Fin n,k≠i ∧ k≠j ∧ k≠z ∧ ∀ h:Fin n,h=i ∨ h=j ∨ h=k ∨ h=z := by
  classical
  let A:=(Finset.univ.erase i).erase j
  have mem : z∈A := Finset.mem_erase.mpr ⟨jz.symm,Finset.mem_erase.mpr ⟨iz.symm,Finset.mem_univ _⟩⟩
  have size:=(SeparableLogisticFirstFaceTail.separate.{0} ij).2.1
  change A.card+2=n at size
  have left:=Finset.card_erase_add_one mem
  obtain ⟨k,eq⟩:=Finset.card_eq_one.mp (show (A.erase z).card=1 by omega)
  have pass : k∈A.erase z := eq ▸ Finset.mem_singleton_self _
  have ⟨kz,rest⟩:=Finset.mem_erase.mp pass
  have ⟨kj,rest'⟩:=Finset.mem_erase.mp rest
  refine ⟨k,(Finset.mem_erase.mp rest').1,kj,kz,fun h=>?_⟩
  by_cases hi:h=i
  · exact Or.inl hi
  by_cases hj:h=j
  · exact Or.inr (Or.inl hj)
  by_cases hz:h=z
  · exact Or.inr (Or.inr (Or.inr hz))
  have hm:h∈A.erase z:=Finset.mem_erase.mpr ⟨hz,Finset.mem_erase.mpr ⟨hj,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩⟩
  exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp (eq ▸ hm))))

lemma sum {n:ℕ} {i j k z:Fin n} (ij:i≠j) (iz:i≠z) (jz:j≠z) (ki:k≠i) (kj:k≠j) (kz:k≠z)
    (all:∀ h:Fin n,h=i ∨ h=j ∨ h=k ∨ h=z) {G:Type*} [AddCommMonoid G] (f:Fin n → G) :
    (∑ h,f h)=f i+f j+f k+f z := by
  have eq : (Finset.univ:Finset (Fin n))={i,j,k,z} := by ext h;simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff];exact all h
  rw [eq];simp [ij,iz,jz,ki.symm,kj.symm,kz,add_assoc]

lemma pure (x y k z v:E) {a b l o D e:ℝ} (xn:‖x‖≤1) (yn:‖y‖≤1) (kn:‖k‖≤1) (zn:‖z‖≤1) (vn:‖v‖≤1)
    (an:0≤a) (bn:0≤b) (ln:0≤l) (on:0≤o) (prob:a+b+l+o=1) (vz:v=a • x+b • y+l • k+o • z)
    (en:0≤e) (dn:0≤D) (small:D+e≤1/100) (leak:o≤e) (deg:1-‖v‖^2≤D)
    (vx:⟪v,x⟫≤e) (vy:⟪v,y⟫≤e+D/2) :
    1/2≤l ∧ ‖v-k‖≤4*D+2*e := by
  have ip : ‖v‖^2=a*⟪v,x⟫+b*⟪v,y⟫+l*⟪v,k⟫+o*⟪v,z⟫ := by
    rw [←real_inner_self_eq_norm_sq];conv_lhs => rhs;rw [vz]
    simp only [inner_add_right,real_inner_smul_right]
  have one (t:E) (lim:‖t‖≤1) : ⟪v,t⟫≤1 := (real_inner_le_norm _ _).trans (by nlinarith only [mul_le_mul vn lim (norm_nonneg t) (by norm_num : (0:ℝ)≤1)])
  have ab : a+b≤2*D := by
    have xx:=mul_le_mul_of_nonneg_left (show ⟪v,x⟫≤1/2 by linarith only [vx,small,dn]) an
    have yy:=mul_le_mul_of_nonneg_left (show ⟪v,y⟫≤1/2 by linarith only [vy,small,dn]) bn
    nlinarith only [ip,prob,xx,yy,deg,mul_le_mul_of_nonneg_left (one k kn) ln,mul_le_mul_of_nonneg_left (one z zn) on]
  refine ⟨by linarith only [ab,prob,leak,small,en],?_⟩
  have eq:v-k=a • (x-k)+b • (y-k)+o • (z-k) := by
    rw [vz,smul_sub,smul_sub,smul_sub,show l=1-(a+b+o) by linarith only [prob],sub_smul,one_smul,add_smul,add_smul];abel
  have cost (t:E) (a:ℝ) (ta:0≤a) (tu:‖t‖≤1) : ‖a • (t-k)‖≤2*a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ta]
    nlinarith only [mul_le_mul_of_nonneg_left ((norm_sub_le t k).trans (by linarith only [tu,kn] : ‖t‖+‖k‖≤2)) ta]
  rw [eq]
  nlinarith only [norm_add_le (a • (x-k)) (b • (y-k)),norm_add_le (a • (x-k)+b • (y-k)) (o • (z-k)),
    cost x a an xn,cost y b bn yn,cost z o on zn,ab,leak]

lemma transfer (v k x:E) {D e:ℝ} (en:0≤e) (xn:‖x‖≤1)
    (deg:1-‖v‖^2≤D) (small:D+e≤1/100) (close:‖v-k‖≤4*D+2*e) (low:-D≤⟪v,x⟫) :
    1/2≤‖k‖^2 ∧ -(5*D+2*e)≤⟪k,x⟫ := by
  have diff:=real_inner_le_norm (v-k) x
  rw [inner_sub_left] at diff
  have err:=(mul_le_mul_of_nonneg_left xn (norm_nonneg (v-k)))
  have nd : ‖v‖≤‖k‖+‖v-k‖ := by
    calc
      ‖v‖ = ‖(v-k)+k‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le (v-k) k).trans_eq (add_comm ..)
  have cap : 9/10≤‖v‖ := by
    by_contra! bad
    nlinarith only [mul_self_lt_mul_self (norm_nonneg _) bad,deg,small,en]
  have kl : 4/5≤‖k‖ := by linarith only [nd,cap,close,small,en]
  exact ⟨by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤4/5) kl 2],by nlinarith only [err,diff,close,low]⟩

end LongTails.Proofs.SeparableLogisticFourRepresentatives
