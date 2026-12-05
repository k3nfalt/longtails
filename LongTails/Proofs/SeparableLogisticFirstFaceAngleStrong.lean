import LongTails.Proofs.SeparableLogisticFirstFaceRadial

namespace LogisticUniformFaceAngleStrong

lemma scale {n c : ℝ} (large : 14≤n) (cg : 3≤c) (cu : c≤16/5)
    (price : n*(c-(2+n^2/((n-2)^2-2)))≤1/100) :
    let a:=Real.sqrt (max (83/100) (1-403/(100*n)))
    let A:=1/(c-2)
    91/100≤a ∧ a≤1 ∧ n*(1-a^2)≤403/100 ∧
    a^2+1/(100*n)≤A ∧ A≤1 ∧ c*A=2*A+1 := by
  intro a A
  have np : 0<n := by linarith
  have cp : 0<c-2 := by linarith
  have ap : 0<A := by dsimp [A];positivity
  have ident : (c-2)*A=1 := by dsimp [A];field_simp
  have au : A≤1 := (div_le_one cp).mpr (by linarith)
  have al : 5/6≤A := (le_div_iff₀ cp).mpr (by linarith)
  have kd : 0<(n-2)^2-2 := by nlinarith [sq_nonneg (n-14)]
  let u:=((n-2)^2-2)/n^2
  have up : 0<u := by dsimp [u];positivity
  have uu : u≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
  have u0 : u*n^2=(n-2)^2-2 := div_mul_cancel₀ _ (by positivity)
  have pin : n*(c-(2+1/u))≤1/100 := by simpa [u,one_div_div] using price
  have inv : (c-2-1/u)*(u*A)=u-A := by
    calc
      _=u*((c-2)*A)-((1/u)*u)*A := by ring
      _=_ := by rw [ident,one_div_mul_cancel up.ne'];ring
  have diff : n*(u-A)≤1/100 := by
    have m:=mul_le_mul_of_nonneg_right pin (mul_nonneg up.le ap.le)
    have ua : u*A≤1 := by simpa only [mul_one,one_mul,mul_comm] using mul_le_mul au uu up.le zero_le_one
    rw [←inv]
    nlinarith only [m,ua]
  have nv : n*A≥n-401/100 := by
    have proj : n-4≤n*u := (mul_le_mul_iff_right₀ np).mp (by nlinarith only [u0])
    linarith only [proj,diff]
  have ma : 0≤max (83/100:ℝ) (1-403/(100*n)) := (by norm_num : (0:ℝ)≤83/100).trans (le_max_left _ _)
  have sq : a^2=max (83/100:ℝ) (1-403/(100*n)) := Real.sq_sqrt ma
  have sm : a^2≤1 := sq ▸ max_le (by norm_num) (by linarith only [one_div_pos.mpr (show 0<100*n by positivity),div_pos (by norm_num : (0:ℝ)<403) (show 0<100*n by positivity)])
  have big : 83/100≤a^2:=sq ▸ le_max_left _ _
  have cost : n*(1-a^2)≤403/100 := by
    have lo : 1-403/(100*n)≤a^2 := sq ▸ le_max_right _ _
    have tmp:=mul_le_mul_of_nonneg_left lo np.le
    have id : n*(403/(100*n))=403/100:=by field_simp
    nlinarith only [tmp,id]
  refine ⟨?_,?_,cost,?_,au,by linarith only [ident]⟩
  · have nn:=Real.sqrt_nonneg (max (83/100:ℝ) (1-403/(100*n)))
    change 0≤a at nn
    by_contra! no
    nlinarith only [mul_self_lt_mul_self nn no,big]
  · by_contra! no
    nlinarith only [mul_self_lt_mul_self zero_le_one no,sm]
  · rw [sq]
    apply (mul_le_mul_iff_right₀ np).mp
    have id : (1/(100*n))*n=1/100 := by field_simp
    have id' : (403/(100*n))*n=403/100 := by field_simp
    rcases le_total (83/100:ℝ) (1-403/(100*n)) with h|h
    · rw [max_eq_right h];nlinarith only [nv,id,id']
    · rw [max_eq_left h]
      nlinarith only [id,mul_le_mul_of_nonneg_right al np.le,large]

lemma radial {a A c n S W z κ : ℝ} (np : 0<n) (hp : n/2≤S) (cp : 0<c)
    (_a0 : 0≤a) (a1 : 0<A) (a2 : A≤1) (id : c*A=2*A+1)
    (cost : a^2+1/(100*n)≤A) (kp : 0≤κ) (small : n*κ≤1/1000) (wp : 0≤W)
    (hi : z≤2+2*κ)
    (cone : (S+2*(A*S))^2≤c*(W^2+(A*S)^2*z+2*(A*S)/512)) :
    a*S≤W := by
  have sp : 0<S := by linarith
  have id2 : c*A^2=2*A^2+A := by linear_combination A*id
  have eq : (S+2*(A*S))^2-c*(A*S)^2*2=c*A*S^2 := by
    linear_combination -2*S^2*id2-S^2*id
  have az := mul_le_mul_of_nonneg_left hi (sq_nonneg (A*S))
  have cneg : c*(A*S)^2*(2+2*κ)+c*W^2+c*2*(A*S)/512≥(S+2*(A*S))^2 := by
    nlinarith only [cone,mul_le_mul_of_nonneg_left az cp.le]
  have ww : A*S^2≤W^2+2*κ*(A*S)^2+2*(A*S)/512 := (mul_le_mul_iff_right₀ cp).mp (by
    nlinarith only [cneg,eq])
  have A0 := mul_le_mul_of_nonneg_right a2 sp.le
  have cap:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg a1.le sp.le) (by simpa using A0 : A*S≤S) 2) kp
  have bill := mul_le_mul_of_nonneg_right ww np.le
  have sc := mul_le_mul_of_nonneg_right cost (mul_nonneg np.le (sq_nonneg S))
  have uu : (1/(100*n))*n=1/100 := by field_simp
  have lim:=mul_le_mul_of_nonneg_right small (sq_nonneg S)
  have v:=mul_le_mul_of_nonneg_right (show n≤2*S by linarith) sp.le
  have hot:=mul_le_mul_of_nonneg_right cap np.le
  have hsc:=congrArg (fun x:ℝ=>x*S^2) uu
  have red := mul_le_mul_of_nonneg_right (by simpa using A0 : A*S≤S) np.le
  have fin : (a*S)^2≤W^2 := (mul_le_mul_iff_right₀ np).mp (by
    nlinarith only [bill,sc,hsc,lim,v,hot,red,sq_nonneg S])
  by_contra! no
  nlinarith only [mul_self_lt_mul_self wp no,fin]

end LogisticUniformFaceAngleStrong
