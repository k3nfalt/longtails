import LongTails.Proofs.SeparableLogisticNestedRadial

namespace LongTails.Proofs.SeparableLogisticGroupThreshold

lemma scale {k n : ℝ} (kp : 2≤k) (large : 2^30*k^4≤n) :
    let Q:=(n-k)^2-k
    let l:=Q/(2*n)
    let C:=k+n^2/Q
    0<Q ∧ n/4≤l ∧ n+1≤l^2 ∧ n*(C-(k+1))≤2*k+1/128 := by
  intro Q l C
  have kn : 0≤k := by linarith only [kp]
  have k2 : k≤k^2 := by nlinarith only [mul_le_mul_of_nonneg_right kp kn]
  have k4 : k^2≤k^4 := by nlinarith only [sq_nonneg (k^2-1),k2,kp]
  have wide : 8192*k^2≤n := by nlinarith only [large,k4,sq_nonneg k]
  have nk : 16*k≤n := by nlinarith only [wide,k2,kn]
  have np : 0<n := by linarith only [nk,kp]
  have mid : n^2/2≤Q := by
    dsimp only [Q]
    nlinarith only [mul_le_mul_of_nonneg_right nk np.le,k2]
  have qp : 0<Q := by nlinarith only [mid,sq_pos_of_pos np]
  have lp : n/4≤l := (le_div_iff₀ (by positivity)).mpr (by linarith only [mid])
  have l2:=pow_le_pow_left₀ (by positivity : 0≤n/4) lp 2
  refine ⟨qp,lp,?_,?_⟩
  · nlinarith only [l2,nk,kp,sq_nonneg (n-16)]
  · apply (mul_le_mul_iff_left₀ qp).mp
    have id : (k+n^2/Q-(k+1))*Q=n^2-Q := by field_simp;ring
    change n*(k+n^2/Q-(k+1))*Q≤_
    rw [mul_assoc,id]
    dsimp only [Q] at mid ⊢
    nlinarith only [mid,mul_le_mul_of_nonneg_right wide np.le,mul_le_mul_of_nonneg_right k2 np.le,
      mul_le_mul_of_nonneg_right k2 kn]

lemma deficit {k n g c W V e κ : ℝ} (kp : 2≤k) (large : 2^30*k^4≤n)
    (gp : 0<g) (normalized : c*g^2=1) (low : (k+1)*g≤V)
    (wn : 0≤W) (wu : W≤1) (en : 0≤e) (kn : 0≤κ)
    (heat : n*(k*e+2*κ)≤1/128)
    (near : c≤k+n^2/((n-k)^2-k)+1/(128*n)) :
    let D:=W^2+k+k*e+2*κ-V^2
    let b:=1/(1000*k)
    0≤D → n*(1-W^2)≤2*k+1/16 ∧ 6*D+2*(e+κ)≤b^2 := by
  intro D b dn
  obtain ⟨_,_,_,shift⟩:=scale kp large
  let C:=k+n^2/((n-k)^2-k)
  change n*(C-(k+1))≤2*k+1/128 at shift
  change c≤C+1/(128*n) at near
  have kpos : 0<k := by linarith only [kp]
  have np : 0<n := (show 0<2^30*k^4 by positivity).trans_le large
  have cp : 0<c := pos_of_mul_pos_left (by linarith only [normalized] : 0<c*g^2) (sq_nonneg g)
  have room : n*(c-(k+1))≤2*k+1/64 := by
    have z:=mul_le_mul_of_nonneg_left near np.le
    have eq : n*(1/(128*n))=1/128 := by field_simp
    nlinarith only [shift,z,eq]
  have vk:=pow_le_pow_left₀ (mul_nonneg (by linarith only [kp]) gp.le) low 2
  have rad : (k+1)-V^2≤c-(k+1) := by
    apply (mul_le_mul_iff_right₀ cp).mp
    have price:=mul_le_mul_of_nonneg_left vk cp.le
    rw [mul_pow,←mul_left_comm,normalized,mul_one] at price
    nlinarith only [price,sq_nonneg (c-(k+1))]
  have bound : n*(D+(1-W^2))≤2*k+1/32 := by
    dsimp only [D]
    nlinarith only [room,heat,mul_le_mul_of_nonneg_left rad np.le]
  have loss : 0≤1-W^2 := by nlinarith only [pow_le_pow_left₀ wn wu 2]
  have therm : n*(e+κ)≤1/128 := by
    have q:=mul_le_mul_of_nonneg_right kp en
    have hh : e+κ≤k*e+2*κ := by linarith only [q,en,kn]
    linarith only [heat,mul_le_mul_of_nonneg_left hh np.le]
  have pl : n*(6*D+2*(e+κ))≤13*k := by
    nlinarith only [bound,mul_nonneg np.le loss,therm,kp]
  have b2 : (1000*k)^2*b^2=1 := by dsimp only [b];field_simp
  refine ⟨by nlinarith only [bound,mul_nonneg np.le dn],?_⟩
  apply (mul_le_mul_iff_right₀ np).mp
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (show 0<1000*k by positivity))).mp
  have k3 : k^3≤k^4 := by nlinarith only [mul_le_mul_of_nonneg_right kp (pow_nonneg kpos.le 3),pow_nonneg kpos.le 3]
  nlinarith only [mul_le_mul_of_nonneg_left pl (sq_nonneg (1000*k)),large,k3,congrArg (fun z:ℝ=>n*z) b2,pow_nonneg kpos.le 3]

end LongTails.Proofs.SeparableLogisticGroupThreshold
