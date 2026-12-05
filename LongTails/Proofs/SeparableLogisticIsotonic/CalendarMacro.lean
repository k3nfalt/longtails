import LongTails.Proofs.SeparableLogisticIsotonic.CalendarScale
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarProduct
noncomputable section
open LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma bounds (a:E) (b:F): ‖b‖≤‖combine a b‖ ∧ ‖combine a b‖≤‖a‖+‖b‖:=by
  have sq: ‖combine a b‖^2=‖a‖^2+‖b‖^2:=by rw [←real_inner_self_eq_norm_sq,dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  constructor <;> nlinarith only [sq,norm_nonneg a,norm_nonneg b,norm_nonneg (combine a b),sq_nonneg ‖a‖,mul_nonneg (norm_nonneg a) (norm_nonneg b)]

lemma distances (U D:E) (b:F) {p s:ℝ} (pp:0<p) (qp:0<mass U D p s) :
    p*‖b‖ ≤ mass U D p s*‖macroRow U D b p s‖ ∧
    mass U D p s*‖macroRow U D b p s‖ ≤ |s| *‖U‖+‖D‖+p*‖b‖:=by
  have q:mass U D p s*‖macroRow U D b p s‖=‖combine (s • U-D) (p • b)‖:=by
    rw [macroRow,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr qp),←mul_assoc,mul_inv_cancel₀ qp.ne',one_mul]
  rw [q]
  have bound:=bounds (s • U-D) (p • b)
  have tri:=norm_sub_le (s • U) D
  rw [norm_smul,Real.norm_eq_abs] at tri
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pp] at bound
  exact ⟨bound.1,by linarith only [tri,bound.2]⟩

lemma radius (U D:E) (b:F) {p s r l u:ℝ} (pp:0<p) (qp:0<mass U D p s)
    (r1:1≤r) (lo:l≤‖b‖) (hi:‖b‖≤u) (u1:u≤1)
    (lower:p≤2*mass U D p s) (upper:mass U D p s≤2*p)
    (rate:r*(p-mass U D p s)≤p/4) (reset:r*(|s| *‖U‖+‖D‖)≤p/4) :
    l/2≤‖macroRow U D b p s‖ ∧ ‖macroRow U D b p s‖≤u+1/r:=by
  let q:=mass U D p s
  let f:=‖macroRow U D b p s‖
  have ds:=distances U D b pp qp
  change p*‖b‖≤q*f ∧ q*f≤_ at ds
  change p≤2*q at lower
  change q≤2*p at upper
  change r*(p-q)≤p/4 at rate
  change l/2≤f ∧ f≤u+1/r
  have rp:=zero_lt_one.trans_le r1
  have un:0≤u:=(norm_nonneg _).trans hi
  have cash: r*(u*(p-q))≤p/4:=by
    by_cases h:0≤p-q
    · calc
        _ ≤ r*(p-q):=by nlinarith only [mul_le_mul_of_nonneg_right u1 (mul_nonneg rp.le h)]
        _ ≤ p/4:=rate
    · have neg:=mul_nonpos_of_nonneg_of_nonpos (mul_nonneg rp.le un) (le_of_lt (lt_of_not_ge h))
      nlinarith only [neg,pp.le]
  constructor
  · apply le_of_mul_le_mul_left (a:=p) _ pp
    nlinarith only [ds.1,mul_le_mul_of_nonneg_left lo pp.le,mul_le_mul_of_nonneg_right upper (show 0≤f from norm_nonneg _)]
  · apply le_of_mul_le_mul_left (a:=r*q) _ (mul_pos rp qp)
    have eq:r*q*(1/r)=q:=by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left ds.2 rp.le,reset,cash,lower,mul_le_mul_of_nonneg_left hi (mul_pos rp pp).le,eq,
      show r*q*(u+1/r)=r*q*u+r*q*(1/r) by ring]

lemma threshold_lower (U D:E) {p s K S:ℝ} (pp:0<p) (qp:0<mass U D p s) (pf:p≤2*mass U D p s)
    (d:‖D‖≤S) (sp:S≤p) (sep:0≤⟪D,U⟫) (sn:0≤s) {β:ℝ} (b:-K≤β) (kn:0≤K) :
    -(2*S+2*K)≤cut U D p s β:=by
  have S0:0≤S:=(norm_nonneg _).trans d
  have sq:‖D‖^2≤p*S:=by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg D) d 2,mul_le_mul_of_nonneg_right sp S0]
  rw [cut,le_div_iff₀ qp,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  nlinarith only [sq,mul_nonneg sn sep,mul_le_mul_of_nonneg_right pf (add_nonneg S0 kn),mul_le_mul_of_nonneg_left b pp.le]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarProduct
