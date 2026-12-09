import LongTails.Proofs.GaussNewton.UpperCurve
import LongTails.Proofs.GaussNewtonDualRates

open Set
open LongTails.Proofs GaussNewtonWeakConvexity GaussNewtonThreeSquaresPL

namespace GaussNewton.Upper

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def HasComparisons (F : E → Y) (x : E) (gap K : ℝ) : Prop :=
  ∀ δ, 0 < δ → δ ≤ gap → ∃ z, ‖F z‖ = ‖F x‖ - δ ∧ ‖z - x‖ ^ 2 ≤ K * δ ^ 2

theorem solvable_comparisons (F : E → Y) (J : E → E →L[ℝ] Y) (x : E) {μ : ℝ}
    (hF : ∀ y, HasFDerivAt F (J y) y) (hμ : 0 < μ)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ * ‖F y‖ ^ 2 ≤ ‖(J y).adjoint (F y)‖ ^ 2) :
    HasComparisons F x ‖F x‖ (1 / μ) := by
  intro δ hd hf
  obtain ⟨z, hz, hdist⟩ := descent_curve F J x hF hμ (c := 0) le_rfl
    (sub_nonneg.mpr hf) (sub_lt_self _ hd) (by simpa using hPL)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (sub_nonneg.mpr hf), sub_sub_cancel] at hdist
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdist
  rw [div_pow, Real.sq_sqrt hμ.le] at h
  exact ⟨z, hz, by simpa [div_eq_mul_inv, mul_comm] using h⟩

private theorem floor_sqrt_difference {f c δ : ℝ} (hc : 0 ≤ c) (hf : c < f)
    (hd : 0 < δ) (hdf : δ ≤ f-c) :
    (Real.sqrt (f^2-c^2) - Real.sqrt ((f-δ)^2-c^2))^2 ≤ 4*f/(f-c)*δ^2 := by
  let u := Real.sqrt (f^2-c^2)
  let v := Real.sqrt ((f-δ)^2-c^2)
  have hu2 : u^2 = f^2-c^2 := Real.sq_sqrt (by nlinarith)
  have hv2 : v^2 = (f-δ)^2-c^2 := Real.sq_sqrt (by nlinarith)
  have hu : 0 < u := Real.sqrt_pos.mpr (by nlinarith)
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hvu : v ≤ u := by nlinarith [mul_nonneg hd.le (show 0 ≤ 2*f-δ by linarith)]
  have hmul : (u-v)*u ≤ 2*f*δ := by nlinarith [mul_nonneg (sub_nonneg.mpr hvu) hv, sq_nonneg δ]
  have hfp := hc.trans_lt hf
  have hs := (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr hvu) hu.le) (by positivity)).mpr hmul
  rw [mul_pow] at hs
  have hscaled := mul_le_mul_of_nonneg_left (show f*(f-c) ≤ u^2 by
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hf.le)]) (sq_nonneg (u-v))
  change (u-v)^2 ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hf)]
  apply (mul_le_mul_iff_right₀ (hc.trans_lt hf)).mp
  nlinarith

theorem floor_comparisons (F : E → Y) (J : E → E →L[ℝ] Y) (x : E) {μ c : ℝ}
    (hF : ∀ y, HasFDerivAt F (J y) y) (hμ : 0 < μ) (hc : 0 ≤ c) (hf : c < ‖F x‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ * (‖F y‖^2-c^2) ≤ ‖(J y).adjoint (F y)‖^2) :
    HasComparisons F x (‖F x‖ - c) (4 * ‖F x‖ / (μ * (‖F x‖ - c))) := by
  intro δ hd hδ
  obtain ⟨z, hz, hr⟩ := descent_curve F J x hF hμ hc (by linarith : c ≤ ‖F x‖-δ)
    (sub_lt_self _ hd) hPL
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hr)).mpr hr
  rw [div_pow, Real.sq_sqrt hμ.le] at hsq
  refine ⟨z, hz, hsq.trans ?_⟩
  calc
    _ ≤ (4*‖F x‖/(‖F x‖-c)*δ^2)/μ := div_le_div_of_nonneg_right
      (floor_sqrt_difference hc hf hd hδ) hμ.le
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

variable (F : E → Y) (J : E → E →L[ℝ] Y) {L : ℝ}
  (hL : 0 < L) (hF : ∀ y, HasFDerivAt F (J y) y)
  (hJ : ∀ y z, ‖J y - J z‖ ≤ L * ‖y-z‖)

include hL hF hJ in
omit [FiniteDimensional ℝ E] [CompleteSpace Y] in

theorem norm_trial (x h : E) (hh : IsMinOn (normModel F J L x) univ h) {gap K δ : ℝ}
    (hc : HasComparisons F x gap K) (hd : 0 < δ) (hδ : δ ≤ gap) {v : ℝ}
    (hv : v ≤ normModel F J L x h) :
    v ≤ ‖F x‖ - δ + L*K*δ^2 := by
  obtain ⟨z, hz, hr⟩ := hc δ hd hδ
  have h1 := hv
  have h2 : normModel F J L x h ≤ normModel F J L x (z-x) := hh (mem_univ _)
  have h3 := reverse_model_bound F J hL.le hF hJ x z
  rw [hz] at h3
  dsimp [normModel] at h2 h1
  linarith [mul_le_mul_of_nonneg_left hr hL.le]

include hL hF hJ in
omit [FiniteDimensional ℝ E] [CompleteSpace Y] in

theorem three_trial (x h : E) (hf : 0 < ‖F x‖)
    (hh : IsMinOn (squaredModel F J (L*‖F x‖) x) univ h) {gap K δ : ℝ}
    (hc : HasComparisons F x gap K) (hK : 0 ≤ K) (hd : 0 < δ) (hδ : δ ≤ gap)
    (hsmall : L*K*δ ≤ 2) {v : ℝ} (hv : v ≤ upperModel F J (L*‖F x‖) x h) :
    v ≤ ‖F x‖ - δ + (L*K + 1/(2*‖F x‖))*δ^2 := by
  obtain ⟨z, hz, hr⟩ := hc δ hd hδ
  let f := ‖F x‖
  let s := δ - L*K/2*δ^2
  have hs : 0 ≤ s := by dsimp [s]; nlinarith [mul_le_mul_of_nonneg_right hsmall hd.le]
  have hsd : s ≤ δ := by dsimp [s]; nlinarith [mul_nonneg (mul_nonneg hL.le hK) (sq_nonneg δ)]
  have hlin := reverse_model_bound F J hL.le hF hJ x z
  rw [hz] at hlin
  have hm := mul_le_mul_of_nonneg_left hr hL.le
  have hlin' : ‖F x + J x (z-x)‖ ≤ f - s := by dsimp [f,s]; linarith
  have hlin2 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hlin')).mpr hlin'
  have hb := hv.trans
    (upperModel_minimal F J x h (z-x) hf hh)
  unfold upperModel squaredModel at hb
  have hden : 0 < 2*f := by dsimp [f]; positivity
  have hb' := (le_div_iff₀ hden).mp hb
  have hs2 := (sq_le_sq₀ hs hd.le).mpr hsd
  have hE : 2*f*s = 2*f*δ - f*(L*K*δ^2) := by dsimp [s]; ring
  have hD : (1/(2*f))*(2*f)=1 := by field_simp [show f ≠ 0 from hf.ne']
  apply (mul_le_mul_iff_left₀ hden).mp
  change v*(2*f) ≤ (f-δ+(L*K+1/(2*f))*δ^2)*(2*f)
  change v*(2*f) ≤ f^2 + (‖F x+J x (z-x)‖^2 + L*f*‖z-x‖^2) at hb'
  nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ f from hf.le), congrArg (· * δ^2) hD]

private theorem optimize_norm {v f a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (h : ∀ u, 0 < u → u ≤ d → v ≤ f-u+a*u^2) :
    (1/(2*a) ≤ d → v ≤ f-1/(4*a)) ∧ v ≤ f-d+a*d^2 := by
  refine ⟨fun hlarge ↦ ?_, h d hd le_rfl⟩
  apply (h _ (by positivity) hlarge).trans_eq
  field_simp
  ring

include hL hF hJ in

theorem solvable_norm_model (x h : E) {μ : ℝ} (hμ : 0 < μ) (hf : 0 < ‖F x‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2)
    (hh : IsMinOn (normModel F J L x) univ h) {v : ℝ} (hv : v ≤ normModel F J L x h) :
    (μ/(2*L) ≤ ‖F x‖ → v ≤ ‖F x‖ - μ/(4*L)) ∧ v ≤ L/μ*‖F x‖^2 := by
  have hc := solvable_comparisons F J x hF hμ hPL
  have hb := optimize_norm (mul_pos hL (one_div_pos.mpr hμ)) hf
    (fun u hu hud ↦ norm_trial F J hL hF hJ x h hh hc hu hud hv)
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hb

include hL hF hJ in

theorem solvable_norm (x h : E) {μ : ℝ} (hμ : 0 < μ) (hf : 0 < ‖F x‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2)
    (hh : IsMinOn (normModel F J L x) univ h) :
    (μ/(2*L) ≤ ‖F x‖ → ‖F (x+h)‖ ≤ ‖F x‖ - μ/(4*L)) ∧ ‖F (x+h)‖ ≤ L/μ*‖F x‖^2 :=
  solvable_norm_model F J hL hF hJ x h hμ hf hPL hh
    (normModel_majorization F J hL.le le_rfl hF hJ x h)

include hL hF hJ in
omit [FiniteDimensional ℝ E] [CompleteSpace Y] in

theorem three_progress (x h : E) {gap K : ℝ} (hgap : 0 < gap) (hgf : gap ≤ ‖F x‖)
    (hK : 0 ≤ K) (hc : HasComparisons F x gap K)
    (hh : IsMinOn (squaredModel F J (L*‖F x‖) x) univ h) {v : ℝ} (hv : v ≤ upperModel F J (L*‖F x‖) x h) :
    gap/(2*(2*L*K*gap+1)) ≤ ‖F x‖ - v := by
  let u := gap/(2*L*K*gap+1)
  have hden : 0 < 2*L*K*gap+1 := by positivity
  have hu : 0 < u := div_pos hgap hden
  have he : u*(2*L*K*gap+1) = gap := div_mul_cancel₀ _ hden.ne'
  have hsmall : L*K*u ≤ 1/2 := by
    apply (mul_le_mul_iff_left₀ hgap).mp
    nlinarith
  have hud : u ≤ gap := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hL.le hK) hgap.le) hu.le]
  have hf := hgap.trans_le hgf
  have htrial := three_trial F J hL hF hJ x h hf hh hc hK hu hud (by linarith) hv
  have hrec : 1/(2*‖F x‖) ≤ 1/(2*gap) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hd2 : (1/(2*gap)) * (2*gap)=1 := by field_simp
  have he2 : (L*K + 1/(2*gap))*u = 1/2 := by
    apply (mul_right_cancel₀ (ne_of_gt hgap))
    nlinarith [congrArg (· * u) hd2]
  have hh2 := mul_le_mul_of_nonneg_right hrec (sq_nonneg u)
  have hkeep := congrArg (· * u) he2
  have hx : gap/(2*(2*L*K*gap+1)) = u/2 := by dsimp [u]; rw [div_div, mul_comm (2*L*K*gap+1) 2]
  rw [hx]
  nlinarith

include hL hF hJ in

theorem solvable_three_global (x h : E) {μ : ℝ} (hμ : 0 < μ) (hf : 0 < ‖F x‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2)
    (hh : IsMinOn (squaredModel F J (L*‖F x‖) x) univ h) :
    μ*‖F x‖/(2*(2*L*‖F x‖+μ)) ≤ ‖F x‖ - ‖F (x+h)‖ := by
  apply le_of_eq_of_le _ (three_progress F J hL hF hJ x h hf le_rfl (by positivity)
    (solvable_comparisons F J x hF hμ hPL) hh
    (upperModel_majorization F J hL.le hF hJ x h hf le_rfl))
  field_simp

include hL hF hJ in

theorem floor_model_steps (x hn ht : E) {c μ : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) (hf : c < ‖F x‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ*(‖F y‖^2-c^2) ≤ ‖(J y).adjoint (F y)‖^2)
    (hnm : IsMinOn (normModel F J L x) univ hn)
    (htm : IsMinOn (squaredModel F J (L*‖F x‖) x) univ ht) {vn vt : ℝ}
    (hvn : vn ≤ normModel F J L x hn) (hvt : vt ≤ upperModel F J (L*‖F x‖) x ht) :
    vn-c ≤ max (1/2) (1-μ/(16*L*‖F x‖)) * (‖F x‖-c) ∧
    vt-c ≤ (1-μ/(16*L*‖F x‖+2*μ)) * (‖F x‖-c) := by
  let f := ‖F x‖
  let d := f-c
  let K := 4*f/(μ*d)
  have hfp : 0 < f := hc.trans_lt hf
  have hd : 0 < d := sub_pos.mpr hf
  have hK : 0 < K := by dsimp [K]; positivity
  have hcomp := floor_comparisons F J x hF hμ hc hf hPL
  have hnorm := optimize_norm (mul_pos hL hK) hd
    (fun u hu hud ↦ norm_trial F J hL hF hJ x hn hnm hcomp hu hud hvn)
  refine ⟨?_, ?_⟩
  · by_cases h : 1/(2*(L*K)) ≤ d
    · have hg := hnorm.1 h
      have he : 1/(4*(L*K)) = μ/(16*L*f)*d := by dsimp [K]; field_simp; norm_num
      rw [he] at hg
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
      change vn-c ≤ (1-μ/(16*L*f))*d
      change vn ≤ f - μ/(16*L*f)*d at hg
      dsimp [d] at *
      linarith
    · have hlt := (lt_div_iff₀ (by positivity : 0 < 2*(L*K))).mp (lt_of_not_ge h)
      have hs : L*K*d ≤ 1/2 := by linarith
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hd.le)
      have hb := hnorm.2
      change vn ≤ f-d+L*K*d^2 at hb
      nlinarith [mul_le_mul_of_nonneg_right hs hd.le, show f-d=c by dsimp [d]; ring]
  · have hg := three_progress F J hL hF hJ x ht hd (show d ≤ f by dsimp [d]; linarith)
      hK.le hcomp htm hvt
    have he : d/(2*(2*L*K*d+1)) = μ/(16*L*f+2*μ)*d := by
      dsimp [K]; field_simp; ring
    rw [he] at hg
    change μ/(16*L*f+2*μ)*d ≤ f - vt at hg
    change vt-c ≤ (1-μ/(16*L*f+2*μ))*d
    dsimp [d] at *
    linarith

include hL hF hJ in

theorem floor_steps (x hn ht : E) {c μ : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) (hf : c < ‖F x‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ*(‖F y‖^2-c^2) ≤ ‖(J y).adjoint (F y)‖^2)
    (hnm : IsMinOn (normModel F J L x) univ hn)
    (htm : IsMinOn (squaredModel F J (L*‖F x‖) x) univ ht) :
    ‖F (x+hn)‖-c ≤ max (1/2) (1-μ/(16*L*‖F x‖)) * (‖F x‖-c) ∧
    ‖F (x+ht)‖-c ≤ (1-μ/(16*L*‖F x‖+2*μ)) * (‖F x‖-c) :=
  floor_model_steps F J hL hF hJ x hn ht hμ hc hf hPL hnm htm
    (normModel_majorization F J hL.le le_rfl hF hJ x hn)
    (upperModel_majorization F J hL.le hF hJ x ht (hc.trans_lt hf) le_rfl)

include hL hF hJ in

theorem solvable_three_local_accepted (x h : E) {μ : ℝ} (hμ : 0 < μ) (hf : 0 < ‖F x‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2)
    {M : ℝ} (hM : 0 < M) (hML : M ≤ L)
    (hh : IsMinOn (squaredModel F J (M*‖F x‖) x) univ h)
    (haccept : ‖F (x+h)‖ ≤ ‖F x + J x h‖ + M/2*‖h‖^2) (hlocal : L*‖F x‖ ≤ μ) :
    ‖F (x+h)‖ ≤ 7/4 * ‖F x‖ * Real.sqrt (L*‖F x‖/μ) := by
  let f := ‖F x‖
  let q := L*f/μ
  have hfp : 0 < f := hf
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := (div_le_one hμ).mpr hlocal
  have hqid : q*μ = L*f := div_mul_cancel₀ _ hμ.ne'
  have he : L*(1/μ*f^2) = f*q := by dsimp [q]; ring
  obtain ⟨z, hz, hr⟩ := solvable_comparisons F J x hF hμ hPL f hf le_rfl
  have hz0 : ‖F z‖ = 0 := by simpa [f] using hz
  have hstep : L * ‖z-x‖^2 ≤ f*q := (mul_le_mul_of_nonneg_left hr hL.le).trans_eq he
  have hlin := reverse_model_bound F J hL.le hF hJ x z
  rw [hz0] at hlin
  have hzlin : ‖F x+J x (z-x)‖ ≤ f*q/2 := by linarith
  have hzlin2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hzlin
  have hpM : M*‖z-x‖^2 ≤ f*q := (mul_le_mul_of_nonneg_right hML (sq_nonneg _)).trans hstep
  have hval : squaredModel F J (M*f) x h ≤ squaredModel F J (M*f) x (z-x) := hh (mem_univ _)
  let a := ‖F x + J x h‖
  change a^2+M*f*‖h‖^2 ≤ ‖F x+J x (z-x)‖^2+M*f*‖z-x‖^2 at hval
  have hsum : a^2+M*f*‖h‖^2 ≤ 5/4*(f^2*q) := by
    nlinarith [mul_le_mul_of_nonneg_left hpM hfp.le,
      mul_nonneg (sq_nonneg f) (mul_nonneg hq (sub_nonneg.mpr hq1))]
  have hsp := Real.sqrt_nonneg q
  have hs := Real.sq_sqrt hq
  have ha : a ≤ 9/8*f*Real.sqrt q := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      a^2 ≤ 5/4*(f^2*q) := by linarith [mul_nonneg (mul_nonneg hM.le hfp.le) (sq_nonneg ‖h‖)]
      _ ≤ (9/8*f*Real.sqrt q)^2 := by
        rw [mul_pow, hs]; nlinarith [mul_nonneg (sq_nonneg f) hq]
  have hdist : M/2*‖h‖^2 ≤ 5/8*f*q := by
    apply (mul_le_mul_iff_right₀ hfp).mp
    nlinarith [sq_nonneg a]
  have hroot : q ≤ Real.sqrt q := by nlinarith [mul_nonneg hq (sub_nonneg.mpr hq1)]
  have hb := haccept
  change ‖F (x+h)‖ ≤ a+M/2*‖h‖^2 at hb
  change ‖F (x+h)‖ ≤ 7/4*f*Real.sqrt q
  linarith [mul_le_mul_of_nonneg_left hroot hfp.le]

include hL hF hJ in

theorem solvable_three_local (x h : E) {μ : ℝ} (hμ : 0 < μ) (hf : 0 < ‖F x‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ*‖F y‖^2 ≤ ‖(J y).adjoint (F y)‖^2)
    (hh : IsMinOn (squaredModel F J (L*‖F x‖) x) univ h) (hlocal : L*‖F x‖ ≤ μ) :
    ‖F (x+h)‖ ≤ 7/4 * ‖F x‖ * Real.sqrt (L*‖F x‖/μ) :=
  solvable_three_local_accepted F J hL hF hJ x h hμ hf hPL hL le_rfl hh
    (GaussNewtonMajorization.norm_majorization F J hL.le hF hJ x h) hlocal

include hL in

theorem nondegenerate_norm_model (x hn : E) {μ : ℝ} (hμ : 0 < μ) (hf : 0 < ‖F x‖)
    (hND : ∀ u : Y, Real.sqrt μ * ‖u‖ ≤ ‖(J x).adjoint u‖)
    (hnm : IsMinOn (normModel F J L x) univ hn) {value : ℝ} (hacc : value ≤ normModel F J L x hn) :
    (μ/L ≤ ‖F x‖ → value ≤ ‖F x‖ - μ/(2*L)) ∧ value ≤ L/(2*μ)*‖F x‖^2 := by
  let f := ‖F x‖
  have hs := Real.sqrt_pos.mpr hμ
  have hs2 := Real.sq_sqrt hμ.le
  obtain ⟨v,hv,hvn⟩ := GaussNewtonDualInverse.dual_preimage (J x) hs hND (-F x)
  rw [norm_neg] at hvn
  have hn2 := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hvn)).mpr hvn
  rw [div_pow, hs2] at hn2
  have htrial (u : ℝ) (hu : 0 < u) (hud : u ≤ f) :
      value ≤ f-u+(L/(2*μ))*u^2 := by
    let t := u/f
    have hfp : 0 < f := hf
    have htp : 0 ≤ t := div_nonneg hu.le hf.le
    have ht1 : t ≤ 1 := (div_le_one hfp).mpr hud
    have heq : F x + J x (t • v) = (1-t) • F x := by rw [map_smul, hv, sub_smul, one_smul, smul_neg]; abel
    have hm := hacc.trans
      (show normModel F J L x hn ≤ normModel F J L x (t • v) from hnm (mem_univ _))
    unfold normModel at hm
    rw [heq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg htp, mul_pow] at hm
    have hres : (1-t)*f = f-u := by dsimp [t]; field_simp
    have hf2 : t^2 * (f^2/μ) = u^2/μ := by dsimp [t]; field_simp
    have hp := mul_le_mul_of_nonneg_left hn2 (sq_nonneg t)
    change t^2 * ‖v‖^2 ≤ t^2*(f^2/μ) at hp
    rw [hf2] at hp
    change value ≤ (1-t)*f+L/2*(t^2*‖v‖^2) at hm
    rw [hres] at hm
    calc
      _ ≤ f-u+L/2*(u^2/μ) := by linarith [mul_le_mul_of_nonneg_left hp hL.le]
      _ = _ := by ring
  have hnorm := optimize_norm (div_pos hL (by positivity : 0 < 2*μ)) hf htrial
  have h1 : 1/(2*(L/(2*μ))) = μ/L := by field_simp
  have h2 : 1/(4*(L/(2*μ))) = μ/(2*L) := by field_simp; norm_num
  rw [h1,h2] at hnorm
  exact ⟨hnorm.1,by simpa [f] using hnorm.2⟩

include hL hF hJ in

theorem nondegenerate_steps (x hn ht : E) {μ : ℝ} (hμ : 0 < μ) (hf : 0 < ‖F x‖)
    (hND : ∀ u : Y, Real.sqrt μ * ‖u‖ ≤ ‖(J x).adjoint u‖)
    (hnm : IsMinOn (normModel F J L x) univ hn)
    (htm : IsMinOn (squaredModel F J (L*‖F x‖) x) univ ht) :
    (μ/L ≤ ‖F x‖ → ‖F (x+hn)‖ ≤ ‖F x‖ - μ/(2*L)) ∧
    ‖F (x+hn)‖ ≤ L/(2*μ)*‖F x‖^2 ∧
    μ*‖F x‖/(2*(L*‖F x‖+μ)) ≤ ‖F x‖ - ‖F (x+ht)‖ ∧
    ‖F (x+ht)‖ ≤ (3*L)/(2*μ)*‖F x‖^2 := by
  let f := ‖F x‖
  have hs := Real.sqrt_pos.mpr hμ
  have hs2 := Real.sq_sqrt hμ.le
  have hnorm := nondegenerate_norm_model F J hL x hn hμ hf hND hnm
    (normModel_majorization F J hL.le le_rfl hF hJ x hn)
  refine ⟨hnorm.1, by simpa [f] using hnorm.2, ?_, ?_⟩
  · have hb := GaussNewtonDualRates.dual_majorant_rate F J hL.le hs hF hJ x ht hf le_rfl hND htm
    rw [hs2, add_comm μ] at hb
    linarith
  · have hb := GaussNewtonDualRates.dual_taylor_rate F J hL.le hs (mul_pos hL hf) hF hJ x ht hND htm
    rw [hs2] at hb
    have hfrac : (L*f)*f/(μ+L*f) ≤ (L*f)*f/μ :=
      div_le_div_of_nonneg_left (by dsimp [f]; positivity) hμ (le_add_of_nonneg_right (mul_nonneg hL.le hf.le))
    change ‖F (x+ht)‖ ≤ L*f*f/(μ+L*f) + L*f^2/(2*μ) at hb
    change ‖F (x+ht)‖ ≤ 3*L/(2*μ)*f^2
    calc
      _ ≤ (L*f)*f/μ + L*f^2/(2*μ) := by linarith
      _ = _ := by ring

end GaussNewton.Upper
