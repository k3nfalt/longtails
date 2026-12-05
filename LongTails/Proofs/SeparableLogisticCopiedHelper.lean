import LongTails.Proofs.SeparableLogisticHelperInvariant

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticSimplexParameters
open LongTails.Proofs.SeparableLogisticHelperInvariant
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCopiedHelper

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def level (s g N : ℝ) (z : ι → ℝ) : ℝ :=
  (g^2+(s-2*mean z)/N)/(s-(Fintype.card ι : ℝ)*g^2)

noncomputable def spread (a N : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  2*(z i-mean z)/((1+a)*N)

noncomputable def weight (a s g N : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  level s g N z-spread a N z i

omit [DecidableEq ι] in
lemma spread_sum {a N : ℝ} {z : ι → ℝ} (hr : 0 < Fintype.card ι) :
    ∑ i, spread a N z i = 0 := by
  simp only [spread,← Finset.sum_div,← Finset.mul_sum,centered_sum hr,mul_zero,zero_div]

omit [DecidableEq ι] in
lemma weight_sum {a s g N : ℝ} {z : ι → ℝ} (hr : 0 < Fintype.card ι) :
    ∑ i, weight a s g N z i = (Fintype.card ι : ℝ)*level s g N z := by
  simp only [weight,Finset.sum_sub_distrib,spread_sum hr,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,sub_zero]

omit [DecidableEq ι] in
lemma weight_cross {a s g N : ℝ} {z : ι → ℝ} (hr : 0 < Fintype.card ι)
    (hs : s=1-((Fintype.card ι : ℝ)-1)*a) (hd : s-(Fintype.card ι : ℝ)*g^2 ≠ 0)
    (ha : 1+a ≠ 0) (hN : N ≠ 0) (i : ι) :
    g^2-(1+a)*weight a s g N z i+(a+g^2)*(∑ j, weight a s g N z j) = (2*z i-s)/N := by
  rw [weight_sum hr]
  have he : level s g N z*(s-(Fintype.card ι : ℝ)*g^2) = g^2+(s-2*mean z)/N :=
    div_mul_cancel₀ _ hd
  have hsp : (1+a)*spread a N z i = 2*(z i-mean z)/N := by
    unfold spread; field_simp
  have h' := congrArg (fun x : ℝ => x*level s g N z) hs
  have hsplit : (2*z i-s)/N = 2*(z i-mean z)/N-(s-2*mean z)/N := by ring
  unfold weight
  rw [mul_sub,hsp,hsplit]
  linarith only [h',he]

lemma make_norm_sq (a g : ℝ) (u : E) (v : ι → E) (t : ι → ℝ) (hu : ‖u‖=1)
    (ho : ∀ j, ⟪u,v j⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2) :
    ‖make u v t g‖^2 = g^2+(1+a)*(∑ i,t i^2)-(a+g^2)*(∑ i,t i)^2 := by
  have hhu : ⟪make u v t g,u⟫=g := by
    rw [real_inner_comm]
    simp [make,inner_sub_right,inner_sum,real_inner_smul_right,hu,ho]
  have hhv (i : ι) : ⟪make u v t g,v i⟫ = -(1+a)*t i+(a+g^2)*(∑ j,t j) := by
    have h := helper_cross a g u v t hu ho hv i
    rw [inner_add_right,real_inner_smul_right,hhu] at h
    linarith
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rhs; unfold make
  rw [inner_sub_right,real_inner_smul_right,hhu,inner_sum]
  simp_rw [real_inner_smul_right,hhv]
  rw [show (∑ i,t i*(-(1+a)*t i+(a+g^2)*(∑ j,t j))) =
    -(1+a)*(∑ i,t i^2)+(a+g^2)*(∑ j,t j)^2 by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,sq]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring]
  ring

omit [DecidableEq ι] in
lemma weight_sq_sum {a s g N : ℝ} {z : ι → ℝ} (hr : 0 < Fintype.card ι) :
    ∑ i, weight a s g N z i^2 =
      (Fintype.card ι : ℝ)*level s g N z^2+∑ i, spread a N z i^2 := by
  have h (i : ι) : weight a s g N z i^2 =
      level s g N z^2-2*level s g N z*spread a N z i+spread a N z i^2 := by
    unfold weight; ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,spread_sum hr]
  simp

lemma copied_norm_sq {a s g N : ℝ} (u : E) (v : ι → E) (z : ι → ℝ)
    (hr : 0 < Fintype.card ι) (hs : s=1-((Fintype.card ι : ℝ)-1)*a) (hu : ‖u‖=1)
    (ho : ∀ j, ⟪u,v j⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2) :
    ‖make u v (weight a s g N z) g‖^2 = g^2+
      (Fintype.card ι : ℝ)*level s g N z^2*(s-(Fintype.card ι : ℝ)*g^2)+
      (1+a)*∑ i, spread a N z i^2 := by
  rw [make_norm_sq a g u v _ hu ho hv,weight_sum hr,weight_sq_sum hr]
  have h' := congrArg (fun x : ℝ => x*((Fintype.card ι : ℝ)*level s g N z^2)) hs
  linarith only [h']

omit [DecidableEq ι] in
lemma mean_abs {z : ι → ℝ} {D : ℝ} (hr : 1 ≤ (Fintype.card ι : ℝ)) (hz : (∑ i, |z i|) ≤ D) :
    |mean z| ≤ D := by
  have hD : 0 ≤ D := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (z j))).trans hz
  exact (mean_bound hz).trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))

omit [DecidableEq ι] in
lemma centered_abs {z : ι → ℝ} {D : ℝ} (hr : 1 ≤ (Fintype.card ι : ℝ)) (hz : (∑ i, |z i|) ≤ D)
    (i : ι) : |z i-mean z| ≤ 2*D := by
  have hi : |z i| ≤ D :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)).trans hz
  exact (abs_sub _ _).trans (by linarith [mean_abs hr hz])

omit [DecidableEq ι] in
lemma centered_sq_sum {z : ι → ℝ} {D : ℝ} (hr : 1 ≤ (Fintype.card ι : ℝ))
    (hz : (∑ i, |z i|) ≤ D) : ∑ i, (z i-mean z)^2 ≤ 6*D^2 := by
  have hD : 0 ≤ D := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (z j))).trans hz
  have hr' : (0:ℝ) < Fintype.card ι := by linarith
  have hm := mean_abs hr hz
  have hterm (i : ι) : (z i-mean z)^2 ≤ 2*D*|z i|+2*D*|mean z| := by
    have hc := centered_abs hr hz i
    have h1 : (z i-mean z)^2 = |z i-mean z| * |z i-mean z| := by rw [abs_mul_abs_self]; ring
    rw [h1]
    calc
      _ ≤ 2*D*|z i-mean z| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
      _ ≤ 2*D*(|z i|+|mean z|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ i, (2*D*|z i|+2*D*|mean z|) := Finset.sum_le_sum fun i _ => hterm i
    _ = 2*D*(∑ i, |z i|)+(Fintype.card ι : ℝ)*(2*D*|mean z|) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp
    _ ≤ 2*D*D+2*D*(2*D) := by
      have hmb := mean_bound hz
      rw [le_div_iff₀ hr'] at hmb
      nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 2*D by positivity)]
    _ = _ := by ring

omit [DecidableEq ι] in
lemma level_bounds {s g N D : ℝ} {z : ι → ℝ} (hr : 1 ≤ (Fintype.card ι : ℝ))
    (hN : 1 ≤ N) (hρ : 0 < s-(Fintype.card ι : ℝ)*g^2) (hD : 2*D ≤ s)
    (hz : (∑ i, |z i|) ≤ D) :
    g^2/(s-(Fintype.card ι : ℝ)*g^2) ≤ level s g N z ∧
      level s g N z ≤ (g^2+(s+2*D)/N)/(s-(Fintype.card ι : ℝ)*g^2) := by
  have hm := abs_le.mp (mean_abs hr hz)
  have hNp : 0 < N := by linarith
  unfold level
  constructor
  · apply div_le_div_of_nonneg_right _ hρ.le
    linarith [div_nonneg (show 0 ≤ s-2*mean z by linarith) hNp.le]
  · apply div_le_div_of_nonneg_right _ hρ.le
    linarith [div_le_div_of_nonneg_right (show s-2*mean z ≤ s+2*D by linarith) hNp.le]

lemma copied_norm {a s g N D : ℝ} (u : E) (v : ι → E) (z : ι → ℝ)
    (hr : 1 ≤ (Fintype.card ι : ℝ)) (ha : 0 ≤ a) (hN : 1 ≤ N)
    (hs : s=1-((Fintype.card ι : ℝ)-1)*a) (hρ : 0 < s-(Fintype.card ι : ℝ)*g^2)
    (hD : 2*D ≤ s)
    (hfit : g^2+(Fintype.card ι : ℝ)*(g^2+(s+2*D)/N)^2/(s-(Fintype.card ι : ℝ)*g^2)+24*D^2 ≤ 1)
    (hu : ‖u‖=1) (ho : ∀ j, ⟪u,v j⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2)
    (hz : (∑ i, |z i|) ≤ D) : ‖make u v (weight a s g N z) g‖ ≤ 1 := by
  have hr' : 0 < Fintype.card ι := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hr
  have hNp : 0 < N := by linarith
  set ρ := s-(Fintype.card ι : ℝ)*g^2 with hρdef
  obtain ⟨hlo,hhi⟩ := level_bounds hr hN hρ hD hz
  have hq0 : 0 ≤ level s g N z := (div_nonneg (sq_nonneg g) hρ.le).trans hlo
  have hmain : (Fintype.card ι : ℝ)*level s g N z^2*ρ ≤
      (Fintype.card ι : ℝ)*(g^2+(s+2*D)/N)^2/ρ := by
    have hsq := pow_le_pow_left₀ hq0 hhi 2
    rw [div_pow] at hsq
    calc
      _ ≤ (Fintype.card ι : ℝ)*((g^2+(s+2*D)/N)^2/ρ^2)*ρ := by gcongr
      _ = _ := by field_simp
  have hspread : (1+a)*∑ i, spread a N z i^2 ≤ 24*D^2 := by
    have hterm (i : ι) : spread a N z i^2 ≤ 4*(z i-mean z)^2/(1+a) := by
      unfold spread
      rw [div_pow,mul_pow,mul_pow]
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have hN2 : 1 ≤ N^2 := one_le_pow₀ hN
      have hx : 0 ≤ (z i-mean z)^2 := sq_nonneg _
      nlinarith [mul_nonneg (mul_nonneg hx (by linarith : 0 ≤ 1+a)) (by linarith : 0 ≤ N^2-1),
        mul_nonneg (mul_nonneg hx ha) (by linarith : 0 ≤ 1+a)]
    calc
      _ ≤ (1+a)*∑ i, 4*(z i-mean z)^2/(1+a) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by linarith)
      _ = 4*∑ i, (z i-mean z)^2 := by
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; field_simp
      _ ≤ _ := by linarith [centered_sq_sum hr hz]
  have hsq := copied_norm_sq (N := N) u v z hr' hs hu ho hv
  rw [← hρdef] at hsq
  have hle : ‖make u v (weight a s g N z) g‖^2 ≤ 1 := by rw [hsq]; linarith
  nlinarith [norm_nonneg (make u v (weight a s g N z) g)]

omit [DecidableEq ι] in
lemma weight_pos {a s g N D : ℝ} {z : ι → ℝ} (hr : 1 ≤ (Fintype.card ι : ℝ))
    (ha : 0 ≤ a) (hN : 1 ≤ N) (hs : s=1-((Fintype.card ι : ℝ)-1)*a)
    (hρ : 0 < s-(Fintype.card ι : ℝ)*g^2) (hD : 2*D ≤ s) (hDg : 4*D < g^2)
    (hz : (∑ i, |z i|) ≤ D) (i : ι) : 0 < weight a s g N z i := by
  obtain ⟨hlo,_⟩ := level_bounds hr hN hρ hD hz
  have hρ1 : s-(Fintype.card ι : ℝ)*g^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ (Fintype.card ι : ℝ)-1 by linarith) ha,
      mul_nonneg (show (0:ℝ) ≤ Fintype.card ι by linarith) (sq_nonneg g)]
  have hgl : g^2 ≤ g^2/(s-(Fintype.card ι : ℝ)*g^2) := by
    rw [le_div_iff₀ hρ]; nlinarith [sq_nonneg g]
  have hsp : spread a N z i ≤ 4*D := by
    unfold spread
    rw [div_le_iff₀ (by nlinarith : 0 < (1+a)*N)]
    have hc := (abs_le.mp (centered_abs hr hz i)).2
    have hD0 : 0 ≤ D := (Finset.sum_nonneg (s := Finset.univ) (fun j _ => abs_nonneg (z j))).trans hz
    nlinarith [mul_nonneg hD0 (show 0 ≤ (1+a)*N-1 by nlinarith)]
  unfold weight
  linarith

lemma copied_initial {a s g N D : ℝ} (u : E) (v : ι → E) (z : ι → ℝ)
    (hr : 1 ≤ (Fintype.card ι : ℝ)) (ha : 0 ≤ a) (hN : 1 ≤ N)
    (hs : s=1-((Fintype.card ι : ℝ)-1)*a) (hρ : 0 < s-(Fintype.card ι : ℝ)*g^2)
    (hD : 2*D ≤ s) (hDg : D ≤ g^2)
    (hu : ‖u‖=1) (ho : ∀ j, ⟪u,v j⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2)
    (hz : (∑ i, |z i|) ≤ D) :
    let h := make u v (weight a s g N z) g
    let w := (1/2 : ℝ) • ((∑ j : ι, (g • u+v j))+N • h)
    (∀ i, ⟪h,g • u+v i⟫=(2*z i-s)/N) ∧ (∀ i, ⟪w,g • u+v i⟫=z i) ∧ N*g^2/2 ≤ ⟪w,h⟫ := by
  have hr' : 0 < Fintype.card ι := by exact_mod_cast lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hr
  have hNp : 0 < N := by linarith
  set ρ := s-(Fintype.card ι : ℝ)*g^2 with hρdef
  set h := make u v (weight a s g N z) g with hh
  have hcross (i : ι) : ⟪h,g • u+v i⟫=(2*z i-s)/N :=
    (helper_cross a g u v _ hu ho hv i).trans
      (weight_cross hr' hs hρ.ne' (by linarith) hNp.ne' i)
  have hrows (i : ι) : ⟪∑ j : ι,(g • u+v j),g • u+v i⟫ = s := by
    rw [sum_inner]
    simp_rw [centered_gram a g u v hu ho hv i]
    have hc := gram_sum a (fun _ : ι => (1 : ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hc
    linarith
  refine ⟨hcross,fun i => ?_,?_⟩
  · rw [real_inner_smul_left,inner_add_left,hrows,real_inner_smul_left,hcross]
    field_simp; ring
  · have hsumh : ⟪∑ j : ι,(g • u+v j),h⟫ = ∑ j, (2*z j-s)/N := by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_comm]; exact hcross j
    have hsq := copied_norm_sq (N := N) u v z hr' hs hu ho hv
    rw [← hρdef,← hh] at hsq
    obtain ⟨hlo,_⟩ := level_bounds hr hN hρ hD hz
    have hm := abs_le.mp (mean_abs hr hz)
    set q := level s g N z with hq
    have hqρ : q*ρ = g^2+(s-2*mean z)/N := div_mul_cancel₀ _ hρ.ne'
    have hω : 0 ≤ (s-2*mean z)/N := div_nonneg (by linarith) hNp.le
    have hNω : N*((s-2*mean z)/N) = s-2*mean z := by field_simp
    have hsumz : (∑ j, (2*z j-s)/N) = -((Fintype.card ι : ℝ)*((s-2*mean z)/N)) := by
      rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]
      have hmz : (∑ j, z j) = (Fintype.card ι : ℝ)*mean z := by
        unfold mean; field_simp
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hmz]
      ring
    have hspread : 0 ≤ (1+a)*∑ i, spread a N z i^2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hkey : (Fintype.card ι : ℝ)*((s-2*mean z)/N) ≤ N*((Fintype.card ι : ℝ)*q^2*ρ) := by
      set ω := (s-2*mean z)/N with hωdef
      have h1 : q^2*ρ*ρ = (g^2+ω)^2 := by rw [← hqρ]; ring
      have h2 : ω*ρ ≤ N*(g^2+ω)^2 := by
        have hρle : ρ ≤ N*ω+2*N*g^2 := by
          rw [hNω,hρdef]
          nlinarith [mul_nonneg (show 0 ≤ N-1 by linarith) (sq_nonneg g),
            mul_nonneg (show (0:ℝ) ≤ Fintype.card ι by linarith) (sq_nonneg g)]
        nlinarith [mul_le_mul_of_nonneg_left hρle hω,mul_nonneg hNp.le (sq_nonneg (g^2))]
      have h3 : ω ≤ N*(q^2*ρ) := by
        rw [← mul_le_mul_iff_left₀ hρ]
        calc
          _ ≤ N*(g^2+ω)^2 := h2
          _ = _ := by rw [← h1]; ring
      nlinarith [mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ Fintype.card ι by linarith)]
    rw [real_inner_smul_left,inner_add_left,hsumh,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hsq,hsumz]
    nlinarith [mul_nonneg hNp.le hspread]

noncomputable def shadowCoefficient (a s N : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  projection a s z i/N

lemma shadow_eq {a s N : ℝ} (hr : 0 < Fintype.card ι)
    (hs : s=1-((Fintype.card ι : ℝ)-1)*a) (hs' : s ≠ 0) (ha : 1+a ≠ 0)
    (z : ι → ℝ) (i : ι) :
    ∑ j, shadowCoefficient a s N z j*column a j i = (2*z i-s)/N := by
  simp only [shadowCoefficient,div_mul_eq_mul_div,← Finset.sum_div,projection_eq hr hs hs' ha z i]

omit [DecidableEq ι] in
lemma shadow_bound {a s D N : ℝ} (hr : 1 ≤ (Fintype.card ι : ℝ)) (ha : 0 ≤ a)
    (hs : 0 < s) (hD : D ≤ s/8) (hD' : D ≤ 1/64) (hN : 1 ≤ N)
    {z : ι → ℝ} (hz : (∑ i, |z i|) ≤ D) (i : ι) : |shadowCoefficient a s N z i| ≤ 2/N := by
  unfold shadowCoefficient
  rw [abs_div,abs_of_pos (by linarith : 0 < N)]
  exact div_le_div_of_nonneg_right (projection_bound hr ha hs hD hD' hz i) (by linarith)

end LongTails.Proofs.SeparableLogisticCopiedHelper
