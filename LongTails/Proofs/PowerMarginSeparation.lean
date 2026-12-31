import LongTails.Proofs.PowerMarginTranslation

section

open Real Finset LongTails.Algorithms.PowerMarginProbes
open LongTails.Setups.StronglyConvexDueling (Point)
open OracleTemplate.MatrixGeneralizedZO (norm_sq_eq_sum)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginDeviation

open PowerMarginDensity PowerMarginLattice PowerMarginConcentration PowerMarginVariance
variable {d L K : ℕ} {ι : Type*} [Fintype ι] {w : ι → ℝ}

lemma exponential_step {a b s : ℝ} (_hs : 0 < s) :
    exp (s*a) - exp (s*b) ≤ exp (s*a) * s * (a-b) := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (s*b-s*a)) (exp_pos (s*a)).le
  rw [← exp_add,add_sub_cancel] at he
  linarith only [he]

lemma square_screen (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (F : ι → ℝ)
    (g : ι → Prop) [DecidablePred g]
    (hg : 1/2 ≤ ∑ i, if g i then w i else 0)
    (hF : ∀ i, g i → F i ∈ Set.Icc (0:ℝ) 1)
    (hv : (∑ i, ∑ j, w i * w j * (F i - F j)^2) ≤ (∑ i, w i * F i^2)/8) :
    (∑ i, w i * F i^2) ≤ 8 := by
  let D := ∑ i, w i * F i^2
  have he (i j : ι) : w i * F i^2 * (if g j then w j else 0) ≤
      2 * (w i * w j * (F i-F j)^2) + 2*w i*w j := by
    split
    next h =>
      have hh : F i^2 ≤ 2*(F i-F j)^2 + 2 := by
        nlinarith only [sq_nonneg (F i - 2*F j),pow_le_pow_left₀ (hF j h).1 (hF j h).2 2]
      linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (hw i) (hw j))]
    · have := hw i; have := hw j
      rw [mul_zero]
      positivity
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he i j
  simp only [← mul_sum,← sum_mul,sum_add_distrib,ht,mul_one] at hh
  have hn : 0 ≤ D := sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  unfold D at hn
  linarith only [hv,hh,mul_le_mul_of_nonneg_left hg hn]

lemma tail_prob (F : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hF : (∑ i, w i * F i^2) ≤ 8)
    (B : ι → Prop) [DecidablePred B] (T : ℝ)
    (h : ∀ i, B i → exp T ≤ F i) :
    (∑ i, if B i then w i else 0) ≤ 8 * exp (-(2*T)) := by
  rw [exp_neg, ← div_eq_mul_inv,le_div_iff₀ (exp_pos _),sum_mul]
  refine (sum_le_sum (fun i _ => ?_)).trans hF
  split
  next hi =>
    rw [two_mul,Real.exp_add,← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le (h i hi) 2) (hw i)
  · rw [zero_mul]
    exact mul_nonneg (hw i) (sq_nonneg _)

lemma upper_deviation (V : Grid d L K → ℝ)
    (g : Grid d L K → Prop) [DecidablePred g]
    (hg : 1/2 ≤ ∑ i, if g i then prob i else 0)
    (hv : ∀ i, g i → V i ≤ 0)
    (G : Grid d L K → Point d) (hG : ∀ i, ‖G i‖ ≤ 1)
    (hs : ∀ i j, V i - V j ≤ ⟪G i,vec i-vec j⟫)
    (hL : 0 < L) :
    (∑ i, prob i * exp (1/(8*L) * V i)^2) ≤ 8 := by
  let s : ℝ := 1/(8*L)
  let F := fun i => exp (s*V i)
  let D := fun i j => F i*s*(|G i j| *(2*L))
  have h₀ : (0:ℝ) < L := by positivity
  have hp : 0 < s := by unfold s; positivity
  have hh (x y : Grid d L K) (i j : Fin d) :
      vec x j - vec (PowerMarginVariance.swap {i} (x,y)).1 j = 0 ∨
        (i = j ∧ |vec x i - vec (PowerMarginVariance.swap {i} (x,y)).1 i| ≤ 2*L) := by
    by_cases h : i = j
    · right
      refine ⟨h,(abs_sub _ _).trans ?_⟩
      simp [vec,PowerMarginVariance.swap]
      linarith [coord_le (x i),coord_le (y i)]
    · left; simp [vec,PowerMarginVariance.swap,Ne.symm h]
  have hd (x y : Grid d L K) (i : Fin d) :
      F x - F (PowerMarginVariance.swap {i} (x,y)).1 ≤ D x i := by
    refine (exponential_step hp).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (exp_pos _).le hp.le))
    exact (hs _ _).trans (coordinate_drop vec hh (by positivity) _ _ _ _)
  refine square_screen (fun i => (prob_pos i).le) prob_total F g hg
    (fun i hi => ⟨(exp_pos _).le,exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hp.le (hv i hi))⟩) ?_
  refine (variance weight (fun i => (weight_pos i).le) weight_sum F D hd).trans ?_
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  have h₁ : (∑ j, D i j ^ 2) ≤ (F i)^2 / 16 := by
    simp only [D,mul_pow,sq_abs,← mul_sum,← sum_mul,← EuclideanSpace.real_norm_sq_eq]
    have he : s^2 * (2*L)^2 = 1/16 := by unfold s; field_simp; norm_num
    have hn := pow_le_pow_left₀ (norm_nonneg _) (hG i) 2
    calc
      _ ≤ F i^2*s^2*(1^2*(2*(L:ℝ))^2) := by gcongr; exact le_of_eq (mul_pow ..).symm
      _ = _ := by rw [one_pow,one_mul,mul_assoc,he]; ring
  change 2*prob i*_ ≤ prob i*F i^2/8
  linarith only [mul_le_mul_of_nonneg_left h₁ (prob_pos i).le]

end LongTails.Proofs.PowerMarginDeviation

end

section

open Real Finset LongTails.Algorithms.PowerMarginProbes
open LongTails.Setups.StronglyConvexDueling (Point)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginWidth

open PowerMarginTranslation PowerMarginDensity PowerMarginLattice

variable {d L K m : ℕ} {A δ : ℝ} (H : Mesh d L K m A δ)
variable (g : Grid d L K → Prop) [DecidablePred g]
variable (hg : 9/10 ≤ ∑ i, if g i then prob i else 0)

include H hg in
lemma width (hδ : δ ≤ 1/16) (v : Point d) (hv : ‖v‖ = 1) :
    ∃ i, g i ∧ 1/16 ≤ |⟪vec i,v⟫| := by
  by_contra! h
  have hm : (1:ℝ) ≤ m := by exact_mod_cast H.count
  have hA : 3 ≤ A := H.base
  have hAp : 0 < A := by linarith
  have hk : A*(√d/K) ≤ 1/16 := by
    rw [← mul_div_assoc,div_le_iff₀ (by have := H.grid; positivity)]
    linarith only [H.fine,mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ A*√d),
      mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg K)]
  obtain ⟨y,hy⟩ := PowerMarginRounding.approximate H.grid H.side ((1/4:ℝ) • v)
    (by rw [norm_smul,hv]; norm_num)
  have hy₁ : ‖vec y-(1/4:ℝ) • v‖ ≤ 1/16 := by
    have h₀ := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ √d/K)
    linarith [show 0 ≤ √d/K by positivity]
  have hy₂ : ‖vec y‖ ≤ 1/2 := by
    have ht := norm_sub_norm_le (vec y) ((1/4:ℝ) • v)
    rw [norm_smul,hv,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)] at ht
    linarith
  have hy₃ := abs_real_inner_le_norm (vec y-(1/4:ℝ) • v) v
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv] at hy₃
  have hvy : 3/16 ≤ ⟪vec y,v⟫ := by linarith [(abs_le.mp hy₃).1]
  let F := fun i => if g i then prob i else 0
  have hp (i : Grid d L K) : F i ≤ prob i := by
    unfold F; split
    · exact le_rfl
    · exact (prob_pos i).le
  have he (i : Grid d L K) : F i ≤ 2*(prob (i+y)-F (i+y)) + prob i * escape i := by
    have h₀ := mul_nonneg (prob_pos i).le (escape_nonneg i)
    have h₁ := hp (i+y)
    by_cases hi : g i
    · rw [show F i = prob i from ite_eq_left hi]
      by_cases ht : escape i < 2
      · have he : vec (i+y) = vec i + vec y := vec_add H.grid _ _ fun j => by
          linarith only [inside i ht j,entry_le y j,hy₂,H.side]
        have hi' : ¬g (i+y) := by
          intro h'
          have hj := h (i+y) h'
          rw [he,inner_add_left] at hj
          linarith only [hvy,(abs_lt.mp hj).2,(abs_lt.mp (h i hi)).1]
        have ht₁ : ⟪vec i,vec y⟫ ≤ 1/4 := by
          have hn : ‖vec i‖ ≤ A := (vec_le i).trans (by linarith [H.width])
          have hh := (abs_real_inner_le_norm _ _).trans (mul_le_mul hn hy (norm_nonneg _) hAp.le)
          rw [inner_sub_right,real_inner_smul_right] at hh
          linarith only [(abs_lt.mp (h i hi)).2,(abs_le.mp hh).2,hk]
        have hz : 1/2 ≤ exp ((‖vec i‖^2-‖vec (i+y)‖^2)/2) := by
          refine le_trans ?_ (add_one_le_exp _)
          rw [he,norm_add_sq_real]
          nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hy₂ 2,ht₁]
        rw [show F (i+y) = 0 from ite_eq_right hi',ratio i (i+y)]
        linarith only [mul_le_mul_of_nonneg_left hz (prob_pos i).le,h₀]
      · linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt ht) (prob_pos i).le,h₁,prob_pos i]
    · rw [show F i = 0 from ite_eq_right hi]
      linarith only [h₀,h₁]
  have he' := sum_le_sum (s := univ) fun i _ => he i
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,
    show (∑ i, prob (i+y)) = 1 from (Equiv.sum_comp (Equiv.addRight y) prob).trans prob_total,
    show (∑ i, F (i+y)) = ∑ i, F i from Equiv.sum_comp (Equiv.addRight y) F] at he'
  have h₀ := (mul_le_mul_of_nonneg_left escape_bound (Nat.cast_nonneg (α := ℝ) m)).trans H.boundary
  have h₁ := le_mul_of_one_le_left (sum_nonneg (s := univ) fun i : Grid d L K => fun _ =>
    mul_nonneg (prob_pos i).le (escape_nonneg i)) hm
  change 9/10 ≤ ∑ i, F i at hg
  linarith only [he',hg,h₀,hδ,h₁]

end LongTails.Proofs.PowerMarginWidth

end

section

open Real Finset LongTails.Algorithms.PowerMarginProbes
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSeparation
open PowerMarginDeviation PowerMarginTranslation PowerMarginWidth PowerMarginDensity
open PowerMarginConcentration

variable {d L K m : ℕ} {A δ T : ℝ}
variable {g B : Grid d L K → Prop} [DecidablePred g] [DecidablePred B]

lemma separation (hL : 0 < L) (hg : 1/2 ≤ ∑ i, if g i then prob i else 0)
    (hs : ∀ i, B i → ∃ v : Point d, ‖v‖ ≤ 1 ∧ ∀ j, g j → T ≤ ⟪vec i-vec j,v⟫) :
    (∑ i, if B i then prob i else 0) ≤ 8 * exp (-(2*(1/(8*L)*T))) := by
  have he (i : Grid d L K) : ∃ (u : Point d) (a : ℝ), ‖u‖ ≤ 1 ∧
      (∀ j, g j → ⟪vec j,u⟫ ≤ a) ∧ (B i → T ≤ ⟪vec i,u⟫-a) := by
    by_cases hi : B i
    · obtain ⟨u,hu,h⟩ := hs i hi
      refine ⟨u,⟪vec i,u⟫-T,hu,fun j hj => ?_,fun _ => by linarith⟩
      have := h j hj
      rw [inner_sub_left] at this
      linarith
    · exact ⟨0,0,by simp,by simp,fun h => (hi h).elim⟩
  choose u a hn ha hb using he
  choose J _ hJ using fun i : Grid d L K =>
    exists_max_image univ (fun k => ⟪vec i,u k⟫-a k) univ_nonempty
  let V := fun i => ⟪vec i,u (J i)⟫-a (J i)
  refine tail_prob (fun i => exp (1/(8*L)*V i)) (fun i => (prob_pos i).le)
    (upper_deviation V g hg (fun i hi => sub_nonpos.mpr (ha _ _ hi))
      (fun i => u (J i)) (fun i => hn _) ?_ hL) B _ ?_
  · intro i j
    rw [real_inner_comm,inner_sub_left]
    unfold V
    linarith only [hJ j (J i) (mem_univ _)]
  · intro i hi
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((hb i hi).trans (hJ i i (mem_univ i)))
      (by positivity))

lemma normalize (v : Point d) (hp : v ≠ 0) :
    ‖‖v‖⁻¹ • v‖ = 1 ∧ ∀ x : Point d, ⟪x,‖v‖⁻¹ • v⟫ = ⟪v,x⟫/‖v‖ := by
  have hn := norm_pos_iff.mpr hp
  constructor
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹),inv_mul_cancel₀ hn.ne']
  · intro x
    rw [real_inner_smul_right,real_inner_comm,div_eq_inv_mul]

variable {σ τ R : ℝ} {f : Point d → ℝ} {G : NNReal}
variable (H : Mesh d L K m A δ) (hδ : δ ≤ 1/16)
    (hg : 9/10 ≤ ∑ i, if g i then prob i else 0)
    (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d))
    (hσ : 0 < σ)
    (hg' : ∀ i, g i → ∀ s : ℝ, |s| = 1 → (s*σ) • vec i ∈ Ball d ∧
       f ((s*σ) • vec i) ≤ f 0 + R)

include H hδ hg in
lemma signed_width (v : Point d) (hv : ‖v‖ = 1) :
    ∃ i, g i ∧ ∃ s : ℝ, |s| = 1 ∧ 1/16 ≤ s*⟪vec i,v⟫ := by
  obtain ⟨i,hi,he⟩ := width H g hg hδ v hv
  refine ⟨i,hi,?_⟩
  rcases le_total 0 ⟪vec i,v⟫ with h|h
  · exact ⟨1,abs_one,by simpa [abs_of_nonneg h] using he⟩
  · exact ⟨-1,by norm_num,by simpa [abs_of_nonpos h] using he⟩

include H hδ hg hf hl hσ hg' in
lemma lower_scale {z : Point d} (hz : z ∈ Ball d) {Δ : ℝ} (hd : 0 < Δ)
    (hgap : f z + Δ ≤ f 0) : σ*Δ ≤ 16*R := by
  obtain ⟨v,_,hs⟩ := subgradient hf hl (x := 0) (by simp)
  have ht := hs z hz
  rw [sub_zero] at ht
  have hv : Δ ≤ ‖v‖ := by
    have hh := (abs_real_inner_le_norm v z).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz))
    linarith only [ht,hgap,(abs_le.mp hh).1]
  have hp := hd.trans_le hv
  obtain ⟨hn,he⟩ := normalize v (norm_pos_iff.mp hp)
  obtain ⟨i,hi,s,hu,h⟩ := signed_width H hδ hg _ hn
  rw [he,← mul_div_assoc,le_div_iff₀ hp] at h
  have hi' := (hs _ (hg' i hi s hu).1).trans (hg' i hi s hu).2
  rw [sub_zero,real_inner_smul_right] at hi'
  linarith only [hi',mul_le_mul_of_nonneg_left h hσ.le,mul_le_mul_of_nonneg_left hv hσ.le]

include H hδ hg hf hl hσ hg' in
lemma probe_tail (hτ : 0 < τ) (hi : ∀ i : Grid d L K, ‖τ • vec i‖ < 1)
    (hT : 0 ≤ T) (h : τ*(1+16*T) ≤ σ) :
    (∑ i : Grid d L K, if f 0 + R < f (τ • vec i) then prob i else 0) ≤
      8 * exp (-(2*(1/(8*L)*T))) := by
  have hL : 0 < L := Nat.cast_pos (α := ℝ) |>.mp (by linarith [H.side])
  refine separation (g := g) hL (by linarith only [hg]) ?_
  intro i hbad
  obtain ⟨v,_,hs⟩ := subgradient hf hl (hi i)
  have hy (j) (hj : g j) (s : ℝ) (hu : |s| = 1) :
      s*σ*⟪v,vec j⟫ < τ*⟪v,vec i⟫ := by
    have hh := (hs _ (hg' j hj s hu).1).trans (hg' j hj s hu).2
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right] at hh
    linarith only [hh,hbad]
  have hp : v ≠ 0 := by
    intro he
    have hne : ∃ i, g i := by
      by_contra! hno
      norm_num [hno] at hg
    obtain ⟨j,hj⟩ := hne
    simpa [he] using hy j hj 1 abs_one
  obtain ⟨hn,he⟩ := normalize v hp
  obtain ⟨k,hk,s,hu,hw⟩ := signed_width H hδ hg _ hn
  have h₀ := norm_pos_iff.mpr hp
  rw [he,← mul_div_assoc,le_div_iff₀ h₀] at hw
  have hb : τ*(1+16*T)*‖v‖ ≤ 16*τ*⟪v,vec i⟫ := by
    linarith only [mul_le_mul_of_nonneg_right h h₀.le,hy k hk s hu,
      mul_le_mul_of_nonneg_left hw hσ.le]
  refine ⟨_,hn.le,fun j hj => ?_⟩
  rw [he,inner_sub_right,le_div_iff₀ h₀]
  have hx : (1+16*T)*‖v‖ ≤ 16*⟪v,vec i⟫ :=
    le_of_mul_le_mul_left (by linarith only [hb]) hτ
  have hw' : T*‖v‖ ≤ ⟪v,vec i⟫ := by linarith only [hx,h₀]
  apply le_of_mul_le_mul_left _ hσ
  linarith only [hy j hj 1 abs_one,mul_le_mul_of_nonneg_left hx hτ.le,
    mul_le_mul_of_nonneg_left (sub_nonneg.mpr h) (sub_nonneg.mpr hw'),
    mul_nonneg hτ.le (mul_nonneg hT (sub_nonneg.mpr hx))]

end LongTails.Proofs.PowerMarginSeparation

end
