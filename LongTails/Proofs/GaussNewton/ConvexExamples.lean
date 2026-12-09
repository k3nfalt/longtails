import LongTails.Proofs.GaussNewton.ConvexComposite
import LongTails.Proofs.GaussNewton.ConvexGeometry
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2

open Set Finset Real Metric
namespace GaussNewton.ConvexModels
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem affine_exact {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (h : H → ℝ) (J : E →L[ℝ] H) (b : H) (x z : E) :
    linearModel h (J x-b) J x z = h (J z-b) := by
  simp [linearModel,map_sub]

theorem norm_minorant_at_root {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (F : E → H)
    (J : E → E →L[ℝ] H) (hm : ∀ x z, ‖F x+J x (z-x)‖ ≤ ‖F z‖) {z : E} (hz : F z = 0)
    (x : E) : F x+J x (z-x) = 0 := by
  apply norm_eq_zero.mp
  simpa [hz] using hm x z

theorem tangent_minorant {f : E → ℝ} {D : E →L[ℝ] ℝ} {x : E}
    (hc : ConvexOn ℝ Set.univ f) (hd : HasFDerivAt f D x) (y : E) :
    f x+D (y-x) ≤ f y := by
  let l := fun t : ℝ ↦ x+t • (y-x)
  have hl : ConvexOn ℝ Set.univ (fun t ↦ f (l t)) := by
    refine ⟨convex_univ,?_⟩
    intro p _ q _ a b ha hb hab
    have he : l (a • p+b • q) = a • l p + b • l q := by
      dsimp [l]
      obtain rfl : b=1-a := by linarith
      module
    simpa only [he] using hc.2 (mem_univ (l p)) (mem_univ (l q)) ha hb hab
  have hh : HasDerivAt l (y-x) 0 := by
    simpa [l] using ((hasDerivAt_id (0:ℝ)).smul_const (y-x)).const_add x
  have hd' : HasFDerivAt f D (l 0) := by simpa [l] using hd
  have hg := hl.le_slope_of_hasDerivWithinAt_Ioi (mem_univ 0) (mem_univ 1) zero_lt_one
    (hd'.comp_hasDerivAt 0 hh).hasDerivWithinAt
  simp [l,slope_def_field] at hg
  rw [map_sub]
  linarith

variable {ι : Type*} [Fintype ι]
abbrev EV (ι : Type*) := EuclideanSpace ℝ ι

def positivePart (v : EV ι) : EV ι := WithLp.toLp 2 fun i ↦ max (v i) 0

private theorem norm_mono {v w : EV ι} (h : ∀ i, |v i| ≤ |w i|) : ‖v‖ ≤ ‖w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  exact sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem positivePart_lipschitz : LipschitzWith 1 (positivePart (ι := ι)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply norm_mono
  exact fun i ↦ abs_max_sub_max_le_abs (x i) (y i) 0

theorem positiveNorm_distance (x : EV ι) :
    ‖positivePart x‖ = infDist x {v : EV ι | ∀ i, v i ≤ 0} := by
  let y : EV ι := WithLp.toLp 2 fun i ↦ min (x i) 0
  have hy : y ∈ {v : EV ι | ∀ i, v i ≤ 0} := fun i ↦ min_le_right _ _
  have he : x-y = positivePart x := by
    ext i
    change x i-min (x i) 0 = max (x i) 0
    rcases le_total (x i) 0 with h|h <;> simp [h]
  refine le_antisymm ((le_infDist ⟨y,hy⟩).mpr ?_) (by
    simpa only [dist_eq_norm,he] using (infDist_le_dist_of_mem (x := x) hy))
  intro w hw
  rw [dist_eq_norm]
  apply norm_mono
  intro i
  change |max (x i) 0| ≤ |x i-w i|
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((by linarith [hw i] : x i ≤ x i-w i).trans (le_abs_self _)) (abs_nonneg _)

theorem positiveNorm_mono {v w : EV ι} (hv : ∀ i, v i ≤ w i) :
    ‖positivePart v‖ ≤ ‖positivePart w‖ := by
  apply norm_mono
  intro i
  change |max (v i) 0| ≤ |max (w i) 0|
  rw [abs_of_nonneg (le_max_right (v i) 0),abs_of_nonneg (le_max_right (w i) 0)]
  exact max_le_max (hv i) le_rfl

theorem positiveNorm_convex : ConvexOn ℝ univ (fun x : EV ι ↦ ‖positivePart x‖) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h : ‖positivePart (a • x+b • y)‖ ≤ ‖a • positivePart x+b • positivePart y‖ := by
    apply norm_mono
    intro i
    change |max (a*x i+b*y i) 0| ≤ |a*max (x i) 0+b*max (y i) 0|
    have hpos : 0 ≤ a*max (x i) 0+b*max (y i) 0 := by positivity
    rw [abs_of_nonneg (le_max_right _ _),abs_of_nonneg hpos]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) hpos
  exact h.trans (convexOn_univ_norm.2 (mem_univ _) (mem_univ _) ha hb hab)

theorem positiveNorm_zero (x : EV ι) : ‖positivePart x‖ = 0 ↔ ∀ i, x i ≤ 0 := by
  rw [norm_eq_zero]
  constructor
  · intro h i
    have hh := congrArg (fun v : EV ι ↦ v i) h
    exact max_eq_right_iff.mp hh
  · intro h
    ext i
    exact max_eq_right (h i)

variable [Nonempty ι]

def maxComponent (x : EV ι) : ℝ := univ.sup' univ_nonempty (fun i ↦ x i)

theorem maxComponent_dominates (x : EV ι) (i : ι) : x i ≤ maxComponent x :=
  le_sup' (fun i ↦ x i) (mem_univ i)

theorem maxComponent_mono {v w : EV ι} (h : ∀ i, v i ≤ w i) :
    maxComponent v ≤ maxComponent w :=
  sup'_le _ _ fun i _ ↦ (h i).trans (maxComponent_dominates _ i)

theorem maxComponent_convex : ConvexOn ℝ univ (maxComponent (ι := ι)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb _
  exact sup'_le _ _ fun i _ ↦ add_le_add
    (mul_le_mul_of_nonneg_left (maxComponent_dominates x i) ha)
    (mul_le_mul_of_nonneg_left (maxComponent_dominates y i) hb)

theorem maxComponent_lipschitz : LipschitzWith 1 (maxComponent (ι := ι)) := by
  apply LipschitzWith.of_dist_le_mul
  have h (x y : EV ι) : maxComponent x ≤ maxComponent y+‖x-y‖ := by
    apply sup'_le
    intro i _
    have hh : |x i-y i| ≤ ‖x-y‖ := by
      simpa [Real.norm_eq_abs,PiLp.sub_apply] using (PiLp.norm_apply_le (x-y) i)
    linarith [le_abs_self (x i-y i),maxComponent_dominates y i]
  intro x y
  simp only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul,abs_le]
  have h' := h y x
  rw [norm_sub_rev y x] at h'
  constructor <;> linarith [h x y]

theorem maxPositive_zero (x : EV ι) : max (maxComponent x) 0 = 0 ↔ ∀ i, x i ≤ 0 := by
  rw [max_eq_right_iff]
  exact ⟨fun h i ↦ (maxComponent_dominates x i).trans h,fun h ↦ sup'_le _ _ fun i _ ↦ h i⟩

omit [Nonempty ι] in
theorem positiveNorm_lipschitz : LipschitzWith 1 (fun x : EV ι ↦ ‖positivePart x‖) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq,dist_eq_norm] using (abs_norm_sub_norm_le _ _).trans
    (show ‖positivePart x-positivePart y‖ ≤ ‖x-y‖ by
      simpa [dist_eq_norm] using positivePart_lipschitz.dist_le_mul x y)

theorem maxPositive_lipschitz : LipschitzWith 1 (fun x : EV ι ↦ max (maxComponent x) 0) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using (abs_max_sub_max_le_abs (maxComponent x) (maxComponent y) 0).trans
    (show |maxComponent x-maxComponent y| ≤ dist x y by
      simpa [Real.dist_eq] using maxComponent_lipschitz.dist_le_mul x y)

theorem maxPositive_convex : ConvexOn ℝ univ (fun x : EV ι ↦ max (maxComponent x) 0) :=
  maxComponent_convex.sup (convexOn_const 0 convex_univ)

theorem coordinate_le_merits (x : EV ι) (i : ι) :
    x i ≤ ‖positivePart x‖ ∧ x i ≤ max (maxComponent x) 0 := by
  refine ⟨(le_max_left (x i) 0).trans ?_, (maxComponent_dominates x i).trans (le_max_left _ _)⟩
  have h := PiLp.norm_apply_le (positivePart x) i
  change |max (x i) 0| ≤ _ at h
  simpa only [abs_of_nonneg (le_max_right (x i) 0)] using h

theorem slater_sharpness {F : ι → E → ℝ} (cv : ∀ i, ConvexOn ℝ univ (F i))
    {b x : E} {η : ℝ} (hη : 0 < η) (hb : ∀ i, F i b ≤ -η)
    (hx : ¬∀ i, F i x ≤ 0) :
    let v : EV ι := WithLp.toLp 2 fun i ↦ F i x
    let d := infDist x {z | ∀ i, F i z ≤ 0}
    η/‖x-b‖*d ≤ ‖positivePart v‖ ∧ η/‖x-b‖*d ≤ max (maxComponent v) 0 := by
  have hne : x ≠ b := by rintro rfl; exact hx (fun i ↦ (hb i).trans (by linarith))
  have hden := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let v : EV ι := WithLp.toLp 2 fun i ↦ F i x
  have transfer (V : ℝ) (hv : 0 ≤ V) (hV : ∀ i, F i x ≤ V) :
      η/‖x-b‖*infDist x {z | ∀ i, F i z ≤ 0} ≤ V := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hden]
    simpa only [mul_comm] using slater_distance cv hη hv hb hV
  exact ⟨transfer _ (norm_nonneg _) (fun i ↦ (coordinate_le_merits v i).1),
    transfer _ (le_max_right _ _) (fun i ↦ (coordinate_le_merits v i).2)⟩

theorem slater_uniform {F : ι → E → ℝ} (cv : ∀ i, ConvexOn ℝ univ (F i)) {b : E}
    {η R : ℝ} (hη : 0 < η) (hR : 0 < R) (hb : ∀ i, F i b ≤ -η)
    (S : Set E) (rad : ∀ x ∈ S, ‖x-b‖ ≤ R) (x : E) (hx : x ∈ S) :
    let v : EV ι := WithLp.toLp 2 fun i ↦ F i x
    let d := infDist x {z | ∀ i, F i z ≤ 0}
    η/R*d ≤ ‖positivePart v‖ ∧ η/R*d ≤ max (maxComponent v) 0 := by
  let v : EV ι := WithLp.toLp 2 fun i ↦ F i x
  have transfer (V : ℝ) (hv : 0 ≤ V) (hV : ∀ i, F i x ≤ V) :
      η/R*infDist x {z | ∀ i, F i z ≤ 0} ≤ V := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hR]
    exact (slater_distance cv hη hv hb hV).trans (mul_le_mul_of_nonneg_left (rad x hx) hv)
  exact ⟨transfer _ (norm_nonneg _) (fun i ↦ (coordinate_le_merits v i).1),
    transfer _ (le_max_right _ _) (fun i ↦ (coordinate_le_merits v i).2)⟩

omit [InnerProductSpace ℝ E] in

theorem supremum_model {f : E → ℝ} {m : E → E → ℝ} (minor : ∀ z x, m z x ≤ f x)
    (touch : ∀ x, m x x = f x) (x : E) : (⨆ z, m z x) = f x := by
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun z ↦ minor z x)
  exact fun _ hv ↦ ⟨x,by simpa only [touch] using hv⟩

omit [Fintype ι] [Nonempty ι] in

theorem bundled_model {f : E → ℝ} {m : E → E → ℝ} {L : ℝ} (model : Model f m L 0)
    {I : Finset ι} (hI : I.Nonempty) (sites : ι → E) (current : ι) (hcurrent : current ∈ I)
    (y : E) :
    let B := I.sup' hI fun i ↦ m (sites i) y
    m (sites current) y ≤ B ∧ B ≤ f y ∧ f y ≤ B + L/2*‖y-sites current‖^2 := by
  have hle := le_sup' (fun i ↦ m (sites i) y) hcurrent
  have hu := model.upper (sites current) y
  exact ⟨hle,sup'_le _ _ (fun i _ ↦ by simpa using model.lower (sites i) y),by linarith⟩

theorem scalar_level_step (x g : E) (r : ℝ) (hg : g ≠ 0) :
    let p := x-(r/‖g‖^2) • g
    r+inner ℝ g (p-x) = 0 ∧ ∀ y, r+inner ℝ g (y-x) = 0 → ‖p-x‖ ≤ ‖y-x‖ := by
  have hn := norm_pos_iff.mpr hg
  let p := x-(r/‖g‖^2) • g
  have hpx : p-x = -(r/‖g‖^2) • g := by dsimp [p]; module
  have hp : r+inner ℝ g (p-x) = 0 := by
    rw [hpx, real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
    ring
  refine ⟨hp,fun y hy ↦ ?_⟩
  have horth : inner ℝ g (y-p) = 0 := by
    have he : y-p = (y-x)-(p-x) := by abel
    rw [he,inner_sub_right]; linarith
  have he : y-x = (y-p)+(p-x) := by abel
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖p-x‖^2 ≤ ‖y-x‖^2
  rw [he,norm_add_sq_real]
  have hi : inner ℝ (y-p) (p-x) = 0 := by
    rw [hpx,real_inner_smul_right,real_inner_comm,horth,mul_zero]
  rw [hi]
  linarith [sq_nonneg ‖y-p‖]

end
end GaussNewton.ConvexModels
