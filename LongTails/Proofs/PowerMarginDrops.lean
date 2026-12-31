import LongTails.Proofs.PowerMarginImpulse

open Finset Real
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginDrops

open PowerMarginTriangle PowerMarginImpulse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : ℕ → Submodule ℝ E} {n l : ℕ}

noncomputable def proj (P : ℕ → Submodule ℝ E) (i : ℕ) := (P i).starProjection.toLinearMap

noncomputable def loss (P : ℕ → Submodule ℝ E) (i : ℕ) := proj P i - proj P (i+1)

lemma small (P : ℕ → Submodule ℝ E) (i : ℕ) (x : E) : ‖proj P i x‖ ≤ ‖x‖ :=
  Submodule.norm_starProjection_apply_le _ _

lemma symm (P : ℕ → Submodule ℝ E) (i : ℕ) (x y : E) :
    ⟪proj P i x,y⟫ = ⟪x,proj P i y⟫ :=
  Submodule.inner_starProjection_left_eq_right _ _ _

lemma nested (h : Antitone P) {i j : ℕ} (hi : i ≤ j) (x : E) :
    proj P j (proj P i x) = proj P j x :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le (h hi)) x

lemma earlier (h : Antitone P) {i j : ℕ} (hi : i ≤ j) (x : E) :
    proj P i (proj P j x) = proj P j x :=
  Submodule.starProjection_eq_self_iff.mpr (h hi (Submodule.starProjection_apply_mem _ _))

lemma interaction (h : Antitone P) (i j : ℕ) (x : E) :
    loss P i (loss P j x) = if i = j then loss P i x else 0 := by
  simp only [loss,LinearMap.sub_apply,map_sub]
  rcases lt_trichotomy i j with h' | rfl | h'
  · rw [ite_eq_right h'.ne, earlier h h'.le,earlier h (Nat.le_succ_of_le h'.le),
      earlier h h',earlier h (Nat.succ_le_succ h'.le)]; abel
  · rw [ite_eq_left rfl,nested h le_rfl,earlier h (Nat.le_succ _),
      nested h (Nat.le_succ _),nested h le_rfl,sub_self,sub_zero]
  rw [ite_eq_right h'.ne',nested h h'.le,nested h h',
    nested h (Nat.le_succ_of_le h'.le),nested h (Nat.succ_le_succ h'.le)]; abel

lemma loss_symm (P : ℕ → Submodule ℝ E) (i : ℕ) (x y : E) :
    ⟪loss P i x,y⟫ = ⟪x,loss P i y⟫ := by
  simp only [loss,LinearMap.sub_apply,inner_sub_left,inner_sub_right,symm P]

lemma orthogonal (h : Antitone P) (i j : ℕ) (x y : E) :
    ⟪loss P i x,loss P j y⟫ = if i = j then ⟪x,loss P i y⟫ else 0 := by
  rw [loss_symm,interaction h]
  split <;> simp

lemma total (P : ℕ → Submodule ℝ E) (n : ℕ) (x : E) :
    ∑ i : Fin n, loss P i x = proj P 0 x - proj P n x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => loss P i x)]
  simp only [loss,LinearMap.sub_apply]
  exact sum_range_sub' (fun i => proj P i x) _

lemma sign (h : Antitone P) (n : ℕ) :
    Family (fun i : Fin n => loss P i) 1 := by
  intro x u hu
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg x)
  rw [← real_inner_self_eq_norm_sq]
  have hd (i : ℕ) : 0 ≤ ⟪x,loss P i x⟫ := by
    have hh := orthogonal h i i x x
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq] at hh
    exact hh ▸ sq_nonneg _
  calc
    _ = ∑ i : Fin n, (u i)^2*⟪x,loss P i x⟫ := by
      simp only [combine,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
        orthogonal h,Fin.val_inj,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,sq,
        mul_assoc]
    _ ≤ ∑ i : Fin n, ⟪x,loss P i x⟫ := sum_le_sum fun i _ =>
      mul_le_of_le_one_left (hd _) (by nlinarith [sq_abs (u i),hu i,abs_nonneg (u i)])
    _ ≤ _ := by
      rw [← inner_sum,total,inner_sub_right]
      have hp : 0 ≤ ⟪x,proj P n x⟫ := by
        rw [← nested h (le_refl n) x,← symm P]
        rw [real_inner_self_eq_norm_sq]; positivity
      rw [sq]
      exact (sub_le_self _ hp).trans ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (small _ _ _) (norm_nonneg _)))

lemma past (P : ℕ → Submodule ℝ E) (n k : ℕ) (hk : k ≤ n) (x : E) :
    (∑ i : Fin n, if i.val < k then loss P i x else 0) = proj P 0 x - proj P k x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then loss P i x else 0),← sum_filter,
    show (range n).filter (fun i => i < k) = range k by ext; simp; omega]
  exact sum_range_sub' (fun i => proj P i x) _

variable {D : E →ₗ[ℝ] E} {B : ℝ}

lemma past_bound (h : Antitone P) (hd : ∀ x, ‖D x‖ ≤ B * ‖x‖)
    (hb : 0 ≤ B) (hl : n ≤ 2^l) (u : ℕ → ℝ) (hu : Test u) (x y : E) (e : ℕ)
    (he : e ≤ 1) :
    ∑ i : Fin n, u i * ⟪D (loss P i x), proj P (i.val+e) y⟫ ≤
      (l+2)*(B * ‖x‖ * ‖y‖) := by
  have happy (x' y' : E) (hx : ‖x'‖ ≤ ‖x‖) (hy : ‖y'‖ ≤ ‖y‖) :
      ⟪D x',y'⟫ ≤ B * ‖x‖ * ‖y‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul ((hd _).trans (by gcongr)) hy
      (norm_nonneg _) (by positivity))
  have hc (z : E) (r : ℕ → ℝ) (hr : Test r) :
      ‖combine r (fun i : Fin n => loss P i z)‖ ≤ ‖z‖ := by
    simpa only [one_mul] using sign h n z r hr
  let f (p : Fin n × Fin n) := -(u p.1 * ⟪D (loss P p.1 x),loss P p.2 y⟫)
  have hrect : Bound univ (fun p : Fin n × Fin n => p.2.val)
      (fun p => p.1.val+e) f (B * ‖x‖ * ‖y‖) := by
    intro r s hr hs
    have ht : Test (fun i => -(u i*s (i+e))) := by
      intro i; rw [abs_neg]; exact join hu (b:=fun j => s (j+e)) (fun _ => hs _) i
    refine le_trans (le_of_eq ?_) (happy _ _ (hc x _ ht) (hc y r hr))
    simp only [combine,map_sum,map_smul,Fintype.sum_prod_type,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,f]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hh := strict hrect (l+1)
    (fun p _ => by have := p.2.isLt; rw [pow_succ]; omega)
    (fun p _ => by have := p.1.isLt; rw [pow_succ]; omega)
  have h₀ := happy _ _ (hc x u hu) (small P 0 y)
  refine le_trans (le_of_eq ?_) ((add_le_add h₀ hh).trans_eq (by push_cast; ring))
  rw [Fintype.sum_prod_type]
  simp only [combine,map_sum,map_smul,sum_inner,real_inner_smul_left,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hi : i.val+e ≤ n := by omega
  have hp := past P n _ hi y
  have hy := congrArg (fun z => -(u i * ⟪D (loss P i x),z⟫)) hp
  simp only [inner_sum,inner_sub_right,mul_sum,← sum_neg_distrib] at hy
  have eq : ∑ j : Fin n, (if j.val < i.val+e then f (i,j) else 0) =
      -(u i * (⟪D (loss P i x),proj P 0 y⟫ - ⟪D (loss P i x),proj P (i.val+e) y⟫)) := by
    rw [← hy]
    exact sum_congr rfl fun j _ => by unfold f; split <;> simp
  rw [eq]
  ring

noncomputable def pulse (P : ℕ → Submodule ℝ E) (D : E →ₗ[ℝ] E) (i : ℕ) :=
  (proj P i).comp (D.comp (proj P i)) -
    (proj P (i+1)).comp (D.comp (proj P (i+1)))

lemma split (P : ℕ → Submodule ℝ E) (hs : D.IsSymmetric) (i : ℕ) (x y : E) :
    ⟪pulse P D i x,y⟫ =
      ⟪D (loss P i x),proj P i y⟫ + ⟪D (loss P i y),proj P (i+1) x⟫ := by
  simp only [pulse,loss,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,inner_sub_left,symm]
  rw [hs (proj P i y),hs (proj P (i+1) y),real_inner_comm _ (proj P i y),
    real_inner_comm _ (proj P (i+1) y)]
  ring

lemma bound (h : Antitone P) (hs : D.IsSymmetric) (hd : ∀ x, ‖D x‖ ≤ B * ‖x‖)
    (hb : 0 ≤ B) (hl : n ≤ 2^l) :
    Family (fun i : Fin n => pulse P D i) (2*(l+2)*B) := by
  intro x u hu
  let y := combine u (fun i : Fin n => pulse P D i x)
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with h'|h'
  · rw [← h']; positivity
  apply le_of_mul_le_mul_right _ h'
  rw [← sq,← real_inner_self_eq_norm_sq]
  have ha := past_bound h hd hb hl u hu x y 0 (by decide)
  have hb' := past_bound h hd hb hl u hu y x 1 (by decide)
  refine le_trans (le_of_eq ?_) ((add_le_add ha hb').trans_eq (by ring))
  conv_lhs => lhs; unfold y combine
  simp only [sum_inner,real_inner_smul_left,split P hs,mul_add,sum_add_distrib,Nat.add_zero]

lemma contained (h : Antitone P) {i j : ℕ} (hi : i ≤ j) (x : E) :
    pulse P D j (proj P i x) = pulse P D j x := by
  simp only [pulse,LinearMap.sub_apply,LinearMap.comp_apply,nested h hi,
    nested h (Nat.le_succ_of_le hi)]

lemma image (h : Antitone P) {i j : ℕ} (hi : i ≤ j) (x : E) :
    proj P i (pulse P D j x) = pulse P D j x := by
  simp only [pulse,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,earlier h hi,
    earlier h (Nat.le_succ_of_le hi)]

end LongTails.Proofs.PowerMarginDrops
