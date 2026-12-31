import LongTails.Proofs.PowerMarginDual

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginOverhang

open PowerMarginDual PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} (S : Shelf F V)

variable {P : ℕ → Submodule ℝ V} {D : V →ₗ[ℝ] V}

lemma released (h : Antitone P) {i k : ℕ} (hi : i+1 ≤ k) (x : V) :
    loss P i x ∈ (P k)ᗮ := by
  apply Submodule.orthogonal_le (h hi)
  have ha := (P (i+1)).sub_starProjection_mem_orthogonal (proj P i x)
  change proj P i x - proj P (i+1) (proj P i x) ∈ (P (i+1))ᗮ at ha
  rw [nested h (Nat.le_succ _)] at ha
  exact ha

lemma support (h : Antitone P) {i k : ℕ} (hi : i+1 ≤ k) (x : V) :
    pulse P D i x ∈ (P k)ᗮ ⊔ Submodule.map D (P k)ᗮ := by
  have he : pulse P D i x = D (loss P i x) -
      ((D (proj P i x) - proj P i (D (proj P i x))) -
       (D (proj P (i+1) x) - proj P (i+1) (D (proj P (i+1) x)))) := by
    simp only [pulse,loss,LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
    abel
  rw [he]
  apply Submodule.sub_mem
  · exact (le_sup_right : Submodule.map D (P k)ᗮ ≤ (P k)ᗮ ⊔ _) ⟨_,released h hi x,rfl⟩
  apply (le_sup_left : (P k)ᗮ ≤ (P k)ᗮ ⊔ Submodule.map D (P k)ᗮ)
  exact Submodule.sub_mem _ (Submodule.orthogonal_le (h (Nat.le_of_succ_le hi))
    ((P i).sub_starProjection_mem_orthogonal _)) (Submodule.orthogonal_le (h hi)
    ((P (i+1)).sub_starProjection_mem_orthogonal _))

lemma dim (U : Submodule ℝ V) (D : V →ₗ[ℝ] V) :
    finrank ℝ (U ⊔ Submodule.map D U : Submodule ℝ V) ≤ 2 * finrank ℝ U := by
  rw [two_mul]
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (Submodule.finrank_map_le D U) _)

noncomputable def wave (D : Tape n → V →ₗ[ℝ] V) (i : Fin n) (t : Tape n) :=
  pulse (S.space t) (D t) i

def Frozen (D : Tape n → V →ₗ[ℝ] V) :=
  ∀ k t u, Same k t u → ∀ x ∈ S.known k t, D t x = D u x

omit [BorelSpace E] in
lemma identical {k : ℕ} {t u : Tape n} (h : Same k t u) (x : V) :
    proj (S.space t) k x = proj (S.space u) k x :=
  congrArg (fun U : Submodule ℝ V => U.starProjection x) (S.online _ _ _ h)

variable {G : Tape n → V →ₗ[ℝ] V}

lemma history (hg : ∀ t, (G t).IsSymmetric) (hp : Frozen S G) (i : Fin n) :
    Past (i.val+1) (wave S G i) := by
  intro t u h
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  have hv (z : V) : G t (loss (S.space t) i z) = G u (loss (S.space u) i z) := by
    have hm := Submodule.orthogonal_le (S.larger t (i.val+1))
    rw [Submodule.orthogonal_orthogonal] at hm
    rw [hp _ _ _ h _ (hm (released (S.nested t) le_rfl _))]
    simp only [loss,LinearMap.sub_apply,identical S h,identical S (h.mono (Nat.le_succ i.val))]
  rw [wave,wave,PowerMarginDrops.split _ (hg t),PowerMarginDrops.split _ (hg u),hv,hv,
    identical S h,identical S (h.mono (Nat.le_succ i.val))]

lemma oscillation {l : ℕ} (hl : n ≤ 2^l) {B r M : ℝ} (hb : 0 ≤ B)
    (hg : ∀ t, (G t).IsSymmetric) (hp : Frozen S G)
    (hd : ∀ t x, ‖G t x‖ ≤ B*‖x‖)
    (hm : ∀ i, ‖strike S i‖^2 ≤ M)
    (hr : ∑ t, weight F n t * finrank ℝ (S.space t n)ᗮ ≤ r) :
    let C := 2*(l+2)*B
    Checked (fun i => pack F (draw S (wave S G i)))
      (C*√(2*r) + (2*l+1)*((l+1)*(C*√(n*M)))) := by
  let U := fun t => (S.space t n)ᗮ ⊔ Submodule.map (G t) (S.space t n)ᗮ
  refine force S hl (by positivity) (history S hg hp)
    (fun i t x => contained (S.nested t) le_rfl x) hm
    (U:=U) (fun i t x => support (S.nested t) i.isLt x) ?_
    (fun t => PowerMarginDrops.bound (S.nested t) (hg t) (hd t) hb hl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast dim _ _) (alive F n le_rfl t).le

end LongTails.Proofs.PowerMarginOverhang
