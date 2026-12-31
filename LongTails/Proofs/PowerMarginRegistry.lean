import LongTails.Proofs.PowerMarginExposure
import LongTails.Proofs.PowerMarginCharge

open Real Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRegistry

open PowerMarginLogBook PowerMarginExposure EuclideanGridNet PowerMarginCarrier

variable {n b : ℕ} {A : Point n →L[ℝ] Point n}

noncomputable def demands (x : Fin b → Entry n) (k : ℕ) :=
  ((Finset.univ : Finset (Fin b × Fin b)).filter
    (fun u => u.1.val ≤ k ∧ u.2.val ≤ k)).toList.map fun u => x u.1 - x u.2

noncomputable def history (x : Fin b → Entry n) : ℕ → List (Entry n)
  | 0 => []
  | k+1 => demands x k ++ history x k

lemma visits (x : Fin b → Entry n) (i j : Fin b) :
    x i - x j ∈ history x ((max i j).val+1) := by
  rw [history]
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨(i,j),Finset.mem_toList.mpr
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_max_left i j,le_max_right i j⟩),rfl⟩

lemma source (x : Fin b → Entry n) (k : ℕ) :
    ∀ z ∈ history x k, ∃ i j, x i - x j = z := by
  induction k with
  | zero => simp [history]
  | succ k ih =>
    intro z hz
    rw [history,List.mem_append] at hz
    rcases hz with hz|hz
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz
      exact ⟨_,_,rfl⟩
    exact ih _ hz

lemma prefix_equal {x y : Fin b → Entry n} (k : ℕ) (hxy : ∀ i : Fin b, i.val < k → x i = y i) :
    history x k = history y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [history,history,ih (fun i hi => hxy i (by omega))]
    apply congrArg (· ++ history y k)
    apply List.map_congr_left
    intro u hu
    obtain ⟨_,ha,hb⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
    rw [hxy _ (Nat.lt_succ_of_le ha),hxy _ (Nat.lt_succ_of_le hb)]

lemma longer (x : Fin b → Entry n) {k l : ℕ} (hk : k ≤ l) :
    cold A (history x l) ≤ cold A (history x k) := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih =>
    rw [history]
    exact (PowerMarginExposure.append _ _).trans ih

noncomputable def offset (A : Point n →L[ℝ] Point n) (τ : ℝ) (x : Entry n) :=
  τ⁻¹ • (A x.1 - x.2)

noncomputable def keep (A : Point n →L[ℝ] Point n) (τ : ℝ) (x : Entry n) :=
  if ‖offset A τ x‖ ≤ 1/2 then x else 0

lemma keep_bound (A : Point n →L[ℝ] Point n) (τ : ℝ) (x : Entry n) :
    ‖offset A τ (keep A τ x)‖ ≤ 1 := by
  unfold keep
  split
  · next he => exact he.trans (by norm_num)
  simp [offset]

noncomputable def path (A : Point n →L[ℝ] Point n) (τ : ℝ)
    (x : Fin b → Entry n) (hx : ∀ i, ‖(x i).1‖ ≤ 1) : Path b n (Point n) where
  x i := (keep A τ (x i)).1
  z i := offset A τ (keep A τ (x i))
  P i := (cold A (history (keep A τ ∘ x) (i.val+1))).starProjection.toLinearMap
  x_small i := by unfold keep; split; exact hx i; simp
  z_small i := keep_bound _ _ _
  short i y := Submodule.norm_starProjection_apply_le _ _
  nested i j h y := smaller (longer _ (Nat.succ_le_succ h)) _

lemma stable (A : Point n →L[ℝ] Point n) {τ : ℝ} (ht : 0 < τ)
    (x : Fin b → Entry n) (hx : ∀ i, ‖(x i).1‖ ≤ 1) :
    Stable (path A τ x hx) (1024*τ) := by
  intro i j
  let y := keep A τ ∘ x
  have he := all_bounded (A:=A) _ _ (visits y i j)
  have hu : offset A τ (y i) - offset A τ (y j) =
      τ⁻¹ • (A (y i - y j).1 - (y i - y j).2) := by
    simp only [offset,Prod.fst_sub,Prod.snd_sub,map_sub,← smul_sub,sub_sub_sub_comm]
  refine he.trans ?_
  change 1024*‖A (y i-y j).1 - (y i-y j).2‖ ≤ 1024*τ*‖offset A τ (y i) - offset A τ (y j)‖
  rw [hu,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le]
  field_simp
  exact le_rfl

noncomputable def fromOption (x : Fin b → Entry n) : Option (Fin b) → Entry n
  | none => 0
  | some j => x j

lemma kept (A : Point n →L[ℝ] Point n) (τ : ℝ) (x : Fin b → Entry n) (i : Fin b) :
    ∃ j, fromOption x j = keep A τ (x i) := by
  unfold keep
  split
  · exact ⟨some i,rfl⟩
  exact ⟨none,rfl⟩

noncomputable def assortment (x : Fin b → Entry n) (z : Option (Fin b) × Option (Fin b)) :=
  fromOption x z.1 - fromOption x z.2

open Classical in
lemma restrict {S : Type} [Fintype S] {k N : ℕ} (w : S → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw' : ∑ i, w i = 1) (x : S → (Fin N → Bool) → Fin b → Entry n) (hn : 1 ≤ n)
    (hc : (2:ℝ)^N*((b+1:ℝ)^2)^k * exp (-(n:ℝ)*k/2) ≤ 1/64) :
    ∃ (A : Point n →L[ℝ] Point n) (B : S → Prop), ‖A‖ ≤ 1 ∧
      (∑ i, if B i then w i else 0) ≤ 1/16 ∧ ∀ i, ¬ B i → ∀ t τ l,
        Module.finrank ℝ (cold A (history (keep A τ ∘ x i t) l))ᗮ < k := by
  obtain ⟨A,B,ha,hb,hf⟩ := PowerMarginExposure.choice w hw hw'
    (fun i j => assortment (x i j)) (k:=k) hn (by
      simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_prod,
        Fintype.card_option,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
        Nat.cast_ofNat,sq] using hc)
  refine ⟨A,B,ha,hb,fun i hi t τ l => hf i hi t _ ?_⟩
  intro z hz
  obtain ⟨a,b,rfl⟩ := source _ _ _ hz
  obtain ⟨j,hj⟩ := kept A τ (x i t) a
  obtain ⟨u,hu⟩ := kept A τ (x i t) b
  exact ⟨(j,u),by simp only [assortment,hj,hu,Function.comp_apply]⟩

end LongTails.Proofs.PowerMarginRegistry
