import LongTails.Proofs.PowerMarginReceipt
import LongTails.Proofs.PowerMarginAmplify
import LongTails.Proofs.PowerMarginPacking

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginDual

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginReserve PowerMarginAmplify PowerMarginPacking

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} (S : Shelf F V)

noncomputable def latent (x : E) := LinearMap.adjoint S.J.toLinearMap x

omit [MeasurableSpace E] [BorelSpace E] in
lemma coord (v : V) (x : E) : ⟪v,latent S x⟫ = ⟪S.J v,x⟫ :=
  LinearMap.adjoint_inner_right _ _ _

lemma prior : MemLp (latent S) 2 (stdGaussian E) :=
  (LinearMap.adjoint S.J.toLinearMap).toContinuousLinearMap.comp_memLp'
    IsGaussian.memLp_two_id

lemma pair {k : ℕ} (hk : k ≤ n) (t : Tape n) (u v : V) :
    (∫ x, F.likelihood k t x * (⟪u,latent S x⟫ * ⟪v,latent S x⟫) ∂stdGaussian E) =
      weight F k t * ⟪u,v⟫ +
      ∫ x, F.likelihood k t x * (⟪u,latent S x⟫ * ⟪v,S.row k t x⟫) ∂stdGaussian E := by
  let p := F.post k hk t
  let f := fun x => F.likelihood k t x * ⟪S.J u,x⟫
  let H := fun x => F.likelihood k t x • innerSL ℝ (S.J u) + ⟪S.J u,x⟫ • p.D x
  have hd (x : E) : HasFDerivAt f (H x) x := (p.hd x).mul (innerSL ℝ (S.J u)).hasFDerivAt
  have he (x : E) : H x (S.J v) = F.likelihood k t x * ⟪u,v⟫ +
      F.likelihood k t x * (⟪u,latent S x⟫ * ⟪v,S.row k t x⟫) := by
    change F.likelihood k t x * ⟪S.J u,S.J v⟫ + ⟪S.J u,x⟫ *
      (F.likelihood k t x * ⟪F.signal k t x,S.J v⟫) = _
    rw [S.J.inner_map_map,coord,real_inner_comm _ v,S.compress]; ring
  have ht (x : E) : ⟪S.J v,x⟫ * f x = F.likelihood k t x *
      (⟪u,latent S x⟫ * ⟪v,latent S x⟫) := by unfold f; rw [coord,coord]; ring
  have hi : Integrable (F.likelihood k t) (stdGaussian E) := p.int
  have h₁ := weighted F (((prior S).const_inner u).integrable_mul ((S.nice k t).const_inner v)) k hk t
  have h₂ := weighted F (((prior S).const_inner u).integrable_mul ((prior S).const_inner v)) k hk t
  have h₃ := weighted F (((prior S).const_inner u).integrable (by norm_num)) k hk t
  have hs := PowerMarginStein.stein (S.J v) hd
    (by simpa only [f,coord] using h₃)
    (by simp_rw [he]; exact (hi.mul_const _).add h₁)
    (by simp_rw [ht]; exact h₂)
  simp_rw [he,ht] at hs
  simp only [Pi.mul_apply] at h₁
  rw [← hs,integral_add (hi.mul_const _) h₁,integral_mul_const]
  rfl

lemma piece {k : ℕ} (hk : k ≤ n) (t : Tape n)
    (D G : V →ₗ[ℝ] V) {q : E → V} (hq : MemLp q 2 (stdGaussian E)) :
    (∫ x, F.likelihood k t x * ⟪D (latent S x),G (q x)⟫ ∂stdGaussian E) =
    ∑ j, ∫ x, F.likelihood k t x *
      (⟪LinearMap.adjoint D (basis V j),latent S x⟫ *
       ⟪LinearMap.adjoint G (basis V j),q x⟫) ∂stdGaussian E := by
  have ht (j : Fin (finrank ℝ V)) (_ : j ∈ univ) := weighted F
    (((prior S).const_inner (LinearMap.adjoint D (basis V j))).integrable_mul
      (hq.const_inner (LinearMap.adjoint G (basis V j)))) k hk t
  simp only [Pi.mul_apply] at ht
  rw [← integral_finsetSum _ ht]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← mul_sum]
  simp only [LinearMap.adjoint_inner_left]
  simp_rw [real_inner_comm (D (latent S x)) _]
  rw [(basis V).sum_inner_mul_inner]

lemma match_inner {k : ℕ} (hk : k ≤ n) (t : Tape n) (D G : V →ₗ[ℝ] V) :
    (∫ x, F.likelihood k t x * ⟪D (latent S x),G (latent S x)⟫ ∂stdGaussian E) =
    weight F k t * (∑ j, ⟪LinearMap.adjoint D (basis V j),LinearMap.adjoint G (basis V j)⟫) +
    ∫ x, F.likelihood k t x * ⟪D (latent S x),G (S.row k t x)⟫ ∂stdGaussian E := by
  rw [piece S hk t D G (prior S),piece S hk t D G (S.nice k t),mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => pair S hk t _ _


noncomputable def draw (D : Tape n → V →ₗ[ℝ] V) := applyOp D (fun _ => latent S)

lemma draw_nice (D : Tape n → V →ₗ[ℝ] V) : Nice (draw S D) :=
  PowerMarginAmplify.nice D (fun _ => prior S)

omit [MeasurableSpace E] [BorelSpace E] in
lemma draw_past {k : ℕ} {D : Tape n → V →ₗ[ℝ] V} (hd : Past k D) :
    Past k (draw S D) := by
  intro t u h
  funext x
  unfold draw applyOp
  rw [hd _ _ h]

lemma match_pack {k : ℕ} (hk : k ≤ n) {D G : Tape n → V →ₗ[ℝ] V}
    (hd : Past k D) (hg : Past k G) :
    ⟪pack F (draw S D),pack F (draw S G)⟫ =
      ⟪enlist F D,enlist F G⟫ + ⟪pack F (draw S D),pack F (applyOp G (S.row k))⟫ := by
  have hp : Past k (applyOp G (S.row k)) := by
    intro t u h
    funext x
    unfold applyOp
    rw [S.seen_row k _ _ h,hg _ _ h]
  let r := fun t => ∑ j, ⟪LinearMap.adjoint (D t) (basis V j),LinearMap.adjoint (G t) (basis V j)⟫
  have hr : Past k (fun t => fun _ : E => r t) := by
    intro t u h
    dsimp only [r]
    rw [hd _ _ h,hg _ _ h]
  have he := early F hk (fun t => integrable_const _) hr
  simp only [integral_mul_const] at he
  rw [inner_at F hk (draw_nice S D) (draw_nice S G) (draw_past S hd) (draw_past S hg),
    entries,inner_at F hk (draw_nice S D) (PowerMarginAmplify.nice G (S.nice k))
      (draw_past S hd) hp]
  change _ = (∑ t, weight F n t * r t) + _
  unfold weight
  rw [he,← sum_add_distrib]
  exact sum_congr rfl fun t _ => match_inner S hk t (D t) (G t)

noncomputable def strike (i : Fin n) := pack F (shock F i (S.cool i))

lemma cut_row (j : Fin n) (D : Tape n → V →ₗ[ℝ] V)
    (hd : ∀ t x, D t (proj (S.space t) j x) = D t x) :
    pack F (applyOp D (S.row (j.val+1))) =
    ∑ i : Fin n, if i ≤ j then liftOp E D (strike S i) else 0 := by
  let b (i : Fin n) := if i ≤ j then shock F i (S.cool i) else 0
  have hb (i : Fin n) (_ : i ∈ univ) : Nice (b i) := by
    unfold b
    split
    · exact shock_nice F i _
    exact fun _ => MemLp.zero
  have he : applyOp D (S.row (j.val+1)) = applyOp D (∑ i, b i) := by
    funext t x
    simp only [applyOp,Shelf.row,Finset.sum_apply,map_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ≤ j
    · simp only [b,ite_eq_left hi,ite_eq_left (show i.val < j.val+1 by omega),
        shock,Shelf.cool,map_smul]
      have hx := hd t (proj (S.space t) i (S.a i t))
      rw [PowerMarginDrops.nested (S.nested t) hi,hd] at hx
      rw [hx]
    simp [b,hi,show ¬ i.val < j.val+1 by omega]
  have hz : pack F (0 : Tape n → E → V) = 0 := by
    have h := square F (show Nice (0 : Tape n → E → V) from fun _ => MemLp.zero)
    simpa using h
  rw [he,← action F D (Nice.sum univ hb),sum_pack F _ hb,map_sum]
  apply sum_congr rfl
  intro i _
  unfold b
  split
  · rfl
  rw [hz,map_zero]


lemma adaptive {l : ℕ} (hl : n ≤ 2^l) {D : Fin n → Tape n → V →ₗ[ℝ] V}
    {A B C : ℝ} (hb : 0 ≤ B)
    (hp : ∀ i : Fin n, Past (i.val+1) (D i))
    (hd : ∀ i t x, D i t (proj (S.space t) i x) = D i t x)
    (ha : Checked (strike S) A) (hc : Checked (fun i => enlist F (D i)) C)
    (hf : ∀ t, Family (fun i => D i t) B) :
    Checked (fun i => pack F (draw S (D i))) (C + (2*l+1)*((l+1)*(B*A))) := by
  refine impulse hl (ha.operator hl (amplify hb hf) hb) hc ?_
  intro i j hij
  have hp' := (hp i).mono (Nat.succ_le_succ hij)
  rw [match_pack S j.isLt hp' (hp j),cut_row S j _ (hd j)]

lemma force {l : ℕ} (hl : n ≤ 2^l) {D : Fin n → Tape n → V →ₗ[ℝ] V}
    {B r M : ℝ} (hb : 0 ≤ B)
    (hp : ∀ i : Fin n, Past (i.val+1) (D i))
    (hd : ∀ i t x, D i t (proj (S.space t) i x) = D i t x)
    (hm : ∀ i, ‖strike S i‖^2 ≤ M)
    {U : Tape n → Submodule ℝ V} (hu : ∀ i t x, D i t x ∈ U t)
    (hr : ∑ t, weight F n t * finrank ℝ (U t) ≤ r)
    (hf : ∀ t, Family (fun i => D i t) B) :
    Checked (fun i => pack F (draw S (D i)))
      (B*√r + (2*l+1)*((l+1)*(B*√(n*M)))) :=
  adaptive S hl hb hp hd (martingale F S.cool_known M hm) (weighed F hb hf hu hr) hf

end LongTails.Proofs.PowerMarginDual
