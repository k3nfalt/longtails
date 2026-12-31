import LongTails.Proofs.PowerMarginHinge

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSignal

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

open PowerMarginTally


open PowerMarginTriangle PowerMarginQuartic

variable {l : ℕ} {K G Q W B : ℝ}

open PowerMarginBand PowerMarginDual PowerMarginSpin.Auxiliary
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  (T : Shelf F U) {d : Fin n → Tape n → U}

noncomputable def testVal (T : Shelf F U) (d : Fin n → Tape n → U)
    (i : Fin n) (t : Tape n) (x : E) :=
  ⟪d i t,Auxiliary.residual T (i.val+1) t x⟫

def Visible (d : Fin n → Tape n → U) :=
  ∀ i : Fin n, Past (i.val+1) (d i)

lemma test_nice (d : Fin n → Tape n → U) (i : Fin n) : Nice (testVal T d i) :=
  fun t => (regular T _ t).const_inner _

omit [BorelSpace E] [MeasurableSpace E] in
lemma test_past (hd : Visible d) (i : Fin n) : Past (i.val+1) (testVal T d i) := by
  intro t u he
  funext x
  unfold testVal Auxiliary.residual
  rw [hd i _ _ he,T.seen_row _ _ _ he]

variable {j : ℕ}

lemma initial (hj : j ≤ n) (t : Tape n) (u v : U) :
    (∫ x, F.likelihood j t x * (⟪v,Auxiliary.residual T j t x⟫*⟪u,latent T x⟫)
      ∂stdGaussian E) = weight F j t * ⟪u,v⟫ := by
  have hh : Flow (T.J v) (fun x => ⟪u,latent T x⟫) (fun _ => ⟪u,v⟫) := by
    simp_rw [PowerMarginDual.coord]
    exact (Flow.linear _ (innerSL ℝ (T.J u))).eq fun _ => T.J.inner_map_map u v
  rw [against T v hj t hh ((prior T).const_inner _) (integrable_const _),integral_mul_const]
  rfl

lemma mark (ha : 0 < F.m.a) (hj : j ≤ n) (k : Fin n) (t : Tape n) (v : U) :
    (∫ x, F.likelihood j t x * (⟪v,Auxiliary.residual T j t x⟫*F.mark k t x)
      ∂stdGaussian E) =
    (∫ x, F.likelihood j t x * curvature F k t x ∂stdGaussian E) * ⟪T.a k t,v⟫ := by
  have hh : Flow (T.J v) (F.mark k t)
      (fun x => curvature F k t x * ⟪T.a k t,v⟫) := by
    rw [T.ha]
    exact scan (ridge (T.J v) (F.v k t) (F.b k t)) (grade_diff F.m (polar (t k)))
  rw [against T v hj t hh (PowerMarginDrift.nice F k t)
    ((curved ha k t).int.mul_const _)]
  simp_rw [← mul_assoc,integral_mul_const]

noncomputable def reach (T : Shelf F U) (d : Fin n → Tape n → U)
    (k i : Fin n) (t : Tape n) :=
  if k ≤ i then ⟪T.a k t,d i t⟫ else 0

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ U] in
lemma reach_past (hd : Visible d) (k i : Fin n) : Past (i.val+1) (reach T d k i) := by
  intro t u he
  unfold reach
  split
  · rename_i hki
    rw [hd i _ _ he,T.now _ _ _ (he.mono (by omega))]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
lemma expand (d : Fin n → Tape n → U) (i : Fin n) (t : Tape n) (x : E) :
    testVal T d i t x = ⟪d i t,latent T x⟫ - ∑ k, F.mark k t x * reach T d k i t := by
  rw [testVal,Auxiliary.residual,inner_sub_right,Shelf.row,inner_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  unfold reach
  split_ifs <;> first | omega | simp [real_inner_smul_right,real_inner_comm]

end LongTails.Proofs.PowerMarginSignal
open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSignal

open PowerMarginForest PowerMarginPrefix PowerMarginFibre PowerMarginReserve PowerMarginDrops
  PowerMarginFrame PowerMarginResponse PowerMarginSpin PowerMarginFlow

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} {S : Shelf F V} (Z : Auxiliary S)
  {r w b : ℝ}

open PowerMarginMellin PowerMarginSpin.Auxiliary PowerMarginRail PowerMarginBlocks
  PowerMarginWeave PowerMarginLamp PowerMarginAxle PowerMarginImpulse

variable {h : ℝ} {D : Fin n → Tape n → V →ₗ[ℝ] V}

open PowerMarginTally


open PowerMarginTriangle PowerMarginQuartic

variable {l : ℕ} {K G Q W B : ℝ}

open PowerMarginBand PowerMarginDual PowerMarginSpin.Auxiliary
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  (T : Shelf F U) {d : Fin n → Tape n → U}

lemma local_cross (ha : 0 < F.m.a) (d : Fin n → Tape n → U) (i j : Fin n) (hij : i ≤ j)
    (t : Tape n) :
    (∫ x, F.likelihood (j.val+1) t x * ⟪testVal T d i t x,testVal T d j t x⟫
      ∂stdGaussian E) =
    weight F (j.val+1) t * ⟪d i t,d j t⟫ -
      ∑ k, (∫ x, F.likelihood (j.val+1) t x * curvature F k t x ∂stdGaussian E) *
        reach T d k i t * reach T d k j t := by
  let L := F.likelihood (j.val+1) t
  let y := testVal T d j t
  have hy := test_nice T d j t
  have hx := weighted F (hy.integrable_mul
    (show MemLp (fun x => ⟪d i t,latent T x⟫) 2 (stdGaussian E) from
      (prior T).const_inner _)) _ j.isLt t
  have hk (k : Fin n) (_ : k ∈ univ) := (weighted F (hy.integrable_mul
    (PowerMarginDrift.nice F k t)) _ j.isLt t).mul_const (reach T d k i t)
  have he (x : E) :
      L x * ⟪testVal T d i t x,testVal T d j t x⟫ =
      L x*(y x*⟪d i t,latent T x⟫) -
      ∑ k, L x*(y x*F.mark k t x)*reach T d k i t := by
    rw [Real.inner_apply,mul_comm (testVal T d i t x),PowerMarginSignal.expand T d i]
    unfold y
    simp_rw [mul_sub,mul_sum,mul_assoc]
  unfold L at he
  simp_rw [he]
  simp only [Pi.mul_apply,Nat.succ_eq_add_one] at hx hk
  unfold y
  rw [integral_sub hx (integrable_finsetSum _ hk),integral_finsetSum _ hk]
  unfold testVal
  rw [initial T j.isLt]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [integral_mul_const,mark T ha j.isLt]
  by_cases h : k ≤ i
  · simp only [reach,ite_eq_left h,ite_eq_left (h.trans hij)]; ring
  simp [reach,h]

end LongTails.Proofs.PowerMarginSignal
