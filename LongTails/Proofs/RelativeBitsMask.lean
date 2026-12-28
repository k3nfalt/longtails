import LongTails.Proofs.BitBudgetLowerBound

open InnerProductSpace
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeBitsMask

open BitBudgetJets BitBudgetJets.J2 BitBudgetLeaves BitBudgetHard
open BitBudgetInstance BitBudgetStationarity

variable {ι : Type} [Fintype ι] (blk : ι → ℕ) (T : ℕ) (I : Inst ι)
  (a s : ℝ) (x0 x : EuclideanSpace ℝ ι)

noncomputable def base (x : EuclideanSpace ℝ ι) : ℝ :=
  a * (fsum (Finset.range T) (blockJ blk I (coords s x0 x) 0)).v

noncomputable def baseJ (x δ : EuclideanSpace ℝ ι) : J2 :=
  (fsum (Finset.range T) (blockJ blk I (coords s x0 x) (coords s 0 δ))).smul a

lemma base_jet : JetFn (base blk T I a s x0) (baseJ blk T I a s x0) where
  diff := by
    have he : base blk T I a s x0 = fun y => hardFn blk T I a s x0 y -
        a * (mixFrom (stage blk T I (coords s x0 y) 0) (finJ blk T (coords s x0 y) 0) T 0).v := by
      funext y
      change a * _ = a * ((fsum _ _).v + _) - _
      ring
    rw [he]
    exact (d_hard blk T I a s x0).sub ((d_mix blk T I s x0 T 0).const_mul a)
  valid y δ := by
    let p := coords s x0 y
    let v := coords s 0 δ
    have e : (fun t : ℝ => baseJ blk T I a s x0 (y + t • δ) δ) =
        fun t : ℝ => (fsum (Finset.range T) (blockJ blk I (p + t • v) v)).smul a :=
      funext fun t => by unfold baseJ; rw [coords_line]
    rw [e]
    exact Valid.smul a (valid_fsum _ (fun j _ => (Valid.smul (1 / 2) (nJ_valid _ p v)).sub
      (dzJ_valid (qj_valid blk I j p v))))
  val y δ := by
    change a * (∑ j ∈ Finset.range T, (blockJ blk I (coords s x0 y) (coords s 0 δ) j).v) =
      a * (∑ j ∈ Finset.range T, (blockJ blk I (coords s x0 y) 0 j).v)
    congr 1

lemma base_u (j : ℕ) (hq : qv (blockSet blk j) (I.u j) (coords s x0 x) ≤ 1 / 8) :
    base blk T I a s x0 x = base blk T (I.zeroU j) a s x0 x ∧
    gradient (base blk T I a s x0) x = gradient (base blk T (I.zeroU j) a s x0) x := by
  refine ((base_jet blk T I a s x0).ext (base_jet blk T (I.zeroU j) a s x0) x ?_)
  intro η
  let p := coords s x0 x
  let δ := coords s 0 η
  have hne : ∀ i, i ≠ j → (I.zeroU j).u i = I.u i := fun i hi => Function.update_of_ne hi _ _
  have hj : (I.zeroU j).u j = 0 := Function.update_self _ _ _
  have hb : ∀ i, blockJ blk I p δ i = blockJ blk (I.zeroU j) p δ i := by
    intro i
    by_cases hi : i = j
    · subst hi
      unfold blockJ
      rw [dzJ_of_le (q := qj blk I i p δ) (by unfold qj; rw [qJ_v]; exact hq),
        dzJ_of_le (q := qj blk (I.zeroU i) i p δ)
          (by unfold qj; rw [qJ_v, hj, qv_zero]; norm_num)]
    · unfold blockJ qj
      rw [hne i hi]
  exact congrArg (fun b => (fsum (Finset.range T) b).smul a) (funext hb)

noncomputable def center (x : EuclideanSpace ℝ ι) :=
  base blk T I a s x0 x + a * (finJ blk T (coords s x0 x) 0).v

noncomputable def centerJ (x δ : EuclideanSpace ℝ ι) :=
  (baseJ blk T I a s x0 x δ).add ((finJ blk T (coords s x0 x) (coords s 0 δ)).smul a)

lemma center_jet : JetFn (center blk T I a s x0) (centerJ blk T I a s x0) where
  diff := by
    unfold center
    simp only [finJ_v]
    exact (base_jet blk T I a s x0).diff.add (((d_hv s x0 _ _).const_mul 8).const_mul a)
  valid y δ := by
    unfold centerJ
    refine ((base_jet blk T I a s x0).valid y δ).add ?_
    simp only [coords_line]
    exact Valid.smul a (Valid.smul 8 (hJ_valid _ _ _ _))
  val y δ := by rfl

lemma center_u (j : ℕ) (hq : qv (blockSet blk j) (I.u j) (coords s x0 x) ≤ 1 / 8) :
    center blk T I a s x0 x = center blk T (I.zeroU j) a s x0 x ∧
    gradient (center blk T I a s x0) x = gradient (center blk T (I.zeroU j) a s x0) x := by
  obtain ⟨e, e'⟩ := base_u blk T I a s x0 x j hq
  refine ⟨by unfold center; rw [e], ?_⟩
  apply ext_inner_right ℝ
  intro δ
  rw [← (center_jet blk T I a s x0).d_eq, ← (center_jet blk T (I.zeroU j) a s x0).d_eq]
  simp only [centerJ, J2.add, (base_jet blk T I a s x0).d_eq,
    (base_jet blk T (I.zeroU j) a s x0).d_eq, e']

lemma bounds (hI : I.Ok blk T) (ha : 0 < a) (hs : 0 < s) (δ : EuclideanSpace ℝ ι) :
    let M := (hardJ blk T I a s x0 x δ).sub (centerJ blk T I a s x0 x δ)
    |M.v| ≤ 67 * a ∧ |M.d| ≤ 10000 * a * (s⁻¹ * ‖δ‖) ∧
      |M.s| ≤ 2 ^ 39 * a * (s⁻¹ * ‖δ‖) ^ 2 := by
  let p := coords s x0 x
  let v := coords s 0 δ
  let Z := finJ blk T p v
  let M := mixFrom (stage blk T I p v) Z T 0
  have e : (hardJ blk T I a s x0 x δ).sub (centerJ blk T I a s x0 x δ) =
      (M.sub Z).smul a := by
    let b := fsum (Finset.range T) (blockJ blk I p v)
    change ((b.add M).smul a).sub ((b.smul a).add (Z.smul a)) = _
    ext <;> simp only [J2.sub, J2.add, J2.smul] <;> ring
  have hb := bessel blk T v
  rw [show nsq Finset.univ v = (s⁻¹ * ‖δ‖) ^ 2 by rw [mul_pow]; exact nsq_coords s δ] at hb
  have h₁ := nsq_nonneg (workSet blk T) v
  have h₂ := Finset.sum_nonneg (s := Finset.range T) fun i _ => nsq_nonneg (blockSet blk i) v
  have hu : Real.sqrt (nsq (workSet blk T) v) ≤ s⁻¹ * ‖δ‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  have hv' : Real.sqrt (∑ i ∈ Finset.range T, nsq (blockSet blk i) v) ≤ s⁻¹ * ‖δ‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩
  have h := (mixFrom_bound (consts (8 * hv (workSet blk T) 0 p)
    (Real.sqrt (nsq (workSet blk T) v)) (Real.sqrt_nonneg _)) (stage blk T I p v)
    Z T 0 (fun i _ _ => stage_ok hI p v i) (fin_ok blk T p v)).2.1
  have ee : ∀ i, (stage blk T I p v i).a ^ 2 = nsq (blockSet blk i) v :=
    fun i => Real.sq_sqrt (nsq_nonneg _ _)
  simp only [zero_add, ee] at h
  change |M.d| ≤ 56 * Real.sqrt (nsq (workSet blk T) v) +
    9284 * Real.sqrt (∑ i ∈ Finset.range T, nsq (blockSet blk i) v) at h
  obtain ⟨h0, h3⟩ := mix_stage_bound hI p v T 0
  simp only [zero_add] at h3
  obtain ⟨_, h4, h5⟩ := fin_ok blk T p v
  change |Z.d| ≤ 56 * Real.sqrt (nsq (workSet blk T) v) at h4
  change |Z.s| ≤ 311 * Real.sqrt (nsq (workSet blk T) v) ^ 2 at h5
  rw [Real.sq_sqrt h₁] at h5
  have hd : |M.d - Z.d| ≤ 10000 * (s⁻¹ * ‖δ‖) := by
    linarith only [abs_sub M.d Z.d, h, h4, hu, hv', show 0 ≤ s⁻¹ * ‖δ‖ by positivity]
  have hss : |M.s - Z.s| ≤ 2 ^ 39 * (s⁻¹ * ‖δ‖) ^ 2 := by
    change |M.s| ≤ 2 ^ 38 * _ at h3
    linarith only [abs_sub M.s Z.s, h3, h5, hb, h₁, h₂]
  dsimp only
  rw [e]
  change |a * (M.v - Z.v)| ≤ _ ∧ |a * (M.d - Z.d)| ≤ _ ∧ |a * (M.s - Z.s)| ≤ _
  rw [abs_mul, abs_mul a, abs_mul a, abs_of_pos ha]
  have hv0 : |M.v - Z.v| ≤ 67 := by unfold Z; rw [finJ_v]; exact h0
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hv0 ha.le],
    by linarith only [mul_le_mul_of_nonneg_left hd ha.le],
    by linarith only [mul_le_mul_of_nonneg_left hss ha.le]⟩

end LongTails.Proofs.RelativeBitsMask
