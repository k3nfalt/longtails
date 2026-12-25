import LongTails.Algorithms.StrongGrowthConfidence

open MeasureTheory OracleTemplate

noncomputable section

namespace LongTails.Proofs.StrongGrowthSelection

open LongTails.Algorithms.StrongGrowthConfidence

variable (s : Schedule)

lemma slots {a : Fin s.rounds → Bool}
    (ha : s.size ≤ (Finset.univ.filter (fun i => a i = true)).card) :
    Function.Injective (s.slot a) ∧ ∀ j, a (s.slot a j) = true := by
  let F := Finset.univ.filter (fun i => a i = true)
  have h (j : Fin s.size) : j.val < F.card := j.isLt.trans_le ha
  have he (j : Fin s.size) : s.slot a j = F.orderEmbOfFin rfl ⟨j.val, h j⟩ := by
    unfold Schedule.slot
    exact dite_eq_left (h j)
  constructor
  · intro i j hij
    rw [he, he] at hij
    exact Fin.ext (congrArg (@Fin.val F.card) ((F.orderEmbOfFin rfl).injective hij))
  · intro j
    rw [he]
    exact (Finset.mem_filter.mp (F.orderEmbOfFin_mem rfl _)).2

lemma missed {a : Fin s.rounds → Bool}
    (ha : s.size ≤ (Finset.univ.filter (fun i => a i = true)).card)
    (Bad : Fin s.rounds → Prop) [DecidablePred Bad]
    (w : ℝ) (hb : ((Finset.univ.filter Bad).card : ℝ) <
      max (s.n : ℝ) (s.size * Real.exp (-w))) :
    (s.law : Measure s.Seed).real {τ | ∀ i, Bad (s.slot a (s.rank τ i))} ≤
      Real.exp (-(s.n * w)) := by
  classical
  have hinj := (slots s ha).1
  let F := Finset.univ.filter Bad
  let U := Finset.univ.filter fun j => Bad (s.slot a j)
  have hu : U.card ≤ F.card := Finset.card_le_card_of_injOn (s.slot a)
    (fun _ hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
    hinj.injOn
  rcases lt_max_iff.mp hb with h|h
  · have h0 : {τ : s.Seed | ∀ i, Bad (s.slot a (s.rank τ i))} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro τ hτ
      let ι := fun j : Fin s.n => s.rank τ (Fin.castAdd s.n j)
      have hv (j : Fin s.n) : (ι j).val = j.val := by simp [ι, Schedule.rank]
      have hi : Function.Injective ι := by
        intro i j he
        exact Fin.ext (by rw [← hv i, ← hv j, he])
      have hle : (Finset.univ : Finset (Fin s.n)).card ≤ U.card :=
        Finset.card_le_card_of_injOn ι
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ (Fin.castAdd s.n j)⟩) hi.injOn
      rw [Finset.card_univ, Fintype.card_fin] at hle
      exact (not_le_of_gt h) (Nat.cast_le.mpr (hle.trans hu))
    rw [h0, measureReal_empty]
    positivity
  let _ : Nonempty (Fin s.size) := ⟨⟨0, s.size_pos⟩⟩
  let μ := (PMF.uniformOfFintype (Fin s.size)).toMeasure
  let D := {j | Bad (s.slot a j)}
  have hp : μ.real D ≤ Real.exp (-w) := by
    have hc : Fintype.card D = U.card := by simp [D, U, Fintype.card_subtype]
    have hs := s.size_pos
    rw [measureReal_def, PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete,
      hc, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      div_le_iff₀ (by positivity), mul_comm]
    exact (Nat.cast_le.mpr hu).trans h.le
  have hs : {τ : s.Seed | ∀ i, Bad (s.slot a (s.rank τ i))} ⊆ Set.pi Set.univ
      (fun _ : Fin s.n => D) := by
    intro τ hτ i _
    have h := hτ (Fin.natAdd s.n i)
    simpa only [D, Set.mem_ofPred_eq, Schedule.rank, Fin.addCases_right] using h
  refine (measureReal_mono hs).trans ?_
  change (Measure.pi fun _ : Fin s.n => μ).real _ ≤ _
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_neg, Real.exp_nat_mul]
  exact pow_le_pow_left₀ measureReal_nonneg hp _

lemma check_output {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hε : 0 < s.ε) (y : Fin s.width → E) (v : Fin s.width → Fin s.test → E) (G : E → E)
    (hok : ∃ i, ‖G (y i)‖ ≤ s.ε / 2)
    (ht : ∀ i, ‖estimate s.ε (s.n * s.k) s.b (v i) - G (y i)‖ ≤ (‖G (y i)‖ + s.ε / 64) / 16) :
    ‖G (output s y v)‖ ≤ s.ε := by
  let a := fun i => estimate s.ε (s.n * s.k) s.b (v i)
  let p := fun i => decide (‖a i‖ ≤ 3 * s.ε / 4)
  have hex : ∃ i, p i = true := by
    obtain ⟨i, hi⟩ := hok
    refine ⟨i, decide_eq_true ?_⟩
    have h := ht i
    change ‖a i - G (y i)‖ ≤ _ at h
    linarith [norm_le_norm_sub_add (a i) (G (y i))]
  have hp : p (s.accepted p) = true := by
    rw [Schedule.accepted, dite_eq_left hex]
    exact hex.choose_spec
  let j := s.accepted p
  have ha : ‖a j‖ ≤ 3 * s.ε / 4 := of_decide_eq_true hp
  have h := norm_le_norm_sub_add (G (y j)) (a j)
  rw [norm_sub_rev] at h
  have hu := ht j
  change ‖a j - G (y j)‖ ≤ _ at hu
  change ‖G (y j)‖ ≤ _
  linarith

end LongTails.Proofs.StrongGrowthSelection
