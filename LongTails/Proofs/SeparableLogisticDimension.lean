import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticSquare
import LongTails.Proofs.LogisticTargetExecution
import LongTails.Proofs.StartFrame

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticDimension

open LongTails.Setups LongTails.Proofs

abbrev Sq := SeparableLogisticSquare.Params

def square (p : SeparableLogisticLossGD.Params) : Sq := ⟨p.n, p.ε, p.γ, p.R⟩

lemma valid_square {p : SeparableLogisticLossGD.Params} (hp : SeparableLogisticLossGD.spec.valid p) :
    SeparableLogisticSquare.spec.valid (square p) := by
  obtain ⟨h5, _, h⟩ := hp
  exact ⟨h5, h⟩

section Pad

variable {k m : ℕ} (e : Fin k ↪ Fin m)

noncomputable def push (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin m) :=
  ∑ i, x i • EuclideanSpace.single (e i) (1 : ℝ)

noncomputable def pull (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i => w (e i))

lemma inner_push (w : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin k)) :
    ⟪w, push e x⟫ = ⟪pull e w, x⟫ := by
  simp [push, pull, inner_sum, PiLp.inner_apply, mul_comm]

lemma pull_push (x : EuclideanSpace ℝ (Fin k)) : pull e (push e x) = x := by
  ext i
  simp [push, pull, Pi.single_apply, e.injective.eq_iff]

lemma push_norm (x : EuclideanSpace ℝ (Fin k)) : ‖push e x‖ = ‖x‖ := by
  have h := inner_push e (push e x) x
  rw [pull_push, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg x, norm_nonneg (push e x)]

lemma pull_norm (w : EuclideanSpace ℝ (Fin m)) : ‖pull e w‖ ≤ ‖w‖ := by
  have h := real_inner_le_norm w (push e (pull e w))
  rw [inner_push, real_inner_self_eq_norm_sq, push_norm] at h
  nlinarith [norm_nonneg w, norm_nonneg (pull e w)]

noncomputable def pad : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun := push e
  map_add' x y := by simp [push, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [push, Finset.smul_sum, smul_smul]
  norm_map' := push_norm e

noncomputable def pullL : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun := pull e
  map_add' x y := by ext i; simp [pull]
  map_smul' c x := by ext i; simp [pull]

end Pad

section Gap

variable {ι E F : Type*} [Finite ι] [Nonempty ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def gap (z : ι → E) : ℝ := ⨆ u : {u : E // ‖u‖ = 1}, ⨅ i, ⟪u.val, z i⟫

lemma gap_bdd (z : ι → E) :
    BddAbove (Set.range fun u : {u : E // ‖u‖ = 1} => ⨅ i, ⟪u.val, z i⟫) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨‖z i‖, ?_⟩
  rintro _ ⟨u, rfl⟩
  refine (ciInf_le (Set.finite_range _).bddBelow i).trans ?_
  have := real_inner_le_norm u.val (z i)
  rw [u.2, one_mul] at this
  exact this

lemma gap_le (z : ι → E) (z' : ι → F) (A : E → F) (hA : ∀ u, ‖A u‖ ≤ ‖u‖)
    (h : ∀ u i, ⟪u, z i⟫ = ⟪A u, z' i⟫) (hpos : 0 < gap z) : gap z ≤ gap z' := by
  have hne : Nonempty {u : E // ‖u‖ = 1} := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [gap] at hpos
  apply le_of_forall_lt
  intro c hc
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup (show max c 0 < gap z from max_lt hc hpos)
  have hval : (⨅ i, ⟪u.val, z i⟫) = ⨅ i, ⟪A u.val, z' i⟫ := by simp only [h]
  rw [hval] at hu
  have hpos' : 0 < ⨅ i, ⟪A u.val, z' i⟫ := (le_max_right c 0).trans_lt hu
  have ha : A u.val ≠ 0 := by
    intro h0
    simp [h0] at hpos'
  have hr : 0 < ‖A u.val‖ := norm_pos_iff.mpr ha
  have hr1 : ‖A u.val‖ ≤ 1 := (hA u.val).trans u.2.le
  let v : {v : F // ‖v‖ = 1} := ⟨‖A u.val‖⁻¹ • A u.val, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']⟩
  have hv : (⨅ i, ⟪v.val, z' i⟫) = ‖A u.val‖⁻¹ * ⨅ i, ⟪A u.val, z' i⟫ := by
    rw [Real.mul_iInf_of_nonneg (inv_nonneg.mpr hr.le)]
    simp only [v, real_inner_smul_left]
  have hge : (⨅ i, ⟪A u.val, z' i⟫) ≤ ⨅ i, ⟪v.val, z' i⟫ := by
    rw [hv]
    exact le_mul_of_one_le_left hpos'.le (one_le_inv₀ hr |>.mpr hr1)
  calc c ≤ max c 0 := le_max_left _ _
    _ < ⨅ i, ⟪A u.val, z' i⟫ := hu
    _ ≤ ⨅ i, ⟪v.val, z' i⟫ := hge
    _ ≤ gap z' := le_ciSup (gap_bdd z') v

end Gap

section Dynamics

open LongTails.Proofs.SeparableLogisticExecution

variable {p : SeparableLogisticLossGD.Params}

noncomputable def stoppedStep (D : SeparableLogisticLossGD.Data p) (η : ℝ)
    (w : SeparableLogisticLossGD.Point p) : SeparableLogisticLossGD.Point p :=
  if SeparableLogisticLossGD.loss D w ≤ p.ε then w else w - η • SeparableLogisticLossGD.gradient D w

lemma execute_stopped (D : SeparableLogisticLossGD.Instance p) (η : ℝ)
    (w₀ : SeparableLogisticLossGD.Point p)
    (O : Oracle (SeparableLogisticLossGD.Point p) (SeparableLogisticLossGD.Point p × Bool))
    (hO : SeparableLogisticLossGD.spec.admissible p D O)
    (K : ℕ) (s : (SeparableLogisticLossGD.gd p η w₀).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (SeparableLogisticLossGD.gd p η w₀) (fun _ => K) s ξ = (stoppedStep D.val η)^[K] w₀ := by
  classical
  rw [execute_eq_of_answer_eq O (SeparableLogisticLossGD.answer D.val) (fun h q ω => hO h (0, q) ω),
    execute_iterate]
  change (fun w => if (SeparableLogisticLossGD.answer D.val w).2 then w
    else w - η • SeparableLogisticLossGD.gradient D.val w)^[K] w₀ = _
  congr 2
  funext w
  simp [SeparableLogisticLossGD.answer, stoppedStep]

variable (D' : SeparableLogisticLossGD.Data p) (D : SeparableLogisticSquare.Data (square p))
  (Φ : SeparableLogisticLossGD.Point p →ₗ[ℝ] SeparableLogisticSquare.Point (square p))

lemma loss_map (h1 : ∀ w i, ⟪Φ w, SeparableLogisticSquare.signed D i⟫ =
      ⟪w, SeparableLogisticLossGD.signed D' i⟫) (w : SeparableLogisticLossGD.Point p) :
    SeparableLogisticSquare.loss D (Φ w) = SeparableLogisticLossGD.loss D' w := by
  simp only [SeparableLogisticSquare.loss, SeparableLogisticLossGD.loss, h1]
  rfl

lemma gradient_map (h1 : ∀ w i, ⟪Φ w, SeparableLogisticSquare.signed D i⟫ =
      ⟪w, SeparableLogisticLossGD.signed D' i⟫)
    (h2 : ∀ i, Φ (SeparableLogisticLossGD.signed D' i) = SeparableLogisticSquare.signed D i)
    (w : SeparableLogisticLossGD.Point p) :
    Φ (SeparableLogisticLossGD.gradient D' w) = SeparableLogisticSquare.gradient D (Φ w) := by
  simp only [SeparableLogisticLossGD.gradient, SeparableLogisticSquare.gradient, map_neg, map_smul,
    map_sum, h1, h2]
  rfl

lemma step_map (h1 : ∀ w i, ⟪Φ w, SeparableLogisticSquare.signed D i⟫ =
      ⟪w, SeparableLogisticLossGD.signed D' i⟫)
    (h2 : ∀ i, Φ (SeparableLogisticLossGD.signed D' i) = SeparableLogisticSquare.signed D i)
    (η : ℝ) (w : SeparableLogisticLossGD.Point p) :
    Φ (stoppedStep D' η w) = SeparableLogisticExecution.stoppedStep D η (Φ w) := by
  change Φ (if SeparableLogisticLossGD.loss D' w ≤ p.ε then w
      else w - η • SeparableLogisticLossGD.gradient D' w) =
    if SeparableLogisticSquare.loss D (Φ w) ≤ p.ε then Φ w
      else Φ w - η • SeparableLogisticSquare.gradient D (Φ w)
  rw [loss_map D' D Φ h1]
  split_ifs
  · rfl
  · rw [map_sub, map_smul, gradient_map D' D Φ h1 h2]

lemma iterate_map (h1 : ∀ w i, ⟪Φ w, SeparableLogisticSquare.signed D i⟫ =
      ⟪w, SeparableLogisticLossGD.signed D' i⟫)
    (h2 : ∀ i, Φ (SeparableLogisticLossGD.signed D' i) = SeparableLogisticSquare.signed D i)
    (η : ℝ) (K : ℕ) (w₀ : SeparableLogisticLossGD.Point p) :
    Φ ((stoppedStep D' η)^[K] w₀) = (SeparableLogisticExecution.stoppedStep D η)^[K] (Φ w₀) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step_map D' D Φ h1 h2, ih]

end Dynamics

section Transfer

variable {p : SeparableLogisticLossGD.Params}

lemma signed_norm (D : SeparableLogisticLossGD.Data p) (i : Fin p.n) :
    ‖SeparableLogisticLossGD.signed D i‖ = ‖D.x i‖ := by
  unfold SeparableLogisticLossGD.signed; split_ifs <;> simp

lemma signed_norm_square {q : Sq} (D : SeparableLogisticSquare.Data q) (i : Fin q.n) :
    ‖SeparableLogisticSquare.signed D i‖ = ‖D.x i‖ := by
  unfold SeparableLogisticSquare.signed; split_ifs <;> simp

lemma padded (hγ : 0 < p.γ) (hnd : (p.n : ℕ) ≤ p.d) (J : SeparableLogisticSquare.Data (square p))
    (hm : SeparableLogisticSquare.margin J = p.γ) (hr : SeparableLogisticSquare.radius J = p.R)
    (ρ : SeparableLogisticLossGD.Point p ≃ₗᵢ[ℝ] SeparableLogisticLossGD.Point p) :
    ∃ (D' : SeparableLogisticLossGD.Data p)
      (Φ : SeparableLogisticLossGD.Point p →ₗ[ℝ] SeparableLogisticSquare.Point (square p)),
      SeparableLogisticLossGD.margin D' = p.γ ∧ SeparableLogisticLossGD.radius D' = p.R ∧
      (∀ w i, ⟪Φ w, SeparableLogisticSquare.signed J i⟫ = ⟪w, SeparableLogisticLossGD.signed D' i⟫) ∧
      (∀ i, Φ (SeparableLogisticLossGD.signed D' i) = SeparableLogisticSquare.signed J i) ∧
      ∀ w, Φ w = pull (Fin.castLEEmb hnd) (ρ w) := by
  let e : Fin p.n ↪ Fin p.d := Fin.castLEEmb hnd
  let z : Fin p.n → EuclideanSpace ℝ (Fin p.n) := SeparableLogisticSquare.signed J
  let ψ : EuclideanSpace ℝ (Fin p.n) →ₗᵢ[ℝ] SeparableLogisticLossGD.Point p :=
    ρ.symm.toLinearIsometry.comp (pad e)
  let D' : SeparableLogisticLossGD.Data p := ⟨fun i => ψ (z i), fun _ => true⟩
  have hs (i : Fin p.n) : SeparableLogisticLossGD.signed D' i = ψ (z i) := by
    simp [SeparableLogisticLossGD.signed, D']
  have hψ (w : SeparableLogisticLossGD.Point p) (x : EuclideanSpace ℝ (Fin p.n)) :
      ⟪w, ψ x⟫ = ⟪pull e (ρ w), x⟫ := by
    rw [← inner_push]
    change ⟪w, ρ.symm (push e x)⟫ = _
    rw [← ρ.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have hI : 0 < gap z := by
    change 0 < SeparableLogisticSquare.margin J
    rw [hm]; exact hγ
  have hm1 : gap z ≤ gap (SeparableLogisticLossGD.signed D') :=
    gap_le _ _ ψ (fun u => (ψ.norm_map u).le)
      (fun u i => by rw [hs, LinearIsometry.inner_map_map]) hI
  have hm2 : gap (SeparableLogisticLossGD.signed D') ≤ gap z :=
    gap_le _ _ (fun w => pull e (ρ w)) (fun w => (pull_norm e (ρ w)).trans_eq (ρ.norm_map w))
      (fun w i => by rw [hs]; exact hψ w _) (hI.trans_le hm1)
  refine ⟨D', pullL e ∘ₗ ρ.toLinearIsometry.toLinearMap, ?_, ?_, fun w (i : Fin p.n) => ?_,
    fun i => ?_, ?_⟩
  · change gap _ = _
    rw [le_antisymm hm2 hm1]
    exact hm
  · refine Eq.trans ?_ hr
    unfold SeparableLogisticLossGD.radius SeparableLogisticSquare.radius
    congr 1
    funext i
    change ‖ψ (z i)‖ = _
    rw [LinearIsometry.norm_map]
    exact signed_norm_square J i
  · rw [hs]
    exact (hψ w (z i)).symm
  · change pull e (ρ (SeparableLogisticLossGD.signed D' i)) = z i
    rw [hs]
    change pull e (ρ (ρ.symm (push e (z i)))) = z i
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact pull_push e (z i)
  · exact fun _ => rfl

lemma projected (hγ : 0 < p.γ) (D' : SeparableLogisticLossGD.Data p)
    (hm : SeparableLogisticLossGD.margin D' = p.γ) (hr : SeparableLogisticLossGD.radius D' = p.R) :
    ∃ (J : SeparableLogisticSquare.Data (square p))
      (Φ : SeparableLogisticLossGD.Point p →ₗ[ℝ] SeparableLogisticSquare.Point (square p)),
      SeparableLogisticSquare.margin J = p.γ ∧ SeparableLogisticSquare.radius J = p.R ∧
      (∀ w i, ⟪Φ w, SeparableLogisticSquare.signed J i⟫ = ⟪w, SeparableLogisticLossGD.signed D' i⟫) ∧
      ∀ i, Φ (SeparableLogisticLossGD.signed D' i) = SeparableLogisticSquare.signed J i := by
  let z' := SeparableLogisticLossGD.signed D'
  let V := Submodule.span ℝ (Set.range z')
  have hk : Module.finrank ℝ V ≤ p.n := by
    have h := finrank_range_le_card (R := ℝ) z'
    rw [Fintype.card_fin] at h
    exact h
  let b := stdOrthonormalBasis ℝ V
  let e : Fin (Module.finrank ℝ V) ↪ Fin p.n := Fin.castLEEmb hk
  let φ : V →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p.n) := (pad e).comp b.repr.toLinearIsometry
  let P := V.orthogonalProjectionOnto
  let Φ : SeparableLogisticLossGD.Point p →ₗ[ℝ] EuclideanSpace ℝ (Fin p.n) :=
    φ.toLinearMap ∘ₗ P.toLinearMap
  have hmem (i : Fin p.n) : z' i ∈ V := Submodule.subset_span (Set.mem_range_self i)
  have hP (i : Fin p.n) : P (z' i) = ⟨z' i, hmem i⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z' i, hmem i⟩
  have key (w : SeparableLogisticLossGD.Point p) (i : Fin p.n) : ⟪Φ w, Φ (z' i)⟫ = ⟪w, z' i⟫ := by
    change ⟪φ (P w), φ (P (z' i))⟫ = _
    rw [φ.inner_map_map, hP]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _
  let J : SeparableLogisticSquare.Data (square p) := ⟨fun i => Φ (z' i), fun _ => true⟩
  have hs (i : Fin p.n) : SeparableLogisticSquare.signed J i = Φ (z' i) := rfl
  have hnorm (i : Fin p.n) : ‖Φ (z' i)‖ = ‖z' i‖ := by
    have h := key (z' i) i
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
  have hD' : 0 < gap z' := by
    change 0 < SeparableLogisticLossGD.margin D'
    rw [hm]; exact hγ
  have hm1 : gap z' ≤ gap (SeparableLogisticSquare.signed J) := by
    refine gap_le _ _ Φ (fun u => ?_) (fun u i => by rw [hs]; exact (key u i).symm) hD'
    change ‖φ (P u)‖ ≤ _
    rw [LinearIsometry.norm_map]
    exact Submodule.norm_orthogonalProjectionOnto_apply_le V u
  let A : EuclideanSpace ℝ (Fin p.n) → SeparableLogisticLossGD.Point p :=
    fun v => ((b.repr.symm (pull e v) : V) : SeparableLogisticLossGD.Point p)
  have hA (v : EuclideanSpace ℝ (Fin p.n)) (i : Fin p.n) : ⟪v, Φ (z' i)⟫ = ⟪A v, z' i⟫ := by
    change ⟪v, push e (b.repr (P (z' i)))⟫ = _
    rw [inner_push, hP]
    change _ = ⟪(b.repr.symm (pull e v) : V), (⟨z' i, hmem i⟩ : V)⟫
    rw [← b.repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
  have hm2 : gap (SeparableLogisticSquare.signed J) ≤ gap z' := by
    refine gap_le _ _ A (fun v => ?_) (fun v i => hA v i) (hD'.trans_le hm1)
    change ‖(b.repr.symm (pull e v) : V)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact pull_norm e v
  refine ⟨J, Φ, ?_, ?_, fun w (i : Fin p.n) => key w i, fun i => (hs i).symm⟩
  · change gap _ = _
    rw [le_antisymm hm2 hm1]
    exact hm
  · refine Eq.trans ?_ hr
    unfold SeparableLogisticLossGD.radius SeparableLogisticSquare.radius
    congr 1
    funext i
    exact (hnorm i).trans (signed_norm D' i)

end Transfer

section Templates

open LongTails.Proofs.SeparableLogisticExecution

variable {p : SeparableLogisticLossGD.Params}

noncomputable def exactOracle (D : SeparableLogisticLossGD.Instance p) :
    Oracle (SeparableLogisticLossGD.Point p) (SeparableLogisticLossGD.Point p × Bool) where
  answer _ q _ := SeparableLogisticLossGD.answer D.val q.2

lemma misses (D : SeparableLogisticLossGD.Instance p) (η : ℝ) (w₀ : SeparableLogisticLossGD.Point p)
    (b : Fin 1 → ℕ)
    (hf : p.ε < SeparableLogisticLossGD.loss D.val ((stoppedStep D.val η)^[b 0] w₀)) :
    let O := exactOracle D
    let A := SeparableLogisticLossGD.gd p η w₀
    let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
    ¬ SeparableLogisticLossGD.spec.successful p D out
      ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have hb : b = fun _ => b 0 := funext fun i => by fin_cases i; rfl
  have hO : SeparableLogisticLossGD.spec.admissible p D (exactOracle D) := fun _ _ _ => rfl
  dsimp only
  intro hh
  change ∀ᵐ s ∂((SeparableLogisticLossGD.gd p η w₀).law : Measure _).prod ((exactOracle D).law : Measure _),
    SeparableLogisticLossGD.loss D.val
      (execute (exactOracle D) (SeparableLogisticLossGD.gd p η w₀) b s.1 s.2) ≤ p.ε at hh
  obtain ⟨s, hs⟩ := hh.exists
  rw [hb] at hs
  have he := congrArg (SeparableLogisticLossGD.loss D.val) (execute_stopped D η w₀ _ hO (b 0) s.1 s.2)
  exact hf.not_ge (he.symm.le.trans hs)

lemma upper (U : SeparableLogisticLossGD.Params → ℕ) (η : Sq → ℝ)
    (hU : ∀ p : SeparableLogisticLossGD.Params, U p = U ⟨p.n, p.n, p.ε, p.γ, p.R⟩)
    (hit : ∀ q, SeparableLogisticSquare.spec.valid q → ∀ D : SeparableLogisticSquare.Instance q,
      0 < η q ∧ SeparableLogisticSquare.loss D.val
        ((SeparableLogisticExecution.stoppedStep D.val (η q))^[U ⟨q.n, q.n, q.ε, q.γ, q.R⟩] 0) ≤ q.ε) :
    Convergence SeparableLogisticLossGD.spec (fun p _ => U p) := by
  refine ⟨fun p => SeparableLogisticLossGD.gd p (η (square p)) 0, ?_, ?_⟩
  · intro p hp D' O hO
    apply Filter.Eventually.of_forall
    intro ω
    change SeparableLogisticLossGD.loss D'.val
      (execute O (SeparableLogisticLossGD.gd p (η (square p)) 0) (fun _ => U p) ω.1 ω.2) ≤ p.ε
    refine (congrArg (SeparableLogisticLossGD.loss D'.val)
      (execute_stopped D' _ 0 O hO (U p) ω.1 ω.2)).le.trans ?_
    have hγ : 0 < p.γ := hp.2.2.2.2.2.1
    obtain ⟨J, Φ, hm, hr, h1, h2⟩ := projected hγ D'.val D'.2.1 D'.2.2
    rw [← loss_map D'.val J Φ h1, iterate_map D'.val J Φ h1 h2]
    erw [map_zero]
    rw [hU p]
    exact (hit _ (valid_square hp) ⟨J, hm, hr⟩).2
  · intro p hp
    obtain ⟨D⟩ := LongTails.Proofs.LogisticTargetLoss.instance_exists (valid_square hp)
    exact ⟨_, 0, (hit _ (valid_square hp) D).1, rfl⟩

lemma lower (B : SeparableLogisticLossGD.Params → ℕ)
    (hB : ∀ p : SeparableLogisticLossGD.Params, B p = B ⟨p.n, p.n, p.ε, p.γ, p.R⟩)
    (miss : ∀ q, SeparableLogisticSquare.spec.valid q → ∀ η : ℝ, 0 < η →
      ∀ j < B ⟨q.n, q.n, q.ε, q.γ, q.R⟩, ∃ I : SeparableLogisticSquare.Hard q,
        q.ε < SeparableLogisticSquare.loss I.val ((SeparableLogisticExecution.stoppedStep I.val η)^[j] 0)) :
    NonConvergence SeparableLogisticLossGD.spec (fun p _ => B p) := by
  rintro p hp _ ⟨η, w₀, hη, rfl⟩ b hb
  obtain ⟨I, hI⟩ := miss _ (valid_square hp) η hη (b (0 : Fin 1)) ((hb (0 : Fin 1)).trans_le (hB p).le)
  obtain ⟨_, hnd, _, _, _, hγ, _⟩ := hp
  obtain ⟨u, hu, hz⟩ := I.2.2.2
  let e : Fin p.n ↪ Fin p.d := Fin.castLEEmb hnd
  obtain ⟨ρ, hρ⟩ := StartFrame.aim w₀ (push e u) ((push_norm e u).trans hu)
  obtain ⟨D', Φ, hm, hr, h1, h2, h0⟩ := padded hγ hnd I.val I.2.1 I.2.2.1 ρ
  refine ⟨⟨D', hm, hr⟩, exactOracle ⟨D', hm, hr⟩, fun _ _ _ => rfl, misses ⟨D', hm, hr⟩ η w₀ b ?_⟩
  have hΦ : Φ w₀ = ‖w₀‖ • u := by
    refine (h0 w₀).trans ?_
    change pullL e (ρ w₀) = _
    rw [hρ]
    exact (map_smul (pullL e) ‖w₀‖ (push e u)).trans (congrArg _ (pull_push e u))
  have key := iterate_map D' I.val Φ h1 h2 η (b (0 : Fin 1)) w₀
  rw [hΦ] at key
  have shift := SeparableLogisticExecution.stopped_shift I.val η (u := ‖w₀‖ • u)
    (fun i => by rw [real_inner_smul_left, hz i, mul_zero]) (b (0 : Fin 1)) 0
  rw [add_zero] at shift
  exact hI.trans_eq (shift.symm.trans ((congrArg (SeparableLogisticSquare.loss I.val) key).symm.trans
    (loss_map D' I.val Φ h1 _)))

lemma rotate {q : Sq} (I : SeparableLogisticSquare.Hard q) (w₀ : SeparableLogisticSquare.Point q)
    (hγ : 0 < q.γ) :
    ∃ J : SeparableLogisticSquare.Instance q, ∀ η K,
      SeparableLogisticSquare.loss J.val ((SeparableLogisticExecution.stoppedStep J.val η)^[K] w₀) =
        SeparableLogisticSquare.loss I.val ((SeparableLogisticExecution.stoppedStep I.val η)^[K] 0) := by
  let p : SeparableLogisticLossGD.Params := ⟨q.n, q.n, q.ε, q.γ, q.R⟩
  obtain ⟨u, hu, hz⟩ := I.2.2.2
  let e : Fin p.n ↪ Fin p.d := Fin.castLEEmb le_rfl
  obtain ⟨ρ, hρ⟩ := StartFrame.aim w₀ (push e u) ((push_norm e u).trans hu)
  obtain ⟨D', Φ, hm, hr, h1, h2, h0⟩ := padded (p := p) hγ le_rfl I.val I.2.1 I.2.2.1 ρ
  let J : SeparableLogisticSquare.Data q := ⟨D'.x, D'.positive⟩
  let Ψ : SeparableLogisticLossGD.Point p →ₗ[ℝ] SeparableLogisticSquare.Point (square p) := LinearMap.id
  have k1 : ∀ v i, ⟪Ψ v, SeparableLogisticSquare.signed J i⟫ =
      ⟪v, SeparableLogisticLossGD.signed D' i⟫ := fun _ _ => rfl
  have k2 : ∀ i, Ψ (SeparableLogisticLossGD.signed D' i) = SeparableLogisticSquare.signed J i :=
    fun _ => rfl
  have hΦ : Φ w₀ = ‖w₀‖ • u := by
    rw [h0, hρ]
    change pullL e (‖w₀‖ • push e u) = _
    rw [map_smul]
    exact congrArg _ (pull_push e u)
  refine ⟨⟨J, hm, hr⟩, fun η K => ?_⟩
  have hJ : (SeparableLogisticExecution.stoppedStep J η)^[K] w₀ = Ψ ((stoppedStep D' η)^[K] w₀) :=
    (iterate_map D' J Ψ k1 k2 η K w₀).symm
  have key := iterate_map D' I.val Φ h1 h2 η K w₀
  rw [hΦ] at key
  have shift := SeparableLogisticExecution.stopped_shift I.val η (u := ‖w₀‖ • u)
    (fun i => by rw [real_inner_smul_left, hz i, mul_zero]) K 0
  rw [add_zero] at shift
  exact (congrArg (SeparableLogisticSquare.loss J) hJ).trans ((loss_map D' J Ψ k1 _).trans
    ((loss_map D' I.val Φ h1 _).symm.trans ((congrArg (SeparableLogisticSquare.loss I.val) key).trans shift)))

lemma valid_lift {q : Sq} (hq : SeparableLogisticSquare.spec.valid q) :
    SeparableLogisticLossGD.spec.valid ⟨q.n, q.n, q.ε, q.γ, q.R⟩ := by
  obtain ⟨h5, h⟩ := hq
  exact ⟨h5, le_rfl, h⟩

lemma square_upper {U : SeparableLogisticLossGD.Params → Fin 1 → ℕ}
    (hi : Convergence SeparableLogisticLossGD.spec U) :
    Convergence SeparableLogisticSquare.spec (fun q => U ⟨q.n, q.n, q.ε, q.γ, q.R⟩) := by
  classical
  obtain ⟨A, hh, ha⟩ := hi
  let η : Sq → ℝ := fun q =>
    if hq : SeparableLogisticSquare.spec.valid q then (ha _ (valid_lift hq)).choose else 1
  let w : (q : Sq) → SeparableLogisticSquare.Point q := fun q =>
    if hq : SeparableLogisticSquare.spec.valid q then (ha _ (valid_lift hq)).choose_spec.choose else 0
  have hη {q : Sq} (hq : SeparableLogisticSquare.spec.valid q) :
      0 < η q ∧ A ⟨q.n, q.n, q.ε, q.γ, q.R⟩ =
        SeparableLogisticLossGD.gd ⟨q.n, q.n, q.ε, q.γ, q.R⟩ (η q) (w q) := by
    have e1 : η q = (ha _ (valid_lift hq)).choose := dite_eq_left hq
    have e2 : w q = (ha _ (valid_lift hq)).choose_spec.choose := dite_eq_left hq
    rw [e1, e2]
    exact (ha _ (valid_lift hq)).choose_spec.choose_spec
  refine ⟨fun q => SeparableLogisticSquare.gd q (η q) (w q), ?_,
    fun q hq => ⟨η q, w q, (hη hq).1, rfl⟩⟩
  intro q hq I O hO
  apply Filter.Eventually.of_forall
  intro ω
  let p : SeparableLogisticLossGD.Params := ⟨q.n, q.n, q.ε, q.γ, q.R⟩
  have hb : U p = fun _ => U p (0 : Fin 1) := funext fun i => by fin_cases i; rfl
  change SeparableLogisticSquare.loss I.val
    (execute O (SeparableLogisticSquare.gd q (η q) (w q)) (U p) ω.1 ω.2) ≤ q.ε
  rw [hb]
  refine (congrArg (SeparableLogisticSquare.loss I.val)
    (SeparableLogisticExecution.execute_stopped q I (η q) O hO (U p 0) (w q) ω.1 ω.2)).le.trans ?_
  let D' : SeparableLogisticLossGD.Data p := ⟨I.val.x, I.val.positive⟩
  have hm : SeparableLogisticLossGD.margin D' = p.γ := I.2.1
  have hr : SeparableLogisticLossGD.radius D' = p.R := I.2.2
  let Φ : SeparableLogisticLossGD.Point p →ₗ[ℝ] SeparableLogisticSquare.Point (square p) := LinearMap.id
  have h1 : ∀ v i, ⟪Φ v, SeparableLogisticSquare.signed I.val i⟫ =
      ⟪v, SeparableLogisticLossGD.signed D' i⟫ := fun _ _ => rfl
  have h2 : ∀ i, Φ (SeparableLogisticLossGD.signed D' i) = SeparableLogisticSquare.signed I.val i :=
    fun _ => rfl
  have hs := hh p (valid_lift hq) ⟨D', hm, hr⟩ (exactOracle ⟨D', hm, hr⟩) (fun _ _ _ => rfl)
  change ∀ᵐ ω ∂((A p).law : MeasureTheory.Measure _).prod ((exactOracle ⟨D', hm, hr⟩).law : MeasureTheory.Measure _),
    SeparableLogisticLossGD.loss D' (execute (exactOracle ⟨D', hm, hr⟩) (A p) (U p) ω.1 ω.2) ≤ p.ε at hs
  rw [(hη hq).2, hb] at hs
  obtain ⟨s, hs⟩ := hs.exists
  rw [execute_stopped ⟨D', hm, hr⟩ (η q) (w q) _ (fun _ _ _ => rfl) (U p 0) s.1 s.2] at hs
  have hit : (SeparableLogisticExecution.stoppedStep I.val (η q))^[U p 0] (w q) =
      Φ ((stoppedStep D' (η q))^[U p 0] (w q)) :=
    (iterate_map D' I.val Φ h1 h2 (η q) (U p 0) (w q)).symm
  exact ((congrArg (SeparableLogisticSquare.loss I.val) hit).trans (loss_map D' I.val Φ h1 _)).le.trans hs

lemma square_lower {B : SeparableLogisticLossGD.Params → Fin 1 → ℕ}
    (lo : NonConvergence SeparableLogisticLossGD.spec B) :
    NonConvergence SeparableLogisticSquare.spec (fun q => B ⟨q.n, q.n, q.ε, q.γ, q.R⟩) := by
  rintro q hq _ ⟨η, w₀, hη, rfl⟩ b hb
  let p : SeparableLogisticLossGD.Params := ⟨q.n, q.n, q.ε, q.γ, q.R⟩
  obtain ⟨D', O, hO, hfail⟩ :=
    lo p (valid_lift hq) (SeparableLogisticLossGD.gd p η w₀) ⟨η, w₀, hη, rfl⟩ b hb
  let J : SeparableLogisticSquare.Data q := ⟨D'.val.x, D'.val.positive⟩
  have hm : SeparableLogisticSquare.margin J = q.γ := D'.2.1
  have hr : SeparableLogisticSquare.radius J = q.R := D'.2.2
  let Φ : SeparableLogisticLossGD.Point p →ₗ[ℝ] SeparableLogisticSquare.Point (square p) := LinearMap.id
  have h1 : ∀ v i, ⟪Φ v, SeparableLogisticSquare.signed J i⟫ =
      ⟪v, SeparableLogisticLossGD.signed D'.val i⟫ := fun _ _ => rfl
  have h2 : ∀ i, Φ (SeparableLogisticLossGD.signed D'.val i) = SeparableLogisticSquare.signed J i :=
    fun _ => rfl
  refine ⟨⟨J, hm, hr⟩, SeparableLogisticLowerExecution.exactOracle ⟨J, hm, hr⟩, fun _ _ _ => rfl,
    SeparableLogisticLowerExecution.misses ⟨J, hm, hr⟩ η w₀ b ?_⟩
  change p.ε < SeparableLogisticSquare.loss J ((SeparableLogisticExecution.stoppedStep J η)^[b (0 : Fin 1)] w₀)
  have hit : (SeparableLogisticExecution.stoppedStep J η)^[b (0 : Fin 1)] w₀ =
      Φ ((stoppedStep D'.val η)^[b (0 : Fin 1)] w₀) :=
    (iterate_map D'.val J Φ h1 h2 η (b (0 : Fin 1)) w₀).symm
  refine lt_of_lt_of_eq ?_ ((congrArg (SeparableLogisticSquare.loss J) hit).trans
    (loss_map D'.val J Φ h1 _)).symm
  by_contra hle
  rw [not_lt] at hle
  apply hfail
  have hb' : b = fun _ => b (0 : Fin 1) := funext fun i => by fin_cases i; rfl
  apply Filter.Eventually.of_forall
  intro ω
  change SeparableLogisticLossGD.loss D'.val (execute O (SeparableLogisticLossGD.gd p η w₀) b ω.1 ω.2) ≤ p.ε
  rw [hb']
  exact (congrArg (SeparableLogisticLossGD.loss D'.val)
    (execute_stopped D' η w₀ O hO (b (0 : Fin 1)) ω.1 ω.2)).le.trans hle

end Templates

end LongTails.Proofs.SeparableLogisticDimension
