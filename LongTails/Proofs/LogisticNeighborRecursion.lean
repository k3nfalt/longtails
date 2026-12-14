import LongTails.Proofs.LogisticNeighborInverse

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

variable {E : Type*} [NormedAddCommGroup E]

private def backward (G : ℕ → E → E) (e : ℕ → E) (x : E) : ℕ → E
  | 0 => x
  | t+1 => G t (backward G e x t - e t)

lemma solve [CompleteSpace E] (T : ℕ) (χ : ℕ → E) (F G : ℕ → E → E) (e : ℕ → E → E → E)
    (δ : ℝ) (hd : 0 ≤ δ) (hs : T * δ ≤ 1/16)
    (inv : ∀ t, t < T → G t (χ t) = χ (t+1) ∧
      (∀ z, ‖z-χ t‖ ≤ 1 → F t (G t z) = z) ∧
      ∀ z w, ‖z-χ t‖ ≤ 1 → ‖w-χ t‖ ≤ 1 → ‖G t z-G t w‖ ≤ ‖z-w‖)
    (small : ∀ t, t < T → ∀ y z, ‖y-χ (t+1)‖ ≤ 1/8 → ‖z-χ T‖ ≤ 1/8 → ‖e t y z‖ ≤ δ)
    (lip : ∀ t, t < T → ∀ y z y' z', ‖y-χ (t+1)‖ ≤ 1/8 → ‖z-χ T‖ ≤ 1/8 →
      ‖y'-χ (t+1)‖ ≤ 1/8 → ‖z'-χ T‖ ≤ 1/8 → ∀ D : ℝ, ‖y-y'‖ ≤ D → ‖z-z'‖ ≤ D →
      ‖e t y z-e t y' z'‖ ≤ δ * D) :
    ∃ y : ℕ → E, (∀ t, t ≤ T → ‖y t-χ t‖ ≤ 1/8) ∧
      ∀ t, t < T → F t (y (t+1)) + e t (y (t+1)) (y T) = y t := by
  let V := Fin (T+1) → E
  let atTime (t : ℕ) : Fin (T+1) := ⟨min t T,by omega⟩
  let trial (u : V) (t : ℕ) := χ t + u (atTime t)
  have near (u : V) (hu : ‖u‖ ≤ 1/8) (t : ℕ) : ‖trial u t-χ t‖ ≤ 1/8 := by
    simp only [trial, add_sub_cancel_left]
    exact (norm_le_pi_norm u _).trans hu
  have pair (u v : V) (t : ℕ) : ‖trial u t-trial v t‖ ≤ ‖u-v‖ := by
    simp only [trial,add_sub_add_left_eq_sub]
    exact norm_le_pi_norm (u-v) _
  let r (u : V) (t : ℕ) := e t (trial u (t+1)) (trial u T)
  let path (u : V) := backward G (r u) (χ 0)
  have step (u : V) (t : ℕ) : path u (t+1) = G t (path u t-r u t) := rfl
  have total (t : ℕ) (ht : t ≤ T) : t * δ ≤ 1/16 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (t:ℝ) ≤ T) hd).trans hs
  have pre (u : V) (hu : ‖u‖ ≤ 1/8) (t : ℕ) (ht : t < T)
      (h : ‖path u t - χ t‖ ≤ (t:ℝ)*δ) :
      ‖(path u t - r u t) - χ t‖ ≤ ((t+1:ℕ):ℝ)*δ := by
    rw [sub_right_comm, Nat.cast_succ,add_mul,one_mul]
    exact (norm_sub_le ..).trans (add_le_add h (small t ht _ _ (near u hu _) (near u hu _)))
  have bound (u : V) (hu : ‖u‖ ≤ 1/8) (t : ℕ) (ht : t ≤ T) :
      ‖path u t - χ t‖ ≤ (t:ℝ)*δ := by
    induction t with
    | zero => simp [path,backward]
    | succ t ih =>
      have h := pre u hu t ht (ih (by omega))
      have a := inv t ht
      rw [step,← a.1]
      exact (a.2.2 _ _ (h.trans ((total _ ht).trans (by norm_num))) (by simp)).trans h
  have inside (u : V) (hu : ‖u‖ ≤ 1/8) (t : ℕ) (ht : t < T) :
      ‖(path u t - r u t) - χ t‖ ≤ 1 :=
    (pre u hu t ht (bound u hu t ht.le)).trans ((total _ ht).trans (by norm_num))
  have compare (u : V) (hu : ‖u‖ ≤ 1/8) (v : V) (hv : ‖v‖ ≤ 1/8) (t : ℕ) (ht : t ≤ T) :
      ‖path u t - path v t‖ ≤ (t:ℝ)*δ * ‖u-v‖ := by
    induction t with
    | zero => simp [path,backward]
    | succ t ih =>
      rw [step,step]
      apply ((inv t ht).2.2 _ _ (inside u hu t ht) (inside v hv t ht)).trans
      rw [sub_sub_sub_comm, Nat.cast_succ,add_mul,one_mul,add_mul]
      exact (norm_sub_le ..).trans (add_le_add (ih (by omega))
        (lip t ht _ _ _ _ (near u hu _) (near u hu _) (near v hv _) (near v hv _) _
          (pair u v _) (pair u v _)))
  let map (u : V) : V := fun i => path u i - χ i
  have init : ‖map 0‖ ≤ 1/16 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)).mpr
    intro i
    exact (bound 0 (by norm_num) i (by omega)).trans (total i (by omega))
  have contract (u : V) (hu : ‖u‖ ≤ 1/8) (v : V) (hv : ‖v‖ ≤ 1/8) :
      ‖map u - map v‖ ≤ (1/4)*‖u-v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (1/4)*‖u-v‖)).mpr
    intro i
    change ‖(path u i-χ i)-(path v i-χ i)‖ ≤ _
    rw [sub_sub_sub_cancel_right]
    exact (compare u hu v hv i (by omega)).trans
      (mul_le_mul_of_nonneg_right ((total i (by omega)).trans (by norm_num : (1:ℝ)/16 ≤ 1/4)) (norm_nonneg _))
  obtain ⟨u,hu,eq⟩ := SeparableLogisticRankInverse.fixed_ball map init contract
  have fixed (t : ℕ) (ht : t ≤ T) : trial u t = path u t := by
    have a := congrFun eq (atTime t)
    unfold trial; rw [← a]
    simp only [map,atTime,min_eq_left ht,add_sub_cancel]
  refine ⟨path u, fun t ht => (bound u hu t ht).trans ((total _ ht).trans (by norm_num)), ?_⟩
  intro t ht
  have er : e t (path u (t+1)) (path u T) = r u t := by
    unfold r
    rw [fixed _ ht,fixed _ le_rfl]
  rw [er,step,(inv t ht).2.1 _ (inside u hu t ht),sub_add_cancel]

end LongTails.Proofs.LogisticNeighbor
