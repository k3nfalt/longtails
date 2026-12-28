import LongTails.Proofs.RelativeBitsDissimilarity

open OracleTemplate

namespace LongTails.Proofs.RelativeBitsCoupling

open LongTails.Setups.RelativeGradientBits
open RelativeBitsGeometry RelativeBitsChannels RelativeBitsTuning RelativeBitsCounting
open RelativeBitsGate RelativeBitsClient RelativeBitsDissimilarity
open BitBudgetCounting BitBudgetLowerBound BitBudgetHard RelativeBitsMask

variable {d m n N : ℕ} (p : Params) (X : Block d) (Y : Block m) (U : Split p.d d m)
  (w : Signs X) (v : Signs Y)

noncomputable def target := loss X Y p U (dataOf X w) (dataOf Y v)

noncomputable def localModel :=
  if p.ρ ≤ 1 / 2 then localLoss p X Y U w v else target p X Y U w v

noncomputable def realReply :=
  answer p (target p X Y U w v) (localModel p X Y U w v) (gradient (localModel p X Y U w v))

noncomputable def oracle : Oracle (Query p) (Reply p) where
  answer _ q _ := realReply p X Y U w v q.2

lemma bounded (hp : spec.valid p) (h : Fit p X Y U n N) :
    BddBelow (Set.range (localModel p X Y U w v)) ∧
      BddBelow (Set.range fun x => 2 * target p X Y U w v x - localModel p X Y U w v x) := by
  let b := obj X (dataOf X w) X.start - p.Δ / 2
  let c := obj Y (dataOf Y v) Y.start - p.Δ / 2
  have hx (x : Space d) : b ≤ obj X (dataOf X w) x :=
    sub_le_comm.mp ((hard_gap (inst_ok (layout d) X.T w) (s := X.s)
      h.hx.ha.le X.start x).trans h.hx.gap)
  have hy (y : Space m) : c ≤ obj Y (dataOf Y v) y :=
    sub_le_comm.mp ((hard_gap (inst_ok (layout m) Y.T v) (s := Y.s)
      h.hy.ha.le Y.start y).trans h.hy.gap)
  unfold localModel
  split
  · have hr (x : Point p) : |gate X w (left U x) * residual Y v (right U x)| ≤ 67 * Y.a := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (gate_bounds X w h.hx.hs (left U x) 0).1).trans
          (residual_bounds Y v h.hy.ha h.hy.hs (right U x) 0).1
    refine ⟨⟨b + p.ρ * (c - 67 * Y.a), ?_⟩, ⟨b + (2 - p.ρ) * c - p.ρ * (67 * Y.a), ?_⟩⟩
    · rintro _ ⟨x, rfl⟩
      exact add_le_add (hx _) (mul_le_mul_of_nonneg_left
        (sub_le_sub (hy _) (abs_le.mp (hr x)).2) hp.2.1.le)
    · rintro _ ⟨x, rfl⟩
      unfold target loss joint localLoss
      linarith only [hx (left U x), mul_le_mul_of_nonneg_left (hy (right U x))
        (by linarith [hp.2.2] : 0 ≤ 2 - p.ρ),
        mul_le_mul_of_nonneg_left (abs_le.mp (hr x)).1 hp.2.1.le]
  · have h0 : BddBelow (Set.range (target p X Y U w v)) := by
      refine ⟨b + c, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact add_le_add (hx _) (hy _)
    rw [show (fun x => 2 * target p X Y U w v x - target p X Y U w v x) =
      target p X Y U w v by funext; ring]
    exact ⟨h0, h0⟩

lemma admissible (hp : spec.valid p) (h : Fit p X Y U n N) :
    spec.admissible p (target p X Y U w v) (oracle p X Y U w v) := by
  obtain ⟨⟨_, _, hL, _, _⟩, hρ, hu⟩ := id hp
  have fx := diff X (dataOf X w)
  have fy := diff Y (dataOf Y v)
  have hf : Differentiable ℝ (target p X Y U w v) :=
    fun x => (joint_has U _ _ fx fy x).differentiableAt
  have hf' : ∀ x y, ‖gradient (target p X Y U w v) x - gradient (target p X Y U w v) y‖ ≤
      p.L / 8 * ‖x - y‖ := by
    refine smooth_joint U _ _ (by positivity) fx fy ?_ ?_
    · intro x y
      exact (hard_smooth (inst_ok (layout d) _ w) h.hx.ha.le X.start x y).trans
        (mul_le_mul_of_nonneg_right h.hx.smooth (norm_nonneg _))
    · intro x y
      exact (hard_smooth (inst_ok (layout m) _ v) h.hy.ha.le Y.start x y).trans
        (mul_le_mul_of_nonneg_right h.hy.smooth (norm_nonneg _))
  have hl (x y : Point p) :
      ‖gradient (localModel p X Y U w v) x - gradient (localModel p X Y U w v) y‖ ≤
        p.L / 2 * ‖x - y‖ := by
    unfold localModel
    split
    · exact local_smooth p X Y U w v hp h x y
    · exact (hf' x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨hb, hk⟩ := bounded p X Y U w v hp h
  refine ⟨hf, fun x y => (hf' x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    ?_, localModel p X Y U w v, gradient (localModel p X Y U w v), ?_,
    fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    ?_, hb, hk, ?_, fun _ _ _ => rfl⟩
  · intro x
    have hx := (hard_gap (inst_ok (layout d) _ w) (s := X.s) h.hx.ha.le X.start (left U x)).trans h.hx.gap
    have hy := (hard_gap (inst_ok (layout m) _ v) (s := Y.s) h.hy.ha.le Y.start (right U x)).trans h.hy.gap
    unfold target loss joint obj dataOf
    rw [← h.lx, ← h.ly]
    linarith
  · intro x
    unfold localModel
    split
    · exact ((local_jet p X Y U w v).diff x).hasGradientAt
    · exact (hf x).hasGradientAt
  · intro x y
    rw [sub_sub_sub_comm, ← smul_sub]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [hl x y, hf' x y, mul_nonneg hL.le (norm_nonneg (x - y))]
  · intro x
    unfold localModel
    split
    · exact relative p X Y U w v hρ ‹_› h x
    · rw [sub_self, norm_zero, zero_pow (by decide)]
      exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)

lemma reply_eq (q : Query p) (hx : score X w (left U q.1) ≤ 1 / 8) :
    realReply p X Y U w v q = simulated X Y p U (dataOf X w) (dataOf Y v) q := by
  obtain ⟨hc, hg⟩ := closed X w _ hx
  unfold realReply simulated answer localModel
  by_cases h : p.ρ ≤ 1 / 2
  · simp only [h, ↓reduceIte, grad_local, localLoss, hc, hg, residual_grad, smul_zero,
      sub_zero, one_smul, sub_sub_cancel, surrogate, proxy, one_mul, RelativeBitsGate.residual]
    rfl
  · simp only [h, ↓reduceIte, target, grad, surrogate, proxy]
    rfl

variable (A : Algorithm (Query p) (Reply p) (Point p)) (z : A.Seed)

def fast (N : ℕ) :=
  Escaped A (full X Y p U (dataOf Y v)) X.a z N w

def learned (N : ℕ) :=
  Escaped A (partialInfo X Y p U (dataOf X w)) Y.a z N v

lemma hard (h : Fit p X Y U n N) (h₁ : ¬fast p X Y U w v A z N)
    (h₂ : ¬learned p X Y U w v A z N) (ξ : ℕ → Unit) :
    4 * p.ε ≤ ‖gradient (target p X Y U w v)
      (execute (oracle p X Y U w v) A (fun _ => N) z ξ)‖ := by
  let M := view (full X Y p U (dataOf Y v))
  let u := st M A z (dataOf X w)
  let run := fun s => A.update s (realReply p X Y U w v (A.query s).2)
  have agree (t : ℕ) (ht : t ≤ N) : run^[t] (A.initial z) = u t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hx : score X w (left U (A.query (u t)).2.1) ≤ 1 / 8 := by
        apply le_of_not_gt
        intro he
        apply h₁
        refine ⟨t, by omega, Or.inl ?_⟩
        rw [probe_lt _ _ _ _ (by omega : t < N)]
        exact he
      rw [Function.iterate_succ_apply', ih (by omega)]
      have hr := reply_eq p X Y U w v (A.query (u t)).2 hx
      unfold run
      rw [hr]
      exact (st_succ M A z (dataOf X w) t).symm
  have hy : Y.a / (3 * Y.s) ≤
      ‖gradient (obj Y (dataOf Y v)) (right U (A.output (u N)))‖ := by
    apply le_of_not_gt
    intro he
    apply h₂
    refine ⟨N, le_rfl, Or.inr ?_⟩
    simp only [probe, lt_irrefl, ↓reduceIte]
    exact he
  have he : execute (oracle p X Y U w v) A (fun _ => N) z ξ = A.output (u N) :=
    (execute_iterate (realReply p X Y U w v) A N z).trans (congrArg A.output (agree N le_rfl))
  rw [he, target, grad]
  refine h.large.trans (hy.trans ?_)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_pair]
  exact le_add_of_nonneg_left (sq_nonneg _)

open Classical in
lemma fast_count (h : Fit p X Y U n N) (hB : 0 < p.B) :
    ((Finset.univ.filter fun w => fast p X Y U w v A z N).card : ℝ) ≤
      Fintype.card (Signs X) / 4 := by
  exact few A (full X Y p U (dataOf Y v)) (fun _ _ (r : Word p) => (0, r)) z N 0
    (fun j I q h0 => False.elim (lt_irrefl _ h0)) h.hx.ht hB h.hx.hd h.hx.hN h.hx.hn
      h.hx.ha h.hx.hs

open Classical in
lemma learned_count (h : Fit p X Y U n N) (hB : 0 < p.B) :
    ((Finset.univ.filter fun v => learned p X Y U w v A z N).card : ℝ) ≤
      Fintype.card (Signs Y) / 4 := by
  exact few A (partialInfo X Y p U (dataOf X w)) (decoder X Y p U (dataOf X w)) z N n
    (limited X Y p U _ n h.small) h.hy.ht hB h.hy.hd h.hy.hN h.hy.hn h.hy.ha h.hy.hs

end LongTails.Proofs.RelativeBitsCoupling
