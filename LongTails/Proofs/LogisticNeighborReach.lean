import LongTails.Proofs.LogisticNeighborSmooth
import LongTails.Proofs.LogisticNeighborMinimum
import LongTails.Proofs.LogisticNeighborCount

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Filter Topology Metric

variable {d : ℕ} {C : Chain d} {β : ℝ} {f g : Site d → ℝ} {t : ℕ}

structure Reach (C : Chain d) (β : ℝ) (f : Site d → ℝ) (t : ℕ) where
  front : Front C f
  count : Count C f t
  cost : (t:ℝ)*(C.s*C.B/32) ≤ C.potential f
  starts : Set (State d)
  compact : IsCompact starts
  first : ∀ z ∈ starts, ‖z-front.origin‖ ≤ 1/8
  current : ∀ z ∈ starts, ‖orbit C β z t-front.point‖ ≤ 1/8
  inside : ∀ z ∈ starts, ‖orbit C β z t-front.point‖ + t*(1/C.h^10) < 1/8 → starts ∈ 𝓝 z
  separate : ∀ z ∈ starts, ∀ w ∈ starts,
    (1-t*(1/C.h^10))*‖z-w‖ ≤ ‖orbit C β z t-orbit C β w t‖
  approx : ∃ z ∈ starts, ‖orbit C β z t-front.point‖ ≤ 1/C.h^10
  misses : ∀ z ∈ starts, ∀ j < t, miss C (orbit C β z j)

namespace Reach

lemma seed (R : Region C f) (h : ∀ j, f j < C.B) : Nonempty (Reach C β f 0) := by
  obtain ⟨P,eq⟩ := Front.start C f R.pos h
  refine ⟨⟨P,Count.start h,?_,closedBall P.point (1/8),isCompact_closedBall _ _,
    ?_,?_,?_,?_,?_,fun _ _ j hj => by omega⟩⟩
  · rw [Nat.cast_zero,zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (C.pos i).le (R.pos i).le
  · intro z hz
    rwa [eq,← dist_eq_norm,← mem_closedBall]
  · intro z hz
    simpa [orbit,dist_eq_norm] using hz
  · intro z _ hz
    apply mem_of_superset (isOpen_ball.mem_nhds (x := z) _) ball_subset_closedBall
    simpa [orbit,dist_eq_norm] using hz
  · intro z _ w _
    simp [orbit]
  · refine ⟨P.point,mem_closedBall_self (by norm_num),?_⟩
    have hp := C.h_pos
    simp only [orbit,Function.iterate_zero_apply,sub_self,norm_zero]
    positivity

variable (P : Reach C β f t)

include P in
lemma room (bound : C.potential f ≤ 2*C.D) :
    t*(1/C.h^10) + 1/C.h^10 < 1/8 := by
  have hp := C.h_pos
  have len : (t:ℝ) ≤ C.h^2 := by
    apply le_of_mul_le_mul_right _ (mul_pos C.s_pos C.b_pos)
    linarith only [P.cost,C.visits,bound]
  have top : C.h^2 * C.h ≤ C.h^10 := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by linarith only [C.h_min]) (by decide)
  rw [mul_one_div,← add_div,div_lt_iff₀ (by positivity)]
  nlinarith only [len,top,mul_le_mul_of_nonneg_right C.h_min (sq_nonneg C.h),C.h_min]

lemma hit (bound : C.potential f ≤ 2*C.D) : ∃ z ∈ P.starts, orbit C β z t = P.front.point := by
  have hp := C.h_pos
  have eps : 0 < 1/C.h^10 := by positivity
  have room := P.room bound
  let F := fun z => orbit C β z t
  have smooth : Differentiable ℝ F := orbit_smooth C β t
  obtain ⟨u,hu,err⟩ := P.approx
  obtain ⟨z,hz,best⟩ := P.compact.exists_isMinOn ⟨u,hu⟩
    (smooth.continuous.sub (continuous_const (y := P.front.point))).norm.continuousOn
  have inside := P.inside z hz (by
    have h : ‖orbit C β z t-P.front.point‖ ≤ 1/C.h^10 := (best hu).trans err
    linarith only [room,h])
  refine ⟨z,hz,local_hit smooth (c := 1-t*(1/C.h^10)) (by linarith only [room,eps]) ?_ ?_⟩
  · filter_upwards [inside] with y hy
    exact P.separate y hy z hz
  · filter_upwards [inside] with y hy
    exact best hy

include P in
lemma extend {i : Site d} {q : ℝ} (R : Region C f) (M : Move C i q f g)
    (hb : 19/20 ≤ β) (hb' : β ≤ 1) : Nonempty (Reach C β g (t+1)) := by
  have hp := C.h_pos
  have eps : 0 < 1/C.h^10 := by positivity
  have room := P.room R.total
  have tiny : 0 ≤ (t:ℝ)*(1/C.h^10) := by positivity
  obtain ⟨U,orig,pt⟩ := P.front.extend M
  have step (z : State d) (hz : z ∈ P.starts) :=
    propagate P.front M R.pos R.total hb hb' _ _ (P.current z hz) (P.first z hz)
  let E := fun z => ‖orbit C β z (t+1)-U.point‖
  have cont : Continuous E :=
    ((orbit_smooth C β (t+1)).continuous.sub continuous_const).norm
  refine ⟨⟨U,P.count.extend M,?_,P.starts ∩ {z | E z ≤ 1/8},
    P.compact.inter_right (isClosed_le cont continuous_const),?_,fun _ hz => hz.2,
    ?_,?_,?_,?_⟩⟩
  · rw [Nat.cast_succ,M.total]
    linarith only [P.cost,mul_le_mul_of_nonneg_left M.lower C.s_pos.le]
  · intro z hz
    rw [orig]
    exact P.first z hz.1
  · intro z hz h
    rw [Nat.cast_succ] at h
    have bound : E z < 1/8 := by
      unfold E
      linarith only [tiny,h,eps]
    have upper := (step z hz.1).2.1
    rw [orbit_succ,pt] at h
    have prev := P.inside z hz.1 (by linarith only [upper,h])
    exact inter_mem prev (mem_of_superset ((isOpen_lt cont continuous_const).mem_nhds bound)
      (fun a ht => show E a ≤ 1/8 from le_of_lt (show E a < 1/8 from ht)))
  · intro z hz w hw
    have low := P.separate z hz.1 w hw.1
    have sep : ‖z-w‖ ≤ 2*‖orbit C β z t-orbit C β w t‖ := by
      linarith only [low,mul_le_mul_of_nonneg_right room.le (norm_nonneg (z-w)),
        mul_nonneg eps.le (norm_nonneg (z-w)),norm_nonneg (z-w)]
    rw [orbit_succ,orbit_succ,Nat.cast_succ]
    apply le_trans _ ((step z hz.1).2.2.2 _ _ (P.current w hw.1) (P.first w hw.1) sep)
    apply le_trans _ (mul_le_mul_of_nonneg_left low (by linarith only [tiny,room]))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [tiny,eps]
  · obtain ⟨z,hz,h⟩ := P.hit R.total
    have near : E z ≤ 1/C.h^10 := by
      unfold E
      rw [orbit_succ,pt]
      exact (step z hz).2.2.1 h
    exact ⟨z,⟨hz,near.trans (by linarith only [room,tiny])⟩,near⟩
  · intro z hz j hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with eq|lt
    · rw [eq]
      exact (step z hz.1).1
    exact P.misses z hz.1 j lt

end Reach

def covered (C : Chain d) (β : ℝ) (f : Site d → ℝ) := ∃ t, Nonempty (Reach C β f t)

lemma layers (C : Chain d) (hb : 19/20 ≤ β) (hb' : β ≤ 1) (n : ℕ) :
    ∀ g, Region C g → C.potential g < n*(C.s*C.B/32) → covered C β g := by
  induction n with
  | zero =>
    intro g R lt
    have h : 0 ≤ C.potential g :=
      Finset.sum_nonneg fun j _ => mul_nonneg (C.pos j).le (R.pos j).le
    rw [Nat.cast_zero,zero_mul] at lt
    exact (h.not_gt lt).elim
  | succ n ih =>
    intro g R lt
    rcases R.cover with small|⟨f,i,q,hf,M⟩
    · exact ⟨0,Reach.seed R small⟩
    have lower : C.potential f < n*(C.s*C.B/32) := by
      rw [Nat.cast_succ] at lt
      linarith only [lt,M.total,mul_le_mul_of_nonneg_left M.lower C.s_pos.le]
    obtain ⟨t,⟨P⟩⟩ := ih f hf lower
    exact ⟨t+1,P.extend hf M hb hb'⟩

lemma reachable (C : Chain d) (hb : 19/20 ≤ β) (hb' : β ≤ 1) : covered C β (target C) := by
  have h : 0 < C.s*C.B/32 := div_pos (mul_pos C.s_pos C.b_pos) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (C.potential (target C)/(C.s*C.B/32))
  exact layers C hb hb' n _ (target_mem C) ((div_lt_iff₀ h).mp hn)

end LongTails.Proofs.LogisticNeighbor
