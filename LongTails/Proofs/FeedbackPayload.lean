import LongTails.Proofs.FeedbackVariation
import LongTails.Proofs.FeedbackColoring

open DistributedTemplate
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

noncomputable section

lemma size_bound {d : ℕ} (z : Code d) (C : ℝ) :
    C * size z ≤ (∑ j, (z j : ℝ)^2) + (d : ℝ)*(C/2)^2 := by
  have hs : (d : ℝ)*(C/2)^2 = ∑ _ : Fin d, (C/2)^2 := by simp
  unfold size
  rw [hs,Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have he : ((z j).natAbs : ℝ) = |(z j : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs,Int.cast_natCast]
  rw [he]
  nlinarith [sq_nonneg (|(z j : ℝ)| - C/2), sq_abs (z j : ℝ)]

lemma lift_norm {d : ℕ} (z : Code d) (s : ℝ) :
    ‖liftCode s z‖^2 = s^2 * ∑ j, (z j : ℝ)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_pow s (z i : ℝ) 2

lemma lift_add {d : ℕ} (x y : Code d) (s : ℝ) :
    liftCode s (x+y) = liftCode s x + liftCode s y := by
  ext j
  simp [liftCode, mul_add]

namespace Trial

variable {p : Params} (a : Trial p)
variable {f : Point p → ℝ} {u : Point p}

lemma first (h : a.Calibrated) (H : a.Geometry f u) :
    size (a.z 0 0 + a.z 0 1) ≤ bound p a.c := by
  let z := a.z 0 0 + a.z 0 1
  have he : liftCode a.c.s z = a.G 0 - a.E 1 := by
    have hv (i : Fin 2) : liftCode a.c.s (a.z 0 i) = a.g i 0 - a.err i 1 := by
      have ht := a.diff i 0
      have hy : a.y 0 = 0 := by simp [y,mom,state,roll,start,center]
      rw [velocity a h.hm, hy, err_zero, add_zero, show a.v i 0 = 0 by rfl, sub_zero] at ht
      simpa [spacing] using ht.symm
    unfold z G E
    rw [lift_add,hv,hv]
    abel
  have hh : ‖a.E 1‖^2 ≤ (p.L*p.R)^2 := by
    have hj := Finset.single_le_sum (f := fun k : ℕ => ((k : ℝ)+1)^2 * ‖a.E k‖^2)
      (s := Finset.range (a.c.N+1)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (show 1 < a.c.N+1 by have := h.hn; omega))
    have hl := hj.trans (a.combined h)
    norm_num at hl
    linarith [sq_nonneg ‖a.E 1‖]
  have hn : ‖liftCode a.c.s z‖^2 ≤ 4 * (p.L*p.R)^2 := by
    rw [he]
    linarith only [square_sub (a.G 0) (a.E 1), hh,
      pow_le_pow_left₀ (norm_nonneg _) (a.initial_grad H h.valid.1) 2]
  rw [lift_norm] at hn
  have hs := h.hs
  have hk : (1 : ℝ) ≤ a.c.N := by exact_mod_cast h.hn
  have hc := mul_le_mul_of_nonneg_left (size_bound z 32) (sq_nonneg a.c.s)
  have hd := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ (p.d : ℝ) * a.c.s^2 by positivity)
  suffices (size z : ℝ) ≤ 64 * a.c.N * (p.d + 1 : ℝ) by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [hc,hd,hn,h.grid,show 0 ≤ (a.c.N : ℝ) * a.c.s^2 by positivity,
    show 0 ≤ (a.c.N : ℝ) * p.d * a.c.s^2 by positivity]

def squares (i : Fin 2) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ∑ j, (a.z k i j : ℝ)^2

lemma convert_cost (i : Fin 2) (k : ℕ) :
    a.c.s^2 * a.squares i k = a.variation i k := by
  by_cases hk : k = 0
  · simp [squares,variation,hk]
  simp only [squares,variation,ite_eq_right hk,diff,lift_norm,spacing]
  field_simp

lemma code_cost (h : a.Calibrated) (H : a.Geometry f u) (i : Fin 2) :
    ∑ k ∈ Finset.range a.c.N, a.squares i k ≤
      663552 * a.c.N * ((p.d : ℝ)+1) := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.hs)
  rw [Finset.mul_sum]
  simp only [convert_cost]
  linarith only [(a.summary h H).2 i,h.grid]

lemma packet_size (i : Fin 2) (k : ℕ) :
    2048 * ((a.msg i k).length : ℝ) ≤ a.squares i k +
      2048 * (514 * (p.d : ℝ) + 65 + if k = 0 then 2 * (bound p a.c : ℝ) else 0) := by
  unfold msg wire pack squares
  rw [List.length_append,List.length_replicate]
  by_cases hk : k = 0
  · rw [ite_eq_left hk, List.length_ofFn, ite_eq_left hk, ite_eq_left hk, width]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) p.d]
  · simp only [ite_eq_right hk,FeedbackColoring.length]
    push_cast
    linarith [size_bound (a.z k i) 2048]

lemma traffic (h : a.Calibrated) (H : a.Geometry f u) :
    ∑ k ∈ Finset.range a.c.N, a.bits k ≤ a.c.N * (2048 * (p.d+1)) := by
  have hw (i : Fin 2) : ∑ k ∈ Finset.range a.c.N, (a.msg i k).length ≤
      a.c.N * (1024*(p.d+1)) := by
    have ht := Finset.sum_le_sum (s := Finset.range a.c.N) fun k _ => a.packet_size i k
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_ite_eq'] at ht
    rw [ite_eq_left (Finset.mem_range.mpr h.hn), ← Nat.cast_sum] at ht
    unfold bound at ht
    push_cast at ht
    have hc := a.code_cost h H i
    have ha : (∑ k ∈ Finset.range a.c.N, ((a.msg i k).length : ℝ)) ≤
        (a.c.N : ℝ) * (1024*((p.d : ℝ)+1)) := by
      linarith only [hc,ht,Nat.cast_nonneg (α := ℝ) a.c.N,
        show 0 ≤ (a.c.N : ℝ)*p.d by positivity]
    exact_mod_cast ha
  unfold bits
  rw [Finset.sum_add_distrib]
  linarith only [hw 0,hw 1]

end Trial

end

end LongTails.Proofs.TimedFeedback
