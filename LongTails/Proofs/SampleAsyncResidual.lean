import LongTails.Proofs.SampleAsyncSimulation
import LongTails.Proofs.SampleAsyncAveraging

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
open scoped RealInnerProductSpace
noncomputable section

namespace LongTails.Proofs.SampleAsync

open LongTails.Proofs.AbcChain LongTails.Proofs.AbcHardFunction LongTails.Proofs.AbcHardGeometry
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcHardExecution
open LongTails.Proofs.FiniteSumNondualLowerComponents LongTails.Proofs.SmoothConvexFiniteGeometry

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open Classical LongTails.Proofs.FiniteSumNondualLowerBound
open LongTails.Proofs.FiniteSumNondualLowerAveraging

variable {p : Params} {M d n H : ℕ}

abbrev Seeds (M d n : ℕ) := Fin M → CoordinateWords (d+1) n

def embed (w : Seeds M d n) : MapSet M n d := fun j => coordinateEmbedding (w j)

def testPoint (A : Server p) (a : A.Seed) (b : Blocks M d p.d) (S : Scale)
    (s : ℕ → Fin H) (i : Fin M) (N : ℕ) (j : Fin (N+1)) (π : MapSet M n d) :=
  let z := sim A a b S π s i j.val
  part b S p.x0 (if j.val < N then (A.query z.1).2 else A.output z.1) i

variable [NeZero H]

def returned (A : Server p) (a : A.Seed) (b : Blocks M d p.d) (S : Scale)
    (s : ℕ → Fin H) (N : ℕ) (π : MapSet M n d) :=
  execute (hard (p := p) H b S π) A (fun _ => N) a (prefixes p s)

def energy (A : Server p) (a : A.Seed) (b : Blocks M d p.d) (S : Scale)
    (s : ℕ → Fin H) (i : Fin M) (N : ℕ) (π : MapSet M n d) :=
  400 * ‖slope (π i) (part b S p.x0 (returned A a b S s N π) i)‖^2

set_option maxHeartbeats 600000 in
lemma slot_bound (A : Server p) (a : A.Seed) (b : Blocks M d p.d) (S : Scale)
    (s : ℕ → Fin H) (i : Fin M) (N : ℕ)
    (hd : n + 1 + 2^31 * (N+1) * (n+1)^3 ≤ d+1) :
    (7/8 - bill p i s N / ((n:ℝ)+1)) * Fintype.card (Seeds M d n) ≤
      ∑ w : Seeds M d n, energy A a b S s i N (embed w) := by
  have hc : 0 < Fintype.card (CoordinateWords (d+1) n) :=
    coordinateWords_card_pos _ _ (by omega)
  have : Nonempty (CoordinateWords (d+1) n) := Fintype.card_pos_iff.mp hc
  apply average_slot i (fun w : Seeds M d n => energy A a b S s i N (embed w))
  intro w
  let r := fun j : Fin (N+1) => min (depth p s i j.val) (n+1)
  let group := fun e : Fin (n+1) ↪ Fin (d+1) => Function.update (embed w) i e
  let probe := fun j e => testPoint A a b S s i N j (group e)
  have he (v : CoordinateWords (d+1) n) :
      embed (Function.update w i v) = group (coordinateEmbedding v) := by
    funext j
    simp only [embed,group,Function.update_apply]
    split <;> rfl
  have hp (j : Fin (N+1)) (e f : Fin (n+1) ↪ Fin (d+1))
      (h : ∀ k : Fin (n+1), k.val < r j → e k = f k) : probe j e = probe j f := by
    have hu : ∀ l, l ≠ i → group e l = group f l := by
      intro l hl
      simp only [group,Function.update_of_ne hl]
    have hs := sim_prefix A a b S (group e) (group f) s i j.val hu (by
      intro k hk
      simp only [group,Function.update_self]
      exact h k (lt_min hk k.isLt))
    simp only [probe,testPoint,hs]
  have hc' : 0 ≤ bill p i s N := (Nat.cast_nonneg _).trans (depth_bill _ _ _ _)
  simp_rw [he]
  refine average_probes r (fun _ => min_le_right _ _) probe hp hd _ (by positivity)
    _ (fun _ => by unfold energy; positivity) ?_
  intro v hv
  let e := coordinateEmbedding v
  let π := group e
  have hi : π i = e := Function.update_self _ _ _
  by_cases h : n+1 ≤ depth p s i N
  · have hh : (n:ℝ)+1 ≤ bill p i s N := le_trans (by exact_mod_cast h) (depth_bill _ _ _ _)
    have h1 := (one_le_div (by positivity : 0 < (n:ℝ)+1)).mpr hh
    exact (sub_nonpos.mpr h1).trans (by unfold energy; positivity)
  have hh (t : ℕ) (ht : t < N) :
      let x := part b S p.x0 (A.query (sim A a b S π s i t).1).2 i
      ‖x‖ ≤ 2 * radius n → ∀ k : Fin (n+1), depth p s i t ≤ k.val → |sel (π i) x k| ≤ 1/4 := by
    intro x hx k hk
    have ha : probe ⟨t,by omega⟩ e = x := by simp only [probe,testPoint,ite_eq_left ht]; rfl
    rw [hi,← ha]
    exact unseen hv _ (ha.symm ▸ hx) _ ((min_le_left _ _).trans hk)
  have ha : probe (Fin.last N) e = part b S p.x0 (returned A a b S s N π) i := by
    unfold returned
    rw [same A a b S π s i N hh]
    simp only [probe,testPoint,Fin.val_last,lt_self_iff_false,↓reduceIte]
    rfl
  have hl : 1/20 ≤ ‖slope (π i) (part b S p.x0 (returned A a b S s N π) i)‖ := by
    rw [hi,← ha]
    apply slope_large
    intro hx
    apply unseen hv (Fin.last N) hx
    simp only [r,Fin.val_last]
    omega
  change _ ≤ 400 * ‖slope (π i) (part b S p.x0 (returned A a b S s N π) i)‖^2
  apply le_trans (sub_le_self 1 (div_nonneg hc' (by positivity : 0 ≤ (n:ℝ)+1)))
  exact (show (1:ℝ) ≤ 400 * (1/20:ℝ)^2 by norm_num).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 2) (by norm_num))

lemma pointwise (A : Server p) (a : A.Seed) (b : Blocks M d p.d) (S : Scale)
    (s : ℕ → Fin H) (N : ℕ)
    (hd : n + 1 + 2^31 * (N+1) * (n+1)^3 ≤ d+1) :
    (S.a/S.lam)^2 * ((∑ i : Fin M, (7/8 - bill p i s N / ((n:ℝ)+1))) *
      Fintype.card (Seeds M d n)) ≤
      400 * ∑ w : Seeds M d n,
        ‖full b S (embed w) p.x0 (returned A a b S s N (embed w))‖^2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i => fun _ => slot_bound A a b S s i N hd
  rw [← Finset.sum_mul,Finset.sum_comm] at hs
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg (S.a/S.lam))).trans
  apply le_of_eq
  simp only [energy,full_sq,← Finset.mul_sum]
  ring

end LongTails.Proofs.SampleAsync
