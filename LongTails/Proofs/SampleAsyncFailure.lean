import LongTails.Proofs.SampleAsyncResidual
import LongTails.Proofs.SampleAsyncLaw
import LongTails.Proofs.SampleAsyncScaling

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync
open scoped RealInnerProductSpace
noncomputable section

namespace LongTails.Proofs.SampleAsync

open LongTails.Proofs.AbcChain LongTails.Proofs.AbcHardFunction LongTails.Proofs.AbcHardGeometry
open LongTails.Proofs.AbcHardOracle LongTails.Proofs.AbcHardExecution
open LongTails.Proofs.FiniteSumNondualLowerComponents LongTails.Proofs.SmoothConvexFiniteGeometry

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open LongTails.Proofs.FiniteSumNondualLowerBound LongTails.Proofs.FiniteSumNondualLowerAveraging

variable {p : Params} {M d n H : ℕ}

def wins (A : Server p) (N : ℕ) (f : Point p → ℝ)
    (O : Oracle (Point p) (Reply p)) :=
  spec.successful p f
    (fun z : A.Seed × ((k : ℕ) → O.Seed k) => execute O A (fun _ => N) z.1 z.2)
    ⟨(A.law : Measure A.Seed).prod (O.law : Measure ((k : ℕ) → O.Seed k)), inferInstance⟩

lemma risk [NeZero H] (A : Server p) (N : ℕ) (b : Blocks M d p.d) (S : Scale)
    (π : MapSet M n d)
    (h : wins A N (target b S π p.x0) (hard (p := p) H b S π)) :
    let P := (A.law : Measure A.Seed).prod (draws H)
    let L := fun z : A.Seed × (ℕ → Fin H) =>
      ‖full b S π p.x0 (returned A z.1 b S z.2 N π)‖^2
    Integrable L P ∧ ∫ z, L z ∂P ≤ p.ε^2 := by
  let O := hard (p := p) H b S π
  let out := fun z : A.Seed × ((k : ℕ) → O.Seed k) => execute O A (fun _ => N) z.1 z.2
  let Q := (A.law : Measure A.Seed).prod (O.law : Measure ((k : ℕ) → O.Seed k))
  let Y := fun z => ‖gradient (target b S π p.x0) (out z)‖^2
  have hi : Integrable Y Q := h.2.1
  have hu : ∫ z, Y z ∂Q ≤ p.ε^2 := h.2.2
  let tr : A.Seed × (ℕ → Fin H) → A.Seed × ((k : ℕ) → O.Seed k) := fun z => (z.1,prefixes p z.2)
  have he : MeasurePreserving tr ((A.law : Measure A.Seed).prod (draws H)) Q :=
    consistent p (tape H) (A.law : Measure A.Seed)
  intro P L
  have hy : L = Y ∘ tr := by
    funext z
    dsimp only [L,Y,Function.comp_apply]
    exact congrArg (fun v => ‖v‖^2) (grad_eq b S π p.x0 (out (tr z))).symm
  rw [hy]
  refine ⟨(he.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  apply le_trans _ hu
  apply le_of_eq
  have hx : AEStronglyMeasurable Y (P.map tr) := by
    rw [show P.map tr = Q from he.map_eq]
    exact hi.aestronglyMeasurable
  have hh := integral_map he.measurable.aemeasurable hx
  rw [show P.map tr = Q from he.map_eq] at hh
  exact hh.symm

lemma defeat [NeZero H] (hv : spec.valid p) (A : Server p) (N : ℕ)
    (b : Blocks M d p.d) (S : Scale) (hf : Fits p M n H S)
    (ha : (S.a/S.lam)^2 * M = 1024*p.ε^2)
    (hd : n + 1 + 2^31 * (N+1) * (n+1)^3 ≤ d+1)
    (hb : 8*(p.W.val+N) ≤ (n+1)*speed p M H) :
    ∃ π : MapSet M n d, ¬ wins A N (target b S π p.x0) (hard (p := p) H b S π) := by
  by_contra! hcon
  have hc : 0 < Fintype.card (CoordinateWords (d+1) n) :=
    coordinateWords_card_pos _ _ (by omega)
  have : Nonempty (CoordinateWords (d+1) n) := Fintype.card_pos_iff.mp hc
  let U := Seeds M d n
  let P := (A.law : Measure A.Seed).prod (draws H)
  let F := fun (w : U) (z : A.Seed × (ℕ → Fin H)) =>
    ‖full b S (embed w) p.x0 (returned A z.1 b S z.2 N (embed w))‖^2
  have hf' (w : U) : Integrable (F w) P ∧ (∫ z, F w z ∂P) ≤ p.ε^2 :=
    risk A N b S (embed w) (hcon (embed w))
  let C := (Fintype.card U : ℝ)
  let R := fun z : A.Seed × (ℕ → Fin H) => ∑ i : Fin M, (7/8 - bill p i z.2 N / ((n:ℝ)+1))
  have hr : Integrable R P ∧ (M:ℝ)/2 ≤ ∫ z, R z ∂P :=
    summed_bill p hf.size n N hb (A.law : Measure A.Seed)
  have hm : (∫ z, (S.a/S.lam)^2 * (R z * C) ∂P) ≤
      ∫ z, 400 * ∑ w : U, F w z ∂P :=
    integral_mono ((hr.1.mul_const C).const_mul _) ((integrable_finsetSum Finset.univ
      (fun w _ => (hf' w).1)).const_mul _) (fun z => pointwise A z.1 b S z.2 N hd)
  rw [integral_const_mul, integral_mul_const, integral_const_mul,
    integral_finsetSum Finset.univ (fun w _ => (hf' w).1)] at hm
  have he : ∑ w, (∫ z, F w z ∂P) ≤ C * p.ε^2 := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun w _ => (hf' w).2)).trans
    simp [C]
  have hC : 0 < C := by unfold C U Seeds; positivity
  have hp := hv.2.2.2.2
  have hl := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr.2 hC.le)
    (sq_nonneg (S.a/S.lam))
  have hh := congrArg (fun r : ℝ => r*C) ha
  linarith [mul_pos (sq_pos_of_pos hp) hC]


lemma hard_parameters (hv : spec.valid p) (hk : 16 ≤ links p) :
    ∃ M H : ℕ, 0 < M ∧ M ≤ many p ∧ 0 < H ∧ factor p ≤ speed p M H ∧
      ∃ S : Scale, Fits p M (links p - 1) H S ∧ (S.a/S.lam)^2 * M = 1024*p.ε^2 := by
  have he : (((links p - 1 : ℕ):ℝ)+1) = links p := by
    exact_mod_cast (show links p - 1 + 1 = links p by omega)
  have hl := links_range hv
  rw [← he] at hl
  have hr : 1 ≤ rare p := by unfold rare; omega
  have hm : 1 ≤ many p := by unfold many; omega
  rcases le_total (many p) (p.W.val * rare p) with h|h
  · obtain ⟨h₁,h₂⟩ := rare_range hv hk
    refine ⟨1,rare p,Nat.zero_lt_one,hm,hr,?_,choose_scale hv Nat.zero_lt_one hr hl h₁ ?_⟩
    · simp [factor,speed,h]
    · simpa only [Nat.cast_one,one_mul] using h₂
  · obtain ⟨h₁,h₂⟩ := many_range hv hk
    refine ⟨many p,many p,hm,le_rfl,hm,?_,choose_scale hv hm le_rfl hl h₁ h₂⟩
    rw [factor,max_eq_right h,speed]
    split
    · exact Nat.le_mul_of_pos_left _ p.W.property
    · exact le_rfl

lemma hard_exists (hv : spec.valid p) (A : Server p) (N : ℕ) (hk : 16 ≤ links p)
    (hN : N < links p * factor p / 16)
    (hd : many p * (links p + 2^31 * (links p * factor p / 16 + 1) * links p^3) ≤ p.d.val) :
    ∃ f O, spec.admissible p f O ∧ ¬ wins A N f O := by
  obtain ⟨M,H,_,hm,hh,hf,S,hs,ha⟩ := hard_parameters hv hk
  have : NeZero H := ⟨hh.ne'⟩
  let d := links p + 2^31 * (N+1) * links p^3 - 1
  have he : d+1 = links p + 2^31 * (N+1) * links p^3 := by unfold d; omega
  have hd' : M * (d+1) ≤ p.d.val := by
    rw [he]
    apply le_trans _ hd
    gcongr
  obtain ⟨b⟩ := blocks_exist hd'
  have hn : links p-1+1 = links p := by omega
  have hw : p.W.val ≤ factor p :=
    le_trans (Nat.le_mul_of_pos_right _ (show 0 < rare p by unfold rare; omega)) (le_max_left _ _)
  have hb : 8*(p.W.val+N) ≤ (links p-1+1)*speed p M H := by
    rw [hn]
    apply le_trans _ (Nat.mul_le_mul_left (links p) hf)
    have h₁ := Nat.mul_le_mul hk hw
    have h₂ := Nat.div_mul_le_self (links p * factor p) 16
    omega
  obtain ⟨π,hπ⟩ := defeat hv A N b S hs ha (by rw [hn,he]) hb
  exact ⟨_,_,allowed b S π hv hs,hπ⟩

end LongTails.Proofs.SampleAsync
