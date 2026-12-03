import LongTails.Proofs.BatchedOrderWindow
import LongTails.Proofs.BatchedOrderSeparation
import LongTails.Proofs.BatchedOrderCuts

open OracleTemplate QueryPlan Finset
open scoped RealInnerProductSpace
open LongTails.Setups.BatchedOrderConvex
open LongTails.Algorithms.BatchedOrderSearch LongTails.Algorithms.BatchedOrderGrid
open LongTails.Algorithms.BatchedOrderFrame

namespace LongTails.Proofs.BatchedOrderStage

open BatchedOrderStencil BatchedOrderWindow BatchedOrderPlan BatchedOrderTangent

structure Tuned {p : Params} {s : ℕ} (J : ℕ) (c : Config p s) (γ : ℝ) : Prop where
  hd : 0 < p.d
  hR : 0 < p.R
  hL : 0 < p.L
  hε : 0 < p.ε
  small : p.ε < p.L*p.R
  noise : 32768*c.κ*γ*p.R ≤ p.ε
  γpos : 0 < γ
  κone : 1 ≤ c.κ
  radius : 64*p.L*c.ρ ≤ p.ε
  ρpos : 0 ≤ c.ρ
  ρR : c.ρ ≤ p.R
  hpos : 0 < c.h
  window : p.d*(c.h*(J+1 : ℕ))+c.h ≤ c.ρ
  precision : 2048*c.κ*p.L*p.R ≤ p.ε * (2:ℝ)^c.k
  dirs : ∀ i, ‖c.V i‖ ≤ 1
  symm : ∀ i, ∃ j, c.V j = -c.V i
  norming : ∀ x, ∃ i, ‖x‖ ≤ c.κ * ⟪x,c.V i⟫

lemma follows_order {p : Params} {s J : ℕ} {U : Type} (c : Config p s) (γ : ℝ) (f : Point p → ℝ)
    {k : ℕ} (q : QueryPlan (Ball p × Ball p) Bool U k) {u : U}
    (h : Follows (Valid (J := J) c γ f) (liftOrder q) u) :
    Follows (fun w : Ball p × Ball p => BatchedOrderVote.valid (f w.1.val) (f w.2.val) (γ*dist w.1 w.2)) q u := by
  induction q with
  | done _ => cases h; exact .done _
  | ask w next ih =>
    cases h with
    | @ask _ _ _ r _ hv hr => exact .ask hv (ih _ hr)

lemma diam {p : Params} {x y : Point p} (hx : x ∈ Metric.closedBall 0 p.R) (hy : y ∈ Metric.closedBall 0 p.R) :
    ‖x-y‖ ≤ 2*p.R := (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.mp hx,mem_closedBall_zero_iff.mp hy])

lemma preserve {p : Params} {s J : ℕ} [NeZero s] (c : Config p s) (γ : ℝ) (ht : Tuned J c γ)
    (f : Point p → ℝ) (hf : ConvexOn ℝ (Metric.closedBall 0 p.R) f)
    (hL : ∀ x y : Ball p, |f x.val-f y.val| ≤ p.L*dist x y) (z : Ball p) (j : Grid p.d J)
    (hj : Valid c γ f (.inl z) (j,false)) (r : Point p)
    (hr : let y := interior (base p c.ρ z) c.h j
          Follows (fun w : Ball p × Ball p => BatchedOrderVote.valid (f w.1.val) (f w.2.val) (γ*dist w.1 w.2))
            (directionPlan c.V (probe p y (c.h/(4*(p.d+1 : ℝ)))) c.κ c.k) r)
    (x : Ball p) (hgap : f x.val+p.ε/2 < f z.val) : ⟪r,x.val-z.val⟫ < 0 := by
  let y := interior (base p c.ρ z) c.h j
  let g := slope f y c.h
  let t := c.h/(4*(p.d+1 : ℝ))
  have hd : (0 : ℝ) < p.d := Nat.cast_pos.mpr ht.hd
  have hd1 : (1 : ℝ) ≤ p.d := by exact_mod_cast ht.hd
  have hrho := inside z j ht.hR ht.ρpos ht.ρR ht.hpos.le ht.window
  have hy : y ∈ Metric.closedBall 0 p.R := by simpa [y] using hrho 0 (by simpa using ht.hpos.le)
  have hmod := model ht.hd hf ht.hpos ht.γpos.le hrho hj
  have hlocal : c.h/(p.d : ℝ) ≤ c.h := (div_le_iff₀ hd).mpr
    (by nlinarith [mul_le_mul_of_nonneg_left hd1 ht.hpos.le])
  have hgn : ‖g‖ ≤ p.L+γ := slope_norm (div_pos ht.hpos hd) ht.hL.le ht.γpos.le f hmod (fun v hv => by
    have hl := lip hL (hrho _ (hv.trans hlocal)) hy
    simpa [y] using hl)
  have hsup := BatchedOrderStencil.tangent_support hf hy g (div_pos ht.hpos hd) hmod x.property
  have hzy := (BatchedOrderWindow.window z ht.hR ht.ρpos ht.ρR ht.hpos.le ht.window).2 j
  have hgeom := BatchedOrderSeparation.separation f ht.hL ht.hR ht.ρpos ht.γpos.le ht.κone
    ht.hε ht.small ht.noise ht.radius (diam x.property hy) (diam x.property z.property)
    hzy hgn (lip hL hy z.property) hsup hgap
  have htp : 0 < t := div_pos ht.hpos (by positivity)
  have hprobe (v : Point p) (hv : ‖v‖ ≤ 3) : ‖t • v‖ ≤ c.h/p.d := by
    rw [norm_smul,Real.norm_of_nonneg htp.le,le_div_iff₀ hd]
    have htlen : t*(4*(p.d+1 : ℝ)) = c.h := div_mul_cancel₀ _ (by positivity)
    nlinarith only [htlen, mul_le_mul_of_nonneg_right hv (mul_nonneg htp.le hd.le),htp.le,
      mul_nonneg htp.le hd.le]
  obtain ⟨β,hβ,he⟩ := BatchedOrderFrame.direction_accuracy _ c.V (probe p y t) g c.k
    (zero_lt_one.trans_le ht.κone) (mul_nonneg (by norm_num) ht.γpos.le) ht.dirs ht.symm ht.norming hgeom.2
    (fun v hv b hb => probe_sign htp ht.γpos.le hv f hy (hrho _ ((hprobe v hv).trans hlocal))
      (hmod _ (hprobe v hv)) b hb) r hr
  exact BatchedOrderSeparation.cut_strict hβ ht.hε (diam x.property z.property) hgeom.1
    (BatchedOrderSeparation.reconstruction ht.hR ht.κone ht.γpos.le ht.small ht.noise
      (by positivity) ht.precision hgn he)

lemma stage_data {p : Params} {s J : ℕ} [NeZero s] (c : Config p s) (γ : ℝ)
    (ht : Tuned J c γ) (f : Point p → ℝ) (hf : ConvexOn ℝ (Metric.closedBall 0 p.R) f)
    (hL : ∀ x y : Ball p, |f x.val-f y.val| ≤ p.L*dist x y) (a b : State p)
    (hS : ∀ x ∈ a.1, ‖x‖ ≤ p.R)
    (h : Follows (Valid (J := J) c γ f) (stage c a) b) :
    let z := feasible p (center a.1)
    b.2 = z :: a.2 ∧ b.1 ⊆ a.1 ∧ a.1.card ≤ (p.d+1)*(a.1.card-b.1.card) ∧
      ∀ x ∈ a.1, f x+p.ε/2 < f z.val → x ∈ b.1 := by
  let z := feasible p (center a.1)
  have hz : center a.1 ∈ Metric.closedBall 0 p.R :=
    mem_closedBall_zero_iff.mpr (BatchedOrderCuts.center_mem _ p.R.coe_nonneg hS)
  have he : z.val = center a.1 := by simp [z,feasible,hz]
  cases h with
  | @ask _ _ _ j _ hj hr =>
    obtain ⟨r,hfoll,rfl⟩ := (follows_map _ _).mp hr
    have hr' := follows_order c γ f _ hfoll
    refine ⟨rfl,filter_subset _ _,?_,?_⟩
    · change a.1.card ≤ (p.d+1)*(a.1.card-(cut a.1 z.val r).card)
      rw [he]
      exact BatchedOrderCuts.cut_count a.1 r
    · intro x hx hgap
      refine mem_filter.mpr ⟨hx,?_⟩
      exact preserve c γ ht f hf hL z j.1 hj r hr' ⟨x,mem_closedBall_zero_iff.mpr (hS x hx)⟩ hgap

end LongTails.Proofs.BatchedOrderStage
