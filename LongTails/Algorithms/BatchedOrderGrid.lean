import LongTails.Setups.BatchedOrderConvex

open scoped Classical

namespace LongTails.Algorithms.BatchedOrderGrid

open LongTails.Setups.BatchedOrderConvex

abbrev Grid (d J : ℕ) := Fin d → Fin J

noncomputable def pos {d : ℕ} (base : EuclideanSpace ℝ (Fin d)) (h : ℝ) (t : Fin d → ℕ) :=
  base + h • WithLp.toLp 2 (fun i => (t i : ℝ))

noncomputable def interior {d J : ℕ} (base : EuclideanSpace ℝ (Fin d)) (h : ℝ) (s : Grid d J) :=
  pos base h (fun i => (s i).val + 1)

noncomputable def feasible (p : Params) (x : Point p) : Ball p :=
  if h : x ∈ Metric.closedBall (0 : Point p) p.R then ⟨x,h⟩
  else ⟨0,Metric.mem_closedBall_self p.R.coe_nonneg⟩

noncomputable def probe (p : Params) (y : Point p) (step : ℝ) (v : Point p) : Ball p × Ball p :=
  (feasible p y, feasible p (y + step • v))

end LongTails.Algorithms.BatchedOrderGrid
