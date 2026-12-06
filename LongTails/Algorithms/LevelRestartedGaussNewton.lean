import LongTails.Algorithms.AcceleratedProxLinear

noncomputable section
namespace LongTails.Algorithms.ProxLinear

open OracleTemplate LongTails.GaussNewtonOracle
universe u
variable {E Y : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

structure Stage (E : Type*) where
  inner : Iterate E
  anchor : E
  gap : Option ℝ

def restart (z : E) : Stage E := ⟨start z, z, none⟩

def levelUpdate (L s : ℝ) (h : Y → ℝ) (t : Stage E) (r : Reply E Y) : Stage E :=
  let g := t.gap.getD (h r.residual-s)
  let next := advance L (compositeProx h) t.inner r
  if h (r.value next.x)-s ≤ g/2 then restart next.x else ⟨next, t.anchor, some g⟩

def restarted (L s : ℝ) (h : Y → ℝ) : Algorithm E (Reply E Y) E where
  State := Stage E
  initial _ := restart 0
  query t := (0, average L t.inner t.inner.u)
  update := levelUpdate L s h
  output t := t.anchor

end LongTails.Algorithms.ProxLinear
