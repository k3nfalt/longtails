import LongTails.Proofs.SeparableLogisticIsotonic.CalendarAssembly

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
noncomputable section
open CalendarProduct LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {I J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [DecidableEq J]
variable (A : Trace I E) (B : Trace J F) {ell G : ℝ} (h : Room A B ell G)

include h in
lemma dormant {k : ℕ} (before : k<(A.length+1)*B.length)
    (i : I ⊕ J) (other : i≠event A B k) :
    G ≤ ⟪point A B ell k,feature A B ell i⟫-threshold A B ell i := by
  obtain ⟨qb,ra,_⟩:=clock before
  let r:=k%(A.length+1)
  let q:=k/(A.length+1)
  have prev : point A B ell k=combine (A.pos r) (B.pos q):=ite_eq_right before.ne
  rw [prev]
  cases i with
  | inl i =>
    simp only [feature,threshold,Sum.elim_inl,dot,inner_zero_right,add_zero]
    by_cases sm:r<A.length
    · have act:event A B k=Sum.inl (A.event r):=ite_eq_left sm
      have diff:i≠A.event r:=fun e=>other (act ▸ congrArg Sum.inl e)
      exact h.innerGap.trans (A.inactive _ sm i diff)
    · have done:r=A.length:=by change r≤A.length at ra;omega
      rw [done];exact h.innerGap.trans (A.post i)
  | inr j =>
    let s:=pitch B ell j
    have mem:s∈({0,ell}:Set ℝ):=pitch_mem ..
    have hp:=h.positive j s mem
    let m:=mass A.axis (A.pos A.length) (B.dose j) s
    have paid:G*m≤B.dose j*B.gap:=h.cold j s mem
    have bg:0≤B.gap:=(mul_nonneg_iff_of_pos_left (B.positive j)).mp ((mul_nonneg h.gapNonneg hp.le).trans paid)
    change G ≤ ⟪combine (A.pos r) (B.pos q),macroRow A.axis (A.pos A.length) (B.row j) (B.dose j) s⟫ -
      cut A.axis (A.pos A.length) (B.dose j) s (B.threshold j)
    rw [CalendarProduct.read,le_div_iff₀ hp]
    by_cases sm:r<A.length
    · have weak:0≤⟪B.pos q,B.row j⟫-B.threshold j:=by
        by_cases same:j=B.event q
        · rw [same,B.active _ qb,sub_self]
        · exact bg.trans (B.inactive _ qb j same)
      have sn:0≤s ∧ s≤ell:=by rcases mem with z|z <;> simp_all [Set.mem_singleton_iff,h.shift]
      have le:⟪A.pos A.length-A.pos r,A.axis⟫ ≤ progress A A.length := by
        rw [inner_sub_left];exact sub_le_self _ (extent A sm.le).1
      have product:=mul_le_mul_of_nonneg_left le sn.1
      have cost:=mul_le_mul_of_nonneg_right sn.2 (extent A le_rfl).1
      have charge:=h.pending j s mem
      linarith only [A.terminal _ sm,product,cost,charge,mul_nonneg (B.positive j).le weak]
    · have done:r=A.length:=by change r≤A.length at ra;omega
      have act:event A B k=Sum.inr (B.event q):=ite_eq_right sm
      have diff:j≠B.event q:=fun e=>other (act ▸ congrArg Sum.inr e)
      rw [done,sub_self,inner_zero_left,inner_zero_left,mul_zero,sub_zero,zero_add]
      exact paid.trans (mul_le_mul_of_nonneg_left (B.inactive _ qb j diff) (B.positive j).le)

include h in
lemma finalCold (i : I ⊕ J) :
    G ≤ ⟪point A B ell ((A.length+1)*B.length),feature A B ell i⟫-threshold A B ell i := by
  rw [finish]
  cases i with
  | inl i =>
    simp only [feature,threshold,Sum.elim_inl,dot,inner_zero_right,add_zero,real_inner_smul_left,A.sep,mul_one]
    exact h.terminalBias i
  | inr j =>
    let s:=pitch B ell j
    have mem:s∈({0,ell}:Set ℝ):=pitch_mem ..
    have hp:=h.positive j s mem
    apply ((le_div_iff₀ hp).mpr (h.cold j s mem)).trans
    exact after A.axis (A.pos A.length) _ _ hp (B.positive j).le (B.post j) (by simpa using mem) h.square

def compose : Trace (I ⊕ J) (WithLp 2 (E×F)) where
  length := (A.length+1)*B.length
  event := event A B
  row := feature A B ell
  dose := pulse A B ell
  threshold := threshold A B ell
  pos := point A B ell
  axis := combine A.axis B.axis
  last := .inr B.last
  gap := G
  slack := B.slack-ell*progress A A.length
  nonempty := Nat.mul_pos (Nat.zero_lt_succ _) B.nonempty
  origin := start A B
  positive i := by cases i with
    | inl i => exact A.positive i
    | inr j => exact h.positive j _ (pitch_mem ..)
  sep i := by cases i with
    | inl i => simp only [feature,Sum.elim_inl,dot,inner_zero_right,add_zero,A.sep]
    | inr j => exact separates _ _ _ _ (h.positive j _ (pitch_mem ..)) (B.sep j)
  endEvent _ := lastEvent A B
  move _ := moves A B h
  active _ := contact A B
  inactive _ := dormant A B h
  post := finalCold A B h
  terminal k before := by
    obtain ⟨qb,ra,_⟩:=clock before
    rw [finish]
    have prev : point A B ell k=combine (A.pos (k%(A.length+1))) (B.pos (k/(A.length+1))):=ite_eq_right before.ne
    rw [prev]
    exact exitGap _ _ _ _ h.shift (extent A ra).2 (B.terminal _ qb)

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
