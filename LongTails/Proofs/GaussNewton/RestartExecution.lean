import LongTails.Algorithms.LevelRestartedGaussNewton
import LongTails.Proofs.GaussNewton.CompositeExecution

open Set Metric OracleTemplate LongTails.GaussNewtonOracle
open LongTails.Algorithms.ProxLinear

noncomputable section
namespace GaussNewton.ConvexModels

variable {E Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ E] in
private lemma average_start (L : ℝ) (hL : 0 < L) (z : E) :
    average L (start z) (start z).u = z := by
  have ha := (weight_spec (A := 0) le_rfl hL).1.ne'
  change (0/(0+weight 0 L)) • z + (weight 0 L/(0+weight 0 L)) • z = z
  simp [ha]

variable (L s : ℝ) (h : Y → ℝ)

private lemma stage_memory (seed : (restarted (E := E) L s h).Seed) (r : ℕ → Reply E Y) (k : ℕ) :
    let t : Stage E := state (restarted L s h) seed r k
    t.inner.x ∈ memory r k ∧ t.inner.u ∈ memory r k ∧ t.anchor ∈ memory r k := by
  let A := restarted (E := E) L s h
  let t : ℕ → Stage E := state A seed r
  induction k with
  | zero => exact ⟨(memory r 0).zero_mem,(memory r 0).zero_mem,(memory r 0).zero_mem⟩
  | succ k ih =>
    obtain ⟨hx,hu,hz⟩ := ih
    let w := (t k).inner
    let v := compositeProx h (average L w w.u) w.u (weight w.A L) (r k)
    have hv : v ∈ memory r (k+1) := prox_mem h _ _ _ r k hu
    have up := seen_mono (fun i ↦ (r i).jacobian.adjoint) (Nat.le_succ k)
    have hw : average L w v ∈ memory r (k+1) := average_mem L (up hx) hv
    change let z := levelUpdate L s h (t k) (r k)
           z.inner.x ∈ _ ∧ z.inner.u ∈ _ ∧ z.anchor ∈ _
    unfold levelUpdate
    dsimp only
    split
    · exact ⟨hw,hw,hw⟩
    · exact ⟨hw,hv,up hz⟩

lemma restarted_allowed : SpanAlgorithm (restarted (E := E) L s h) := by
  intro seed r k
  obtain ⟨hx,hu,hz⟩ := stage_memory L s h seed r k
  exact ⟨average_mem L hx hu,hz⟩

variable {L s h}
variable (I : Instance E Y) (O : Oracle E (Reply E Y)) (ho : Exact I O) (hL : 0 < L)
  (hc : ConvexOn ℝ univ h) (hl : LipschitzWith 1 h)

include hc hl hL in
private lemma advance_trace {z u y : ℕ → E} {a : ℕ → ℝ}
    (run : Accelerated (fun w ↦ linearModel h (I.F w) (I.J w) w) (fun _ ↦ L) a z u y)
    (i : ℕ) (r : Reply E Y) (hr : r.residual = I.F (y i)) (hj : r.jacobian = I.J (y i)) :
    advance L (compositeProx h) ⟨z i,u i,a i⟩ r = ⟨z (i+1),u (i+1),a (i+1)⟩ := by
  let t : Iterate E := ⟨z i,u i,a i⟩
  have center : average L t t.u = y i := by rw [run.center i, run.weights]; rfl
  have ha := (weight_spec (weight_nonneg run (fun _ ↦ hL) i) hL).1
  have prox := composite_prox h hc hl (y i) (u i) r ha
  rw [hr,hj] at prox
  have eq := prox_unique (linearModel_convex hc _ _ _) ha.le prox (run.prox i)
  change Iterate.mk (average L t (compositeProx h (average L t t.u) (u i) _ r))
    (compositeProx h (average L t t.u) (u i) _ r) _ = _
  rw [center]
  change Iterate.mk (average L t (compositeProx h (y i) (u i) (weight (a i) L) r))
    (compositeProx h (y i) (u i) (weight (a i) L) r) (a i+weight (a i) L) = _
  rw [eq, run.average i, run.weights]
  rfl

variable (seed : (restarted (E := E) L s h).Seed) (ξ : (k : ℕ) → O.Seed k)

private def frames (k : ℕ) : Stage E :=
  let A := restarted (E := E) L s h
  state A seed (replies A O seed ξ) k

include ho in
private lemma next_value (k : ℕ) :
    let A := restarted (E := E) L s h
    let t := frames O seed ξ k
    let r := replies A O seed ξ k
    let v := (advance L (compositeProx h) t.inner r).x
    r.value v = I.F v := by
  intro A t r v
  apply value_exact A O seed ξ I ho k
  have pts := stage_memory L s h seed (replies A O seed ξ) k
  apply average_mem L (seen_mono _ (Nat.le_succ k) pts.1)
  exact prox_mem h _ _ _ _ k pts.2.1

include ho hL in
private lemma level_consistent (k : ℕ) :
    let A := restarted (E := E) L s h
    let t := frames O seed ξ k
    let r := replies A O seed ξ k
    t.gap.getD (h r.residual-s) = h (I.F t.anchor)-s := by
  let A := restarted (E := E) L s h
  let t := frames O seed ξ
  let r := replies A O seed ξ
  have inv (j : ℕ) : (t j).gap = some (h (I.F (t j).anchor)-s) ∨ t j = restart (t j).anchor := by
    induction j with
    | zero => exact Or.inr rfl
    | succ j ih =>
      have consistent : (t j).gap.getD (h (r j).residual-s) = h (I.F (t j).anchor)-s := by
        rcases ih with hgap | hfresh
        · rw [hgap]; rfl
        · have hx := (replies_exact A O seed ξ I ho j).1
          change (r j).residual = I.F (average L (t j).inner (t j).inner.u) at hx
          have hquery := congrArg (fun v : Stage E ↦ average L v.inner v.inner.u) hfresh
          change _ = average L (start (t j).anchor) (start (t j).anchor).u at hquery
          rw [average_start L hL] at hquery
          rw [hquery] at hx
          have hnone : (t j).gap = none := congrArg Stage.gap hfresh
          rw [hnone, hx]
          rfl
      change let z := levelUpdate L s h (t j) (r j)
             z.gap = some (h (I.F z.anchor)-s) ∨ z = restart z.anchor
      unfold levelUpdate
      dsimp only
      split
      · exact Or.inr rfl
      · exact Or.inl (congrArg some consistent)
  rcases inv k with hgap | hfresh
  · change (t k).gap.getD _ = _
    rw [hgap]; rfl
  · have hx := (replies_exact A O seed ξ I ho k).1
    change (r k).residual = I.F (average L (t k).inner (t k).inner.u) at hx
    have hquery := congrArg (fun v : Stage E ↦ average L v.inner v.inner.u) hfresh
    change _ = average L (start (t k).anchor) (start (t k).anchor).u at hquery
    rw [average_start L hL] at hquery
    rw [hquery] at hx
    change (t k).gap.getD (h (r k).residual-s) = _
    have hnone : (t k).gap = none := congrArg Stage.gap hfresh
    rw [hnone,hx]
    rfl

include ho hL in
private lemma update_level (k : ℕ) :
    let A := restarted (E := E) L s h
    let t := frames O seed ξ k
    let r := replies A O seed ξ k
    let f := h ∘ I.F
    let gap := f t.anchor-s
    let v := advance L (compositeProx h) t.inner r
    frames O seed ξ (k+1) =
      if f v.x-s ≤ gap/2 then restart v.x else ⟨v,t.anchor,some gap⟩ := by
  intro A t r f gap v
  change levelUpdate L s h t r = _
  unfold levelUpdate
  dsimp only
  rw [show t.gap.getD (h r.residual-s) = gap from level_consistent I O ho hL seed ξ k,
    show r.value v.x = I.F v.x from next_value I O ho seed ξ k]
  rfl

include ho hL hc hl in
private lemma reach_stage {z : ℕ → E} {cost : ℕ → ℕ}
    {x u y : ℕ → ℕ → E} {a : ℕ → ℕ → ℝ}
    (run : Restarted (h ∘ I.F) (fun w ↦ linearModel h (I.F w) (I.J w) w)
      L s z cost x u y a) (j n : ℕ) (init : frames O seed ξ n = restart (z j)) :
    frames O seed ξ (n + cost j) = restart (z (j+1)) := by
  let A := restarted (E := E) L s h
  let t := frames O seed ξ
  let r := replies A O seed ξ
  let f := h ∘ I.F
  let inner := fun i ↦ Iterate.mk (x j i) (u j i) (a j i)
  have runj := run.run j
  have step (i : ℕ) (hframe : (t (n+i)).inner = inner i) :
      advance L (compositeProx h) (t (n+i)).inner (r (n+i)) = inner (i+1) := by
    have center : average L (inner i) (inner i).u = y j i := by
      rw [runj.center i,runj.weights]; rfl
    obtain ⟨hr,hj⟩ := replies_exact A O seed ξ I ho (n+i)
    change (r (n+i)).residual = I.F (average L (t (n+i)).inner (t (n+i)).inner.u) at hr
    change (r (n+i)).jacobian = I.J (average L (t (n+i)).inner (t (n+i)).inner.u) at hj
    rw [hframe,center] at hr hj
    rw [hframe]
    exact advance_trace I hL hc hl runj i _ hr hj
  have before (i : ℕ) (hi : i < cost j) :
      (t (n+i)).inner = inner i ∧ (t (n+i)).anchor = z j := by
    induction i with
    | zero =>
      change (frames O seed ξ n).inner = _ ∧ (frames O seed ξ n).anchor = _
      rw [init]
      simp [inner,restart,start,runj.start,runj.zero,run.initial]
    | succ i ih =>
      obtain ⟨hframe,hanchor⟩ := ih (by omega)
      have cut := run.earlier j (i+1) (by omega) hi
      have upd := update_level I O ho hL seed ξ (n+i)
      change t (n+i+1) = (if f (advance L (compositeProx h) (t (n+i)).inner (r (n+i))).x - s ≤
        (f (t (n+i)).anchor-s)/2 then _ else _) at upd
      rw [step i hframe,hanchor] at upd
      rw [ite_eq_right (not_le_of_gt cut)] at upd
      exact ⟨congrArg Stage.inner upd,congrArg Stage.anchor upd⟩
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (run.positive j).ne'
  obtain ⟨hf,ha⟩ := before i (by omega)
  have upd := update_level I O ho hL seed ξ (n+i)
  change t (n+i+1) = (if f (advance L (compositeProx h) (t (n+i)).inner (r (n+i))).x - s ≤
    (f (t (n+i)).anchor-s)/2 then _ else _) at upd
  rw [step i hf,ha] at upd
  have finish : (inner (i+1)).x = z (j+1) := by simpa [inner,hi] using run.next j
  rw [finish,ite_eq_left (run.accept j)] at upd
  simpa only [hi,Nat.add_assoc] using upd

include ho hL hc hl in
lemma restart_budget {γ ε Δ : ℝ} (hγ : 0 < γ) (he : 0 < ε) (he' : ε ≤ γ^2/(2*L))
    (hm : Model (h ∘ I.F) (fun w ↦ linearModel h (I.F w) (I.J w) w) L 0)
    (ct : Continuous (h ∘ I.F)) (ne : ∃ z, h (I.F z) = s) (opt : ∀ z, s ≤ h (I.F z))
    (sharp : ∀ z, h (I.F z) ≤ h (I.F 0) → γ*infDist z {w | h (I.F w) = s} ≤ h (I.F z)-s)
    (gap : h (I.F 0)-s ≤ Δ) (N : ℕ)
    (cap : (4+2*Real.sqrt 2)*Real.sqrt (L*Δ/γ^2)+Real.logb 2 (Real.logb 2 (γ^2/(L*ε)))+1 ≤ N) :
    h (I.F (execute O (restarted L s h) (fun _ ↦ N) seed ξ))-s ≤ ε := by
  let f := h ∘ I.F
  let t := frames O seed ξ
  obtain ⟨z,cost,x,u,y,a,hz,run⟩ := exists_restarted (f := f) 0 hm hL hγ
    (fun w v a ha ↦ linearModel_prox_exists hl _ _ w v ha) ct ne opt sharp
  have levelSharp : ∀ w, f w ≤ f (z 0) → γ*infDist w {v | f v = s} ≤ f w-s := hz ▸ sharp
  obtain ⟨j,hit,spent⟩ := level_restart_complexity hm hL hγ he he' ct ne opt levelSharp run
  have stages (i : ℕ) : t (∑ l ∈ Finset.range i, cost l) = restart (z i) := by
    induction i with
    | zero => simp [hz,t,frames,state,restarted]
    | succ i ih =>
      rw [Finset.sum_range_succ]
      exact reach_stage I O ho hL hc hl seed ξ run i _ ih
  have mono : Antitone (fun k ↦ f (t k).anchor-s) := by
    apply antitone_nat_of_succ_le
    intro k
    have upd := update_level I O ho hL seed ξ k
    change f (frames O seed ξ (k+1)).anchor-s ≤ _
    rw [upd]
    split
    next ht =>
      change _ ≤ (f (t k).anchor-s)/2 at ht
      exact ht.trans (by have := opt (t k).anchor; dsimp [f] at *; linarith)
    next => exact le_rfl
  have bound : (∑ i ∈ Finset.range j, cost i) ≤ N := by
    suffices H : ((∑ i ∈ Finset.range j, cost i : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast H
    apply spent.trans (le_trans _ cap)
    rw [hz]
    gcongr
    exact gap
  rw [execution_output]
  change f (t N).anchor-s ≤ ε
  apply (mono bound).trans
  dsimp only
  rw [stages j]
  exact hit

end GaussNewton.ConvexModels
