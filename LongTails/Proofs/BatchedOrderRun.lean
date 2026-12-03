import LongTails.Algorithms.BatchedOrderSampling
import LongTails.Proofs.BatchedOrderFrame
import LongTails.Proofs.Execution

open OracleTemplate MeasureTheory
open OracleTemplate.QueryPlan
open LongTails.Algorithms.BatchedOrderSampling
open LongTails.Setups.BatchedOrderConvex

namespace LongTails.Proofs.BatchedOrderRun

variable {Q U V : Type}

abbrev Hist (Q : Type) := List ((Fin 1 × Q) × Reply)

def push (h : Hist Q) (q : Q) (r : Reply) := h ++ [((0,q),r)]

def run (answer : Hist Q → Q → Reply) : {k : ℕ} → QueryPlan Q Reply U k → Hist Q → U × Hist Q
  | _, .done u, h => (u,h)
  | _, .ask q f, h => run answer (f (answer h q)) (push h q (answer h q))

lemma run_length (answer : Hist Q → Q → Reply) {k : ℕ} (p : QueryPlan Q Reply U k) (h : Hist Q) :
    (run answer p h).2.length = h.length+k := by
  induction p generalizing h with
  | done => simp [run]
  | ask q f ih => simp [run,ih,push]; omega

lemma run_map (answer : Hist Q → Q → Reply) {k : ℕ} (p : QueryPlan Q Reply U k) (f : U → V)
    (h : Hist Q) : run answer (map f p) h = (f (run answer p h).1,(run answer p h).2) := by
  induction p generalizing h with
  | done => rfl
  | ask _ _ ih => apply ih

lemma run_bind (answer : Hist Q → Q → Reply) {k m : ℕ} (p : QueryPlan Q Reply U k)
    (f : U → QueryPlan Q Reply V m) (h : Hist Q) :
    run answer (bind p f) h = run answer (f (run answer p h).1) (run answer p h).2 := by
  induction p generalizing h with
  | done => rfl
  | ask _ _ ih => apply ih

lemma execute_run {S : Type} [MeasurableSpace S] (law : ProbabilityMeasure S)
    (q0 : Q) (u0 : U) {k K : ℕ} (plan : S → QueryPlan Q Reply U k)
    (O : Oracle Q Reply) (seed : S) (z : ∀ t, O.Seed t) (hk : k ≤ K) :
    execute O (algorithm law q0 u0 k plan) (fun _ => K) seed z =
      (run (fun h q => O.answer h (0,q) (z h.length)) (plan seed) []).1 := by
  let ans := fun h q => O.answer h (0,q) (z h.length)
  let A := algorithm law q0 u0 k plan
  let step := fun sc : (Σ n, QueryPlan Q Reply U n) × Hist Q =>
    let r := ans sc.2 (query q0 sc.1)
    (update sc.1 r, push sc.2 (query q0 sc.1) r)
  have haux {n : ℕ} (p : QueryPlan Q Reply U n) (h : Hist Q) (l : ℕ) (hl : n ≤ l) :
      output u0 ((step^[l]) (⟨n,p⟩,h)).1 = (run ans p h).1 := by
    induction p generalizing l h with
    | done u =>
      induction l generalizing h with
      | zero => rfl
      | succ l ih =>
        rw [Function.iterate_succ_apply]
        exact ih _ (Nat.zero_le _)
    | @ask n q f ih =>
      cases l with
      | zero => omega
      | succ l =>
        rw [Function.iterate_succ_apply]
        exact ih _ _ _ (by omega)
  change (executeWithTrace O A (fun _ => K) seed z).1 = _
  erw [executeWithTrace_indexed O A K seed z]
  exact haux (plan seed) [] K hk

def credits (h : Hist (Option Q)) := (h.reverse.takeWhile (fun s => s.1.2.isNone)).length

lemma credits_none (h : Hist (Option Q)) (r : Reply) : credits (push h none r) = credits h + 1 := by
  simp [credits,push]

lemma credits_some (h : Hist (Option Q)) (q : Q) (r : Reply) : credits (push h (some q) r) = 0 := by
  simp [credits,push]

def reserved (answer : Hist (Option Q) → Option Q → Reply) :
    (b : ℕ) → Hist (Option Q) → Hist (Option Q)
  | 0,h => h
  | b+1,h => reserved answer b (push h none (answer h none))

lemma reserved_stats (answer : Hist (Option Q) → Option Q → Reply) (b : ℕ) (h : Hist (Option Q)) :
    (reserved answer b h).length = h.length+b ∧ credits (reserved answer b h) = credits h+b := by
  induction b generalizing h with
  | zero => simp [reserved]
  | succ b ih =>
    have hh := ih (push h none (answer h none))
    rw [credits_none] at hh
    simpa [reserved,push,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

lemma run_reserve (ans : Hist (Option Q) → Option Q → Reply) (b : ℕ) {k : ℕ}
    (p : QueryPlan (Option Q) Reply U k) (h : Hist (Option Q)) :
    run ans (reserve b p) h = run ans p (reserved ans b h) := by
  induction b generalizing h with
  | zero => rfl
  | succ b ih => apply ih

def rawBlock {Ξ : Type} (z : (i : ℕ) → Fin (i+1) → Ξ) (b start : ℕ)
    (j : Fin (1+b)) : Ξ := z (start+b) ⟨j.val,by omega⟩

noncomputable def response (p : Params) {Ξ : Type} [MeasurableSpace Ξ]
    (P : ProbabilityMeasure (ℕ → Ξ)) (loss : Ball p → Ξ → ℝ) (z : ∀ k, Fin (k+1) → Ξ)
    (h : History p) (q : Query p) := (orderOracle p P loss).answer h (0,q) (z h.length)

lemma fin_heq {n m : ℕ} (h : n = m) (a : Fin n) (b : Fin m) (hab : a.val = b.val) : HEq a b := by
  subst m
  exact heq_of_eq (Fin.ext hab)

lemma run_batch (p : Params) {Ξ : Type} [MeasurableSpace Ξ] (P : ProbabilityMeasure (ℕ → Ξ))
    (loss : Ball p → Ξ → ℝ) (z : ∀ k, Fin (k+1) → Ξ) (b : ℕ) (hb : 1+b ≤ p.B)
    (h : History p) (hc : credits h = 0) (q : Ball p × Ball p) :
    let a := response p P loss z
    let out := run a (batch b q) h
    out.1 = decide (∑ j, loss q.1 (rawBlock z b h.length j) ≤ ∑ j, loss q.2 (rawBlock z b h.length j)) ∧
      credits out.2 = 0 := by
  let a := response p P loss z
  let H := reserved a b h
  have hh := reserved_stats a b h
  have hlen : H.length = h.length+b := hh.1
  have hbl : blockLength p H = 1+b := by
    change min (min p.B (H.length+1)) (credits H + 1) = _
    rw [show credits H = b by simpa [hc] using hh.2,hlen,min_eq_right (le_min (by omega) (by omega))]
    omega
  dsimp only
  rw [batch,run_reserve]
  change (a H (some q)).getD false = _ ∧ credits (push H (some q) _) = 0
  refine ⟨?_,credits_some ..⟩
  have he (f : Ξ → ℝ) :
      (∑ j : Fin (blockLength p H), f (z H.length ⟨j.val, j.isLt.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)) =
        ∑ j, f (rawBlock z b h.length j) := by
    apply Fintype.sum_equiv (finCongr hbl)
    intro j
    congr 1
    dsimp [rawBlock]
    congr 1
    exact fin_heq (by omega) _ _ rfl
  change decide (_ ≤ _) = _
  rw [he,he]

noncomputable def blockBit {p : Params} {Ξ : Type} (loss : Ball p → Ξ → ℝ)
    (z : ∀ k, Fin (k+1) → Ξ) (b t : ℕ) (q : Ball p × Ball p) : Bool :=
  decide (∑ j, loss q.1 (rawBlock z b t j) ≤ ∑ j, loss q.2 (rawBlock z b t j))

lemma run_votes (p : Params) {Ξ : Type} [MeasurableSpace Ξ] (P : ProbabilityMeasure (ℕ → Ξ))
    (loss : Ball p → Ξ → ℝ) (z : ∀ k, Fin (k+1) → Ξ) (b : ℕ) (hb : 1+b ≤ p.B)
    (m : ℕ) (h : History p) (hc : credits h = 0) (q : Ball p × Ball p) :
    let a := response p P loss z
    let out := run a (traverse m (fun _ => batch b q)) h
    out.1 = List.ofFn (fun i : Fin m => blockBit loss z b (h.length + (1+b)*i.val) q) ∧ credits out.2 = 0 := by
  let a := response p P loss z
  induction m generalizing h with
  | zero => simpa [QueryPlan.traverse,run] using hc
  | succ m ih =>
    let H := (run a (batch b q) h).2
    have h₁ := run_batch p P loss z b hb h hc q
    have hh : H.length = h.length + (1+b) := run_length a (batch b q) h
    have h₂ := ih H h₁.2
    dsimp only at h₂ h₁ ⊢
    rw [QueryPlan.traverse,run_bind,run_map,List.ofFn_succ]
    refine ⟨?_,h₂.2⟩
    change (run a (batch b q) h).1 :: (run a (traverse m (fun _ => batch b q)) H).1 = _
    rw [h₂.1, List.cons.injEq]
    refine ⟨by simpa [blockBit] using h₁.1, congrArg List.ofFn (funext fun i => ?_)⟩
    rw [hh]
    simp only [Fin.val_succ,Nat.mul_add,Nat.mul_one]
    congr 1
    omega

lemma run_vote (p : Params) {Ξ : Type} [MeasurableSpace Ξ] (P : ProbabilityMeasure (ℕ → Ξ))
    (loss : Ball p → Ξ → ℝ) (z : ∀ k, Fin (k+1) → Ξ) (b : ℕ) (hb : 1+b ≤ p.B)
    (m : ℕ) (h : History p) (hc : credits h = 0) (q : Ball p × Ball p) :
    let out := run (response p P loss z) (vote b m q) h
    out.1 = majority (fun i : Fin m => blockBit loss z b (h.length + (1+b)*i.val) q) ∧
      credits out.2 = 0 := by
  have hv := run_votes p P loss z b hb m h hc q
  dsimp only
  rw [vote,run_map,hv.1]
  simp only [BatchedOrderFrame.ofFn_getD]
  exact ⟨trivial,hv.2⟩

lemma run_expand (p : Params) {Ξ W J U : Type} [MeasurableSpace Ξ] (P : ProbabilityMeasure (ℕ → Ξ))
    (loss : Ball p → Ξ → ℝ) (z : ∀ k, Fin (k+1) → Ξ) (b : ℕ) (hb : 1+b ≤ p.B)
    (m : ℕ) (pair : W → Ball p × Ball p) (jitter : ℕ → J) {k : ℕ}
    (plan : QueryPlan W (J × Bool) U k) (h : History p) (t : ℕ)
    (hc : credits h = 0) (hlen : h.length = (1+b)*m*t) :
    (run (response p P loss z) (expand b m pair jitter t plan) h).1 =
      sampledEval (fun w (u : ℕ) => (jitter u,majority (fun i : Fin m =>
        blockBit loss z b ((1+b)*m*u+(1+b)*i.val) (pair w)))) id plan t := by
  induction plan generalizing t h with
  | done _ => rfl
  | ask w f ih =>
    let a := response p P loss z
    let H := (run a (vote b m (pair w)) h).2
    have h₁ := run_vote p P loss z b hb m h hc (pair w)
    have hh : H.length = (1+b)*m*(t+1) := by
      dsimp [H]; rw [run_length,hlen,Nat.mul_add,Nat.mul_one]
    rw [expand,run_bind]
    change (run a (expand b m pair jitter (t+1) (f (jitter t,_))) H).1 = _
    rw [ih _ H (t+1) h₁.2 hh]
    simp only [sampledEval,id_eq,h₁.1,hlen]

end LongTails.Proofs.BatchedOrderRun
