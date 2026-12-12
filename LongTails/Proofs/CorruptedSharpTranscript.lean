import LongTails.Algorithms.CorruptedSharpRestart
import LongTails.Proofs.Execution

open OracleTemplate OracleTemplate.ComponentEnvelope
open LongTails.Setups.CorruptedSharpConvex
open LongTails.Algorithms.CorruptedSharpRestart

namespace LongTails.Proofs.CorruptedSharpTranscript

noncomputable section

variable {d : ℕ}

def charge (f : Space d → ℝ) (q v : Space d) : ℕ := by
  classical exact if Supports f q v then 0 else 1

inductive Path {U : Type} (f : Space d → ℝ) :
    Program (Space d) (Space d) U → ℕ → ℕ → U → Prop
  | done (u) : Path f (.done u) 0 0 u
  | ask {q next n e u} (v) (tail : Path f (next v) n e u) :
      Path f (.ask q next) (n+1) (charge f q v + e) u

variable {U V : Type} {f : Space d → ℝ}

lemma bind_path {s : Program (Space d) (Space d) U}
    {next : U → Program (Space d) (Space d) V} {n e v} (h : Path f (s.bind next) n e v) :
    ∃ u n₁ e₁ n₂ e₂, Path f s n₁ e₁ u ∧ Path f (next u) n₂ e₂ v ∧ n = n₁+n₂ ∧ e = e₁+e₂ := by
  induction s generalizing n e with
  | done u => exact ⟨u, 0, 0, n, e, .done _, h, by omega, by omega⟩
  | ask q rest ih =>
    cases h with
    | ask w ht =>
      obtain ⟨u, n₁, e₁, n₂, e₂, h₁, h₂, hn, he⟩ := ih w ht
      exact ⟨u, n₁+1, charge f q w+e₁, n₂, e₂, .ask w h₁, h₂, by omega, by omega⟩

lemma map_path {s : Program (Space d) (Space d) U} {g : U → V} {n e v}
    (h : Path f (s.map g) n e v) : ∃ u, Path f s n e u ∧ v = g u := by
  obtain ⟨u, n₁, e₁, n₂, e₂, h₁, h₂, hn, he⟩ := bind_path h
  cases h₂
  exact ⟨_, by simpa [hn, he] using h₁, rfl⟩

abbrev Hist (d : ℕ) := List ((Fin 1 × Space d) × Space d)

variable (O : Oracle (Space d) (Space d)) (ξ : (t : ℕ) → O.Seed t)

def drive : Program (Space d) (Space d) U → Hist d → U × Hist d
  | .done u, h => (u, h)
  | .ask q rest, h =>
    let v := O.answer h (0, q) (ξ h.length)
    drive (rest v) (h ++ [((0, q), v)])

lemma faults_append (f : Space d → ℝ) (h : Hist d) (q v : Space d) :
    faults f (h ++ [((0, q), v)]) = faults f h + charge f q v := by
  classical
  by_cases hc : Supports f q v <;> simp [faults, List.filter_append, charge, hc]

open LongTails.Setups.CorruptedFirstOrderNonconvex (Reachable)

lemma drive_path (f : Space d → ℝ) (s : Program (Space d) (Space d) U) (h : Hist d)
    (hr : Reachable O h) :
    let z := drive O ξ s h
    Reachable O z.2 ∧ ∃ n e, Path f s n e z.1 ∧ z.2.length = h.length + n ∧
      faults f z.2 = faults f h + e := by
  induction s generalizing h with
  | done u => exact ⟨hr, 0, 0, .done _, rfl, rfl⟩
  | ask q rest ih =>
    let v := O.answer h (0,q) (ξ h.length)
    obtain ⟨hz, n, e, hp, hn, he⟩ := ih v (h ++ [((0,q),v)]) (hr.snoc (0,q) (ξ h.length))
    refine ⟨hz, n+1, charge f q v + e, .ask v hp, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton] at hn
      exact hn.trans (by omega)
    · rw [faults_append] at he
      exact he.trans (by omega)

def advance (fallback : Space d) (s : Program (Space d) (Space d) U × Hist d) :=
  let q := s.1.query fallback
  let v := O.answer s.2 (0,q) (ξ s.2.length)
  (s.1.update v, s.2 ++ [((0,q),v)])

lemma drive_output (fallback : Space d) (default : U) (s : Program (Space d) (Space d) U)
    (h : Hist d) (K : ℕ) (hK : (drive O ξ s h).2.length ≤ h.length + K) :
    (((advance O ξ fallback)^[K] (s,h)).1).output default = (drive O ξ s h).1 := by
  induction K generalizing h s with
  | zero =>
    cases s with
    | done u => rfl
    | ask q rest =>
      have hh (t : Program (Space d) (Space d) U) (hh : Hist d) :
          hh.length ≤ (drive O ξ t hh).2.length := by
        induction t generalizing hh with
        | done _ => exact le_rfl
        | ask z next ih =>
          exact (show hh.length ≤ (hh ++ [((0,z),O.answer hh (0,z) (ξ hh.length))]).length by simp).trans
            (ih _ _)
      have hb := hh (rest (O.answer h (0,q) (ξ h.length))) (h ++ [((0,q),O.answer h (0,q) (ξ h.length))])
      simp only [drive, Nat.add_zero] at hK
      simp only [List.length_append, List.length_singleton] at hb
      omega
  | succ K ih =>
    rw [Function.iterate_succ_apply]
    cases s with
    | done u =>
      apply ih (Program.done u)
      simp [drive, Program.query]
    | ask q rest =>
      let v := O.answer h (0,q) (ξ h.length)
      exact ih (rest v) (h ++ [((0,q),v)]) (by simpa [drive, v, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hK)

lemma execute_plan (p : Params) (O : Oracle (Space p.d) (Space p.d)) (ξ : (t : ℕ) → O.Seed t)
    (K : ℕ) (hK : (drive O ξ (plan p) []).2.length ≤ K) :
    execute O (algorithm p) (fun _ => K) () ξ = (drive O ξ (plan p) []).1 := by
  erw [execute_indexed O (algorithm p) K () ξ]
  exact drive_output O ξ p.x0 p.x0 (plan p) [] K (by simpa using hK)

end

end LongTails.Proofs.CorruptedSharpTranscript
