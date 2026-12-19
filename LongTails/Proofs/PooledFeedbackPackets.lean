import LongTails.Setups.ThresholdErrorFeedback
import LongTails.Proofs.PooledFeedbackGeometry
import LongTails.Proofs.PooledFeedbackFilter
import LongTails.Proofs.SmoothConvexFiniteHiding

open OracleTemplate
open LongTails.Setups.PooledErrorFeedback
open LongTails.Setups.ThresholdErrorFeedback (buffer)

namespace LongTails.Proofs.PooledFeedback

open SmoothConvexFiniteHiding

noncomputable section

structure Packet (S E : Type) where
  state : S
  debt : E
  count : ℕ

variable {E S : Type} [NormedAddCommGroup E]

def send (D : ℝ) (U : S → E → S) (w : Packet S E) (v : E) : Packet S E :=
  if ‖v + w.debt‖ ≤ D then ⟨U w.state 0, v + w.debt, w.count⟩
  else ⟨U w.state (v + w.debt), 0, w.count + 1⟩

def play (D : ℝ) (g : E → E) (Q : S → E) (U : S → E → S) (s : S) :
    ℕ → Packet S E
  | 0 => ⟨s,0,0⟩
  | t+1 =>
    let w := play D g Q U s t
    send D U w (g (Q w.state))

lemma spacing {D G : ℝ} {m : ℕ} (hG : 0 < G)
    (hd : ((m : ℝ) - 1) * G ≤ D) {g : E → E} (hg : ∀ x, ‖g x‖ ≤ G)
    (Q : S → E) (U : S → E → S) (s : S) (t : ℕ) :
    let w := play D g Q U s t
    w.count * m ≤ t ∧ ‖w.debt‖ ≤ ((t : ℝ) - w.count * m) * G := by
  induction t with
  | zero => simp [play]
  | succ t ih =>
    let w := play D g Q U s t
    obtain ⟨h₁,h₂⟩ := ih
    change w.count * m ≤ t at h₁
    change ‖w.debt‖ ≤ ((t : ℝ) - w.count * m) * G at h₂
    have hh : ‖g (Q w.state) + w.debt‖ ≤ (t + 1 - (w.count : ℝ)*m) * G := by
      linarith only [norm_add_le (g (Q w.state)) w.debt, h₂, hg (Q w.state)]
    rw [play]
    change (send D U w (g (Q w.state))).count * m ≤ t+1 ∧ _
    unfold send
    split
    · exact ⟨by simpa using Nat.le_succ_of_le h₁, by simpa only [Nat.cast_succ] using hh⟩
    · rename_i hn
      have ha : t + 2 > (w.count + 1) * m := by
        have hx : (t : ℝ) + 2 > (w.count + 1) * (m : ℝ) := by
          apply lt_of_mul_lt_mul_right _ hG.le
          linarith only [hn, hd, hh]
        exact_mod_cast hx
      have hb : (w.count+1)*m ≤ t+1 := by omega
      refine ⟨hb, ?_⟩
      simp only [norm_zero]
      apply mul_nonneg _ hG.le
      exact sub_nonneg.mpr (by exact_mod_cast hb)

lemma threshold_run (D : ℝ) (g : E → E) (A : Algorithm E E E)
    (s : A.Seed) (t : ℕ) (ξ : (k : ℕ) → (device g (buffer D g)).Seed k) :
    execute (device g (buffer D g)) A (fun _ => t) s ξ =
      A.output (play D g (fun w => (A.query w).2) A.update (A.initial s) t).state := by
  rw [execute_device]
  let W (j : ℕ) := (step g (buffer D g) A)^[j] (A.initial s, [])
  let P := play D g (fun w => (A.query w).2) A.update (A.initial s)
  have h (j : ℕ) : (W j).1 = (P j).state ∧ buffer D g (W j).2 = (P j).debt := by
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih =>
      rw [show W (j+1) = step g (buffer D g) A (W j) from Function.iterate_succ_apply' ..]
      have hP : P (j+1) = send D A.update (P j) (g (A.query (P j).state).2) := by
        unfold P
        rw [play]
      rw [hP]
      simp only [step, buffer, ih.1, ih.2, send]
      split <;> simp
  exact congrArg A.output (h t).1

lemma buffer_energy {D : ℝ} (hD : 0 ≤ D) (g : E → E) (xs : List E) :
    energy (buffer D g) xs ≤ xs.length * D ^ 2 := by
  induction xs with
  | nil => simp [energy]
  | cons x xs ih =>
    have hh : ‖buffer D g (x :: xs)‖ ≤ D := by
      rw [buffer]
      split
      · assumption
      · simpa using hD
    rw [energy, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (pow_le_pow_left₀ (norm_nonneg _) hh 2)

namespace Shape

variable {k d : ℕ} (p : Shape k) (π : Labels d k) (D : ℝ)
    (Q : S → Vec d) (U : S → Vec d → S) (s : S)

def sim (q : ℕ) : ℕ → Packet S (Vec d)
  | 0 => ⟨s,0,0⟩
  | t+1 =>
    let w := sim q t
    if w.count < q then send D U w (p.field π (w.count+1) (Q w.state))
    else ⟨U w.state 0,0,w.count⟩

lemma sim_prefix (ρ : Labels d k) (q t : ℕ)
    (he : ∀ j : Fin (k+1), j.val < q → π j = ρ j) :
    p.sim π D Q U s q t = p.sim ρ D Q U s q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sim, sim, ih]
    split
    · rename_i h
      rw [p.field_prefix π ρ _ (fun j hj => he j (by omega))]
    · rfl

def view (out : S → Vec d) (b : ℕ) (i : Fin (k+1) × Fin (b+1)) : Vec d :=
  let w := p.sim π D Q U s i.1.val i.2.val
  if i.2.val < b then Q w.state else out w.state

def safe (out : S → Vec d) (b : ℕ) : Prop :=
  ∀ (i : Fin (k+1) × Fin (b+1)), ‖p.view π D Q U s out b i‖ ≤ 3 * p.R →
    ∀ j : Fin (k+1), i.1.val ≤ j.val → |p.view π D Q U s out b i (π j)| ≤ p.δ

end Shape

end

end LongTails.Proofs.PooledFeedback
