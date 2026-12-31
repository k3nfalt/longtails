import LongTails.Proofs.PowerMarginReward
import LongTails.Proofs.PowerMarginWinners

namespace LongTails.Proofs.PowerMarginLedger

open Finset Real OracleTemplate DuelingBinaryTesting
open PowerMarginRectangle PowerMarginCentered PowerMarginPrivate PowerMarginReward
open PowerMarginWinners PowerMarginMasked PowerMarginPayout
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)

variable {k : ℕ} [NeZero k] {p : Params} {a : ℝ}
    (H : Range p a) (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) (δ : ℝ)

noncomputable def balance (x : Frame k p.d) (i : Fin k) : ℕ → A.State → ℝ
  | 0, s => score x i (A.output s)
  | n+1, s => mix (PowerMarginWinners.bit H x (A.query s).2)
      (balance x i n (A.update s true)) (balance x i n (A.update s false)) -
      8*δ^2*count x i (A.query s).2 - 4*(δ^2/k)

lemma combine (x : Frame k p.d) (n : ℕ) (s : A.State) :
    ∑ i, balance H A δ x i n s =
      payoff A.update (fun t => PowerMarginWinners.bit H x (A.query t).2)
        (fun t => income x (A.output t)) n s - 20*n*δ^2 := by
  have hk := Nat.cast_pos (α:=ℝ) |>.mpr (NeZero.pos k)
  induction n generalizing s with
  | zero => simp only [balance,payoff,income,Nat.cast_zero,mul_zero,zero_mul,sub_zero]
  | succ n ih =>
    simp only [balance,payoff,mix,sum_sub_distrib,sum_add_distrib,← mul_sum,ih,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,total,Nat.cast_succ]
    field_simp
    ring

lemma bounded (ha : 0 < a) (hβ : p.β ≤ 1) {η : ℝ} (hη : 0 < η)
    (hl : 256*(8+log k) ≤ p.d*η^2) (hδ : δ = p.κ*(4*a*η)^p.β)
    (x : Frame k p.d) (i : Fin k) (n : ℕ) (s : A.State) :
    Fund (fun θ m => reserve (rotate i θ x) i m) (Fintype.card (Fin p.d → Bool))
      (fun θ => balance H A δ (rotate i θ x) i n s) := by
  induction n generalizing s with
  | zero =>
    intro m
    apply le_trans _ (terminal_bound x i (A.output s))
    apply sum_le_sum
    intro θ _
    simpa only [balance] using exp_le_exp.mpr (sub_le_self (score (rotate i θ x) i (A.output s))
      (show 0 ≤ reserve (rotate i θ x) i m by unfold reserve; positivity))
  | succ n ih =>
    have hl' := lift_step (ih (A.update s true)) (ih (A.update s false))
      (p:=fun θ => PowerMarginWinners.bit H (rotate i θ x) (A.query s).2)
      (c:=fun θ => 8*δ^2*count (rotate i θ x) i (A.query s).2)
      (fun θ => (PowerMarginExecution.chance H.transfer (goal a (rotate i θ x)) (A.query s).2).property)
      (fun θ => by
        apply mul_nonneg (by positivity)
        rcases dichotomy (rotate i θ x) i (A.query s).2 with h|h <;> linarith)
      (J:=Bool × Bool) (w:=δ^2/k) (by positivity)
      (fun m => by rw [hδ]; exact offers H ha hβ x i m (A.query s).2 hη hl)
    simpa only [balance,Fintype.card_prod,Fintype.card_bool,show 2*2=4 from rfl,Nat.cast_ofNat] using hl'

lemma row (ha : 0 < a) (hβ : p.β ≤ 1) {η : ℝ} (hη : 0 < η)
    (hl : 256*(8+log k) ≤ p.d*η^2) (hδ : δ = p.κ*(4*a*η)^p.β)
    (i : Fin k) (n : ℕ) (s : A.State) :
    (∑ x : Frame k p.d, balance H A δ x i n s) ≤
      Fintype.card (Frame k p.d)*(p.d/256:ℝ) := by
  have h (x : Frame k p.d) := extract (bounded H A δ ha hβ hη hl hδ x i n s) (m:=0)
    (b:=(p.d:ℝ)/256) (by intro θ; simp [reserve,vec,initialVector_norm (NeZero.pos p.d)])
  have hh := sum_le_sum (s:=univ) fun x _ => h x
  have he (θ : Fin p.d → Bool) :
      ∑ x : Frame k p.d, balance H A δ (rotate i θ x) i n s =
        ∑ x : Frame k p.d, balance H A δ x i n s :=
    Equiv.sum_comp (involution i θ).toPerm (fun x => balance H A δ x i n s)
  rw [sum_comm] at hh
  simp only [he,sum_const,card_univ,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) (n:=Fintype.card (Fin p.d → Bool))
    |>.mpr Fintype.card_pos)
  linarith only [hh]

lemma upper (ha : 0 < a) (hβ : p.β ≤ 1) {η : ℝ} (hη : 0 < η)
    (hl : 256*(8+log k) ≤ p.d*η^2) (hδ : δ = p.κ*(4*a*η)^p.β)
    (n : ℕ) (s : A.State) (hn : 20*n*δ^2 ≤ (p.d:ℝ)*k/512) :
    (∑ x : Frame k p.d, payoff A.update (fun t => PowerMarginWinners.bit H x (A.query t).2)
        (fun t => income x (A.output t)) n s) ≤
      Fintype.card (Frame k p.d)*(3*(p.d:ℝ)*k/512) := by
  have hh := sum_le_sum (s:=univ) fun i _ => row H A δ ha hβ hη hl hδ i n s
  rw [sum_comm] at hh
  simp only [combine,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (Fintype.card (Frame k p.d)))]

end LongTails.Proofs.PowerMarginLedger
