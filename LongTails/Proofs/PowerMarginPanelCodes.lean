import LongTails.Proofs.PowerMarginPanelRows

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

noncomputable def digits (L : ℝ) := ⌈exp (16*L)⌉₊ + 1

noncomputable def value (L : ℝ) (i : Fin (digits L)) := i.val * exp (-10*L) - exp (2*L)

noncomputable def encode (L x : ℝ) : Fin (digits L) :=
  ⟨min ⌈(x+exp (2*L))*exp (10*L)⌉₊ (digits L - 1),
    by unfold digits; omega⟩

variable {L : ℝ}

lemma encode_cost (hL : 1 ≤ L) : (digits L:ℝ) ≤ exp (18*L) := by
  have he := Nat.ceil_lt_add_one (exp_pos (16*L)).le
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (2*L)) (exp_pos (16*L)).le
  rw [←exp_add,show 16*L+2*L=18*L by ring] at ht
  simp only [digits,Nat.cast_add,Nat.cast_one]
  nlinarith [add_one_le_exp (16*L)]

lemma encode_error (hL : 1 ≤ L) {x : ℝ} (hx : |x| ≤ exp (2*L)) :
    value L (encode L x) - x ∈ Set.Icc (0:ℝ) (exp (-10*L)) := by
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have he : (x+exp (2*L))*exp (10*L) ≤ exp (16*L) := by
    refine (mul_le_mul_of_nonneg_right (add_le_add hx₂ le_rfl) (exp_pos _).le).trans ?_
    rw [←two_mul,mul_assoc,←exp_add,show 16*L=4*L+(2*L+10*L) by ring,exp_add (4*L)]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (4*L)]) (exp_pos _).le
  have hp : 0 ≤ (x+exp (2*L))*exp (10*L) :=
    mul_nonneg (by linarith) (exp_pos _).le
  have h₁ := Nat.le_ceil ((x+exp (2*L))*exp (10*L))
  have h₂ := Nat.ceil_lt_add_one hp
  simp only [value,encode,digits,Nat.add_sub_cancel,min_eq_left (Nat.ceil_mono he),
    show -10*L = -(10*L) by ring,exp_neg,←div_eq_mul_inv]
  constructor
  · rw [sub_nonneg,le_sub_iff_add_le,le_div_iff₀ (exp_pos _)]
    exact h₁
  rw [sub_le_iff_le_add,sub_le_iff_le_add,div_le_iff₀ (exp_pos _)]
  conv_rhs => rw [add_mul,add_mul,inv_mul_cancel₀ (exp_pos _).ne']
  linarith

variable {T : Type} [Fintype T] [DecidableEq T]

noncomputable def fee (L : ℝ) : Option (Fin (digits L) × Fin (k+1)) → ℝ
  | none => 0
  | some _ => 22*L

lemma fee_total (hk : (k:ℝ)+1 ≤ exp (2*L)) (hL : 1 ≤ L) (hT : (Fintype.card T:ℝ) ≤ exp L) :
    ∑ c : T → Option (Fin (digits L) × Fin (k+1)), exp (-(∑ t, fee L (c t))) ≤ exp 1 := by
  simp_rw [←sum_neg_distrib,exp_sum]
  rw [← Fintype.prod_sum (fun (_ : T) i => exp (-fee L i))]
  simp only [prod_const,card_univ,Fintype.sum_option,fee,neg_zero,exp_zero,sum_const,nsmul_eq_mul,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have he : (digits L:ℝ)*(k+1:ℝ)*exp (-(22*L)) ≤ exp (-L) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul (encode_cost hL) hk (by positivity) (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [←exp_add,←exp_add,exp_le_exp]
    linarith
  refine le_trans (b:=exp (Fintype.card T*exp (-L))) ?_ ?_
  · rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (exp (-L))]) _
  rw [exp_le_exp,exp_neg]
  exact mul_inv_le_one_of_le₀ hT (exp_pos _).le

end LongTails.Proofs.PowerMarginPanel
