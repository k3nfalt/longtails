import LongTails.Proofs.PowerMarginTwins

open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTariffs

open PowerMarginLimits PowerMarginResponse PowerMarginForest PowerMarginBand PowerMarginAxle

variable {L K B h D : ℝ} {l n : ℕ}

lemma angle {L : ℝ} (hL : 1 ≤ L) (hl : (l:ℝ) ≤ 64*L)
    (hk : 0 ≤ K) (hk' : K ≤ 2^20*L) (hb : 0 ≤ B) (hb' : B ≤ 2^12*L) :
    1+4*overhead l l K B ≤ 2^110*L^7 := by
  have h₀ : 0 ≤ L := by linarith
  have he : exp 4 ≤ 2^7 := by
    rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le
      (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) _).trans (by norm_num)
  let a := 64*L
  let b := 2^12*L
  let k := 2^20*L
  let f := (a+1)*(b*(8+2*(a+1))) + (2*a+1)*((a+1)*(k+66*(a+1)^2+2)) +
    2*((a+1)*(k+64*(a+1)^2+2))
  refine le_trans (b:=1+4*(b^2*(11+32*a)+2^7*(a+2)*((a+1)*
    ((2*a+1)*f+b^2*(11+32*a))))) ?_ ?_
  · unfold overhead slack factor f a b k
    gcongr
  unfold f a b k
  obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hL
  rw [←sub_nonneg]
  ring_nf
  positivity

lemma bulk (M : Model) (hh : 0 < h) (hL : 1 ≤ L) (hl : (l:ℝ) ≤ 64*L) :
    √(mass M h l n) ≤ 2^12*√L*√n*M.δ*h := by
  have hd := M.hδ
  have hh' : 0 < L := by linarith
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  simp only [mass,unitCost,price,mul_pow,sq_sqrt hh'.le,sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  have he : 5+32*(l:ℝ) ≤ 2^12*L := by linarith
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (32:ℝ)^2*M.δ^2*h^2 by positivity)) (Nat.cast_nonneg n)).trans
    (by ring_nf; gcongr; norm_num)

lemma count (M : Model) (hh : 0 < h) (hL : 1 ≤ L) (hl : (l:ℝ) ≤ 64*L)
    (hb : 0 ≤ B) (hb' : B ≤ 2^12*L) :
    sizeBound l l n M h B ≤ 2^50*L^3*√L*√n*M.δ*h := by
  have hd := M.hδ
  have hh' : 0 < L := by linarith
  let R := mass M h l n
  have hs := bulk (n:=n) M hh hL hl
  have he : √(4*R) = 2*√R := by rw [sqrt_mul (by norm_num),show √(4:ℝ)=2 by norm_num]
  have ht : sizeBound l l n M h B = (1+2*B+(2*l+2)*((l+1)*B))*√R := by
    unfold sizeBound
    dsimp only
    rw [show √(4*mass M h l n) = 2*√R from he]
    unfold R
    ring
  rw [ht]
  have hy : 1+2*B+(2*l+2)*((l+1)*B) ≤ 2^38*L^3 := by
    refine le_trans (b:=1+2*(2^12*L)+(2*(64*L)+2)*((64*L+1)*(2^12*L))) ?_ ?_
    · gcongr
    obtain ⟨z,hz,rfl⟩ := exists_nonneg_add_of_le hL
    rw [←sub_nonneg]
    ring_nf
    positivity
  exact (mul_le_mul hy hs (sqrt_nonneg _) (by positivity)).trans_eq (by ring)

end LongTails.Proofs.PowerMarginTariffs
