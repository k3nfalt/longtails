import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticNestedPair.BurnScale
noncomputable section

def factor (N:ℝ) : ℕ := 2^(Nat.log 2 (max 1 ⌊N/10^50⌋₊))

lemma positive (N:ℝ) : 0<factor N := by dsimp only [factor];positivity

lemma bounds {N:ℝ} (big:100≤N) :
    1≤(factor N:ℝ) ∧ N/10^50≤2*(factor N:ℝ) ∧
    (factor N:ℝ)≤max 1 (N/10^50) ∧ (factor N:ℝ)≤N/100 := by
  let a:ℕ:=⌊N/10^50⌋₊
  let h:=max 1 a
  have hp:0<h:=(show 0<1 by decide).trans_le (le_max_left 1 a)
  have u:factor N≤h:=Nat.pow_log_le_self 2 hp.ne'
  have l:h<2*factor N:=by
    have b:=Nat.lt_pow_succ_log_self (b:=2) (by decide) h
    rw [pow_succ,mul_comm] at b
    exact b
  have h2:a+1≤2*factor N:=by dsimp only [h] at l;omega
  have low: N/10^50 < (a:ℝ)+1:=Nat.lt_floor_add_one _
  have high:(a:ℝ)≤N/10^50:=Nat.floor_le (by positivity [show 0≤N by linarith only [big]])
  have bound:(factor N:ℝ)≤max 1 (N/10^50):=by
    calc _≤(h:ℝ):=by exact_mod_cast u
         _=max 1 (a:ℝ):=by dsimp only [h];push_cast;rfl
         _≤max 1 (N/10^50):=max_le_max_left _ high
  exact ⟨by exact_mod_cast (show 1≤factor N from positive N),
    low.le.trans (by exact_mod_cast h2),bound,bound.trans (max_le (by linarith only [big]) (by linarith only [big]))⟩

lemma coprime {N:ℤ} (odd:Odd N) : IsCoprime (95*N-8) (factor (N:ℝ):ℤ) := by
  have h:IsCoprime (95*N-8) 2:=by
    obtain ⟨k,hk⟩:=odd
    exact ⟨1,-95*k-43,by rw [hk];ring⟩
  dsimp only [factor]
  push_cast
  exact h.pow_right

def slope (N y z:ℝ):=32*(factor N:ℝ)/(95*N-8+8*(y+z))

lemma parameters {N y z:ℝ} (big:100≤N) (ys:y∈Set.Icc (0:ℝ) (1/64))
    (zs:z∈Set.Icc (0:ℝ) (1/64)) :
    (factor N:ℝ)/(4*N)≤slope N y z ∧ slope N y z≤(factor N:ℝ)/N ∧
    0<slope N y z ∧ slope N y z≤1/100 ∧ |slope N y z*(y-z)/N|≤1/64 := by
  have H:=bounds big
  have np:0<N:=by linarith only [big]
  have mp:0<(factor N:ℝ):=by linarith only [H.1]
  have dp:0<95*N-8+8*(y+z):=by linarith only [big,ys.1,zs.1]
  have low:(factor N:ℝ)/(4*N)≤slope N y z:=by
    dsimp only [slope];rw [div_le_div_iff₀ (by positivity) dp]
    nlinarith only [mul_le_mul_of_nonneg_left (show 95*N-8+8*(y+z)≤128*N by linarith only [big,ys.2,zs.2]) mp.le]
  have up:slope N y z≤(factor N:ℝ)/N:=by
    dsimp only [slope];rw [div_le_div_iff₀ dp np]
    nlinarith only [mul_le_mul_of_nonneg_left (show 32*N≤95*N-8+8*(y+z) by linarith only [big,ys.1,zs.1]) mp.le]
  have pos:0<slope N y z:=(div_pos mp (by positivity)).trans_le low
  have cap:slope N y z≤1/100:=up.trans ((div_le_iff₀ np).mpr (by linarith only [H.2.2.2]))
  refine ⟨low,up,pos,cap,?_⟩
  rw [abs_div,abs_mul,abs_of_nonneg pos.le,abs_of_nonneg np.le,div_le_iff₀ np]
  nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith only [ys.1,zs.2],by linarith only [zs.1,ys.2]⟩ : |y-z|≤1/64) pos.le,cap,big]

end
end LongTails.Proofs.SeparableLogisticNestedPair.BurnScale
