import LongTails.Proofs.SeparableLogisticRelay.RelaySteadyBudget
namespace LogisticUniformRelay
open Real Set
lemma powers (j:ℕ) (jp:80≤j):
    let T:ℝ:=2^j
    10^22≤T ∧ (j:ℝ)≤T/10^8 ∧ 2*(1+Real.log (100*T))≤T:=by
  intro T
  have big:(10^22:ℝ)≤T:=by calc
    _≤(2:ℝ)^80:=by norm_num
    _≤T:=pow_le_pow_right₀ (by norm_num) jp
  have small (i:ℕ): 80 ≤ i → (i:ℝ)≤(2:ℝ)^i/10^8:=by
    induction i with
    | zero=>omega
    | succ i ih=>
      intro h
      rcases Nat.eq_or_lt_of_le h with eq|gt
      · rw [←eq];norm_num
      · have le:80 ≤ i :=by omega
        have p:=ih le
        have i0:(80:ℝ)≤ i :=by exact_mod_cast le
        rw [Nat.cast_succ,pow_succ];linarith only [p,i0]
  have ln2:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
  have ln100:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<100)
  have eq:Real.log (100*T)=Real.log 100+(j:ℝ)*Real.log 2:=by
    dsimp only [T];rw [Real.log_mul (by norm_num) (by positivity: (2:ℝ)^j≠0),Real.log_pow]
  exact ⟨big,small j jp,by rw [eq];nlinarith only [big,small j jp,ln100,mul_le_mul_of_nonneg_left ln2 (Nat.cast_nonneg (α:=ℝ) j)]⟩
lemma resources {B:ℝ} (j:ℕ) (jp:80≤j) (low:10^6*(2:ℝ)^j≤B):
    let T:ℝ:=2^j
    0<B ∧ 10^6≤T/300 ∧ T≤B/1000 ∧ (j:ℝ)/(T/300)+3*T/B≤1/100 ∧ (j:ℝ)/B≤1/100 ∧  200*T/B≤1/100 ∧ 2*(1+Real.log (100*T))≤T:=by
  intro T
  obtain ⟨big,jlo,lg⟩:=powers j jp
  change 10^22≤T at big;change (j:ℝ)≤T/10^8 at jlo
  have tp:0<T:=by linarith only [big]
  have bp:0<B:=by linarith only [low,big]
  have r:(j:ℝ)/(T/300)≤1/1000:=by apply (div_le_iff₀ (by positivity)).mpr;linarith only [jlo,tp]
  have r':3*T/B≤1/1000:=by rw [div_le_iff₀ bp];linarith only [low,big]
  refine ⟨bp,by linarith only [big],by linarith only [big,low],by linarith only [r,r'],?_,?_,lg⟩
  · rw [div_le_iff₀ bp];linarith only [jlo,low,big]
  · rw [div_le_iff₀ bp];linarith only [low,big]
end LogisticUniformRelay
