import LongTails.Proofs.SeparableLogisticPeriodicExtended

namespace LongTails.Proofs.SeparableLogisticPeriodicContinuity

open SeparableLogisticPeriodicEmbedding SeparableLogisticPeriodicExtended SeparableLogisticPeriodicReplay

variable {T:ℕ} {ι:Type*} [Fintype ι]

lemma all_diff (m:ι→ℝ) {B k g V Z:ℝ} (bp:1≤B) (kp:2≤k) (mn:∀i,0≤m i) (sum:∑i,m i≤k)
    (G H:ι→ι→ℝ) (b d:ι→ℝ) (db:∀i,|b i-d i|≤V) (dg:∀i j,|G i j-H i j|≤Z)
    (vn:0≤V) (zn:0≤Z) (i j:Key ι) : |K m B k g G b i j-K m B k g H d i j|≤V+Z := by
  have posB:0<B:=by linarith
  have posk:0<k:=by linarith
  have small:2*V/B≤V*k := by
    rw [div_le_iff₀ posB]
    nlinarith only [mul_le_mul_of_nonneg_right kp vn,mul_le_mul_of_nonneg_right bp (mul_nonneg vn posk.le)]
  have aux i:=SeparableLogisticPeriodicLaunch.helper_diff m (g:=g) posB posk mn sum G H b d db dg zn i
  have hh i:|SeparableLogisticPeriodicLaunch.helper m B k g G b i-SeparableLogisticPeriodicLaunch.helper m B k g H d i|≤V+Z := by
    apply (aux i).trans;rw [div_le_iff₀ posk];nlinarith only [small]
  rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
    first | exact hh _ | exact (dg _ _).trans (le_add_of_nonneg_left vn) | simp only [K,full,block,sub_self,abs_zero];positivity

lemma variation (gain:ι→ℝ) (H G:ι→ι→ℝ) (row:Fin T→ι) (a:Fin T→ℝ) {Z h F:ℝ}
    (zn:0≤Z) (dg:∀i j,|H i j-G i j|≤Z) (gn:∀i,0≤gain i) (gm:∑i,gain i≤h)
    (an:∀i,0≤a i) (am:∑i,a i≤F) (t:Fin T) (i:ι) :
    |base (fun i=>∑j,gain j/2*H j i) a row H t i-base (fun i=>∑j,gain j/2*G j i) a row G t i|≤(h/2+F)*Z := by
  have startdif:(∑j,gain j/2*H j i)-(∑j,gain j/2*G j i)=∑j,gain j/2*(H j i-G j i):=by simp [mul_sub,Finset.sum_sub_distrib]
  have init:|∑j,gain j/2*(H j i-G j i)|≤h/2*Z := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(show |gain j/2*(H j i-G j i)|≤gain j*(Z/2) by
      rw [abs_mul,abs_of_nonneg (by linarith only [gn j] : 0≤gain j/2)]
      exact (mul_le_mul_of_nonneg_left (dg j i) (by linarith only [gn j] : 0≤gain j/2)).trans_eq (by ring)))).trans
    rw [←Finset.sum_mul];nlinarith only [mul_le_mul_of_nonneg_right gm zn]
  have terms (s:Fin T):|(if s<t then a s*H (row s) i else 0)-(if s<t then a s*G (row s) i else 0)|≤a s*Z := by
    split
    next _=>rw [←mul_sub,abs_mul,abs_of_nonneg (an s)];exact mul_le_mul_of_nonneg_left (dg _ _) (an s)
    next _=>simp only [sub_zero,abs_zero];positivity [an s]
  unfold base
  rw [add_sub_add_comm,startdif,←Finset.sum_sub_distrib]
  apply (abs_add_le _ _).trans
  apply (add_le_add init ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s:=Finset.univ) (fun s _=>terms s)))).trans
  rw [←Finset.sum_mul];nlinarith only [mul_le_mul_of_nonneg_right am zn]

lemma scales {P:ℝ} (p0:16≤P) :
    let σ:=1/P^12
    let ν:=1/P^16
    0<σ ∧ σ≤1 ∧ 0<ν ∧ 2*ν*P^2≤σ/4 ∧ 2*P*Real.exp (-(20*Real.log P))≤ν/4 ∧
    5*P*σ*P^2*(16*P^2)^2≤1 ∧ 10*P^2*σ≤1 := by
  have p1:1≤P:=by linarith
  have pp:0<P:=by linarith
  have e:Real.exp (-(20*Real.log P))=1/P^20 := by
    rw [Real.exp_neg,show (20:ℝ)*Real.log P=Real.log (P^20) by rw [Real.log_pow];norm_num,Real.exp_log (by positivity),one_div]
  dsimp only
  rw [e]
  have pow (i j:ℕ) (h:i≤j):P^i≤P^j:=pow_le_pow_right₀ p1 h
  have p2:16^2≤P^2:=pow_le_pow_left₀ (by norm_num) p0 2
  have p5:16^5≤P^5:=pow_le_pow_left₀ (by norm_num) p0 5
  refine ⟨by positivity,(div_le_one (by positivity)).mpr (by simpa using pow 0 12 (by decide)),by positivity,?_,?_,?_,?_⟩
  all_goals field_simp
  · linarith only [p2]
  · linarith only [p2,pow 2 3 (by decide)]
  · linarith only [p5]
  · linarith only [p0,pow 1 10 (by decide),pow_one P]

end LongTails.Proofs.SeparableLogisticPeriodicContinuity
