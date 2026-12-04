import LongTails.Proofs.SeparableLogisticFourthDebit

namespace LongTails.Proofs.SeparableLogisticFourthCriticalCost

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outside {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) (q : Fin n → ℝ)
    (qn : ∀ a,0≤q a) {i j k : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k) {h τ : ℝ}
    (hn : 0≤h) (small : n*h≤τ) (tp : 0≤τ) (tu : τ≤1)
    (cold : ∀ a,i≠a → j≠a → k≠a → q a≤1/2+h) :
    ‖(∑ a,q a • x a)-(q i • x i+q j • x j+q k • x k)‖^2≤((n:ℝ)-3)^2/4+(n+1)*τ := by
  classical
  let G:Finset (Fin n):={i,j,k}
  obtain ⟨norm,_,_,split,_,card⟩:=SeparableLogisticFourthMixture.split x hx q qn ij ik jk cold (by linarith only [hn])
  have tail : ∀ a∈Gᶜ,q a≤1/2+h := by
    intro a ha
    have nt:=Finset.mem_compl.mp ha
    apply cold a <;> rintro rfl <;> simp [G] at nt
  have bound:=Finset.sum_le_sum tail
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  have num : Gᶜ.card+3=n := by rw [←card,Finset.card_compl_add_card];simp
  have count : (Gᶜ.card:ℝ)=(n:ℝ)-3 := by exact_mod_cast (show (Gᶜ.card:ℤ)=(n:ℤ)-3 by omega)
  rw [count] at bound
  have ans : ‖∑ a∈Gᶜ,q a • x a‖≤((n:ℝ)-3)/2+τ := by
    change ‖∑ a∈Gᶜ,q a • x a‖≤∑ a∈Gᶜ,q a at norm
    nlinarith only [norm,bound,small,hn]
  rw [split,add_sub_cancel_left]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) ans 2,mul_le_mul_of_nonneg_right tu tp,tp]

lemma geom {n c : ℝ} (large : 10^6≤n) :
    let k:=n-3
    let l:=(k^2-3)/(2*n)
    let C:=3+n^2/(k^2-3)
    c≤C → 3<k^2 ∧ 1000≤l ∧ l≤n ∧ n^2/8≤(k^2-3)/4 ∧ n*(c-4)≤61/10 := by
  intro k l C bound
  have np : 0<n := by linarith only [large]
  have n2 : 10^6*n≤n^2 := by nlinarith only [mul_le_mul_of_nonneg_right large np.le]
  have ke : k^2=n^2-6*n+9 := by dsimp only [k];ring
  have kp : 3<k^2 := by nlinarith only [n2,ke,large]
  have kd : 0<k^2-3 := sub_pos.mpr kp
  have low : n^2/8≤(k^2-3)/4 := by nlinarith only [n2,ke,large]
  have cb : n*(C-4)≤61/10 := by
    dsimp only [C]
    field_simp [kd.ne']
    nlinarith only [ke,congrArg (fun z:ℝ=>n*z) ke,n2,large]
  refine ⟨kp,?_,?_,low,?_⟩
  · exact (le_div_iff₀ (by positivity : 0<2*n)).mpr (by nlinarith only [ke,large,n2])
  · exact (div_le_iff₀ (by positivity : 0<2*n)).mpr (by nlinarith only [ke,large,n2])
  · nlinarith only [cb,mul_le_mul_of_nonneg_left bound np.le]

lemma exclude {n k l C c S D τ V : ℝ} (large : 10^6≤n) (lp : 1000≤l) (lu : l≤n)
    (low : n^2/8≤(k^2-3)/4) (cp : 0<c) (cu : c≤5) (init : n/2≤S) (tp : 0<τ)
    (gap : 10000*τ≤C-c) (kn : 0≤D+10*τ)
    (price : V+(l^2/2)*(D+10*τ)≤k^2/4+(n+1)*τ+3*(l^2-1/4)+20*l^2*τ)
    (cone : (S+3*l)^2≤c*V) (identity : (n/2+3*l)^2=C*((k^2-3)/4+3*l^2)) : False := by
  let P:=(k^2-3)/4+3*l^2
  have np : 0<n := by linarith only [large]
  have pos : n^2/8≤P := by dsimp only [P];nlinarith only [low,sq_nonneg l]
  have pn : 0≤P := by nlinarith only [pos,sq_nonneg n]
  have cc : C*P≤c*V := by
    dsimp only [P];rw [←identity]
    exact (pow_le_pow_left₀ (by linarith only [large,lp]) (show n/2+3*l≤S+3*l by linarith only [init]) 2).trans cone
  have coeff : n+1+20*l^2≤22*n^2 := by
    nlinarith only [mul_self_le_mul_self (by linarith only [lp]) lu,large,sq_nonneg (n-2)]
  have debit : V≤P+22*n^2*τ := by
    dsimp only [P];nlinarith only [price,mul_nonneg (by positivity : 0≤l^2/2) kn,mul_le_mul_of_nonneg_right coeff tp.le]
  have squeeze:=mul_le_mul_of_nonneg_right gap pn
  have loss:=mul_le_mul_of_nonneg_left pos (show 0≤10000*τ by positivity)
  have charge:=mul_le_mul_of_nonneg_left debit cp.le
  have maxCost:=mul_le_mul_of_nonneg_right cu (show 0≤22*n^2*τ by positivity)
  nlinarith only [cc,squeeze,loss,charge,maxCost,mul_pos (sq_pos_of_pos np) tp]

end LongTails.Proofs.SeparableLogisticFourthCriticalCost
