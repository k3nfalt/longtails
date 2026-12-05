import LongTails.Proofs.SeparableLogisticFourthDisplacement
import LongTails.Proofs.SeparableLogisticFifthPath

namespace LongTails.Proofs.SeparableLogisticFifthCold

open SeparableLogisticTrajectory SeparableLogisticIntervalEnergy
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outside {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (G : Finset (Fin n)) (card : G.card=4)
    (q : Fin n → ℝ) (qn : ∀ i,0≤q i) {h τ : ℝ} (hn : 0≤h) (cap : n*h≤τ) (tn : 0≤τ) (tu : τ≤1)
    (cold : ∀ i∈Gᶜ,q i≤1/2+h) :
    ‖(∑ i,q i • x i)-(∑ i∈G,q i • x i)‖^2≤((n:ℝ)-4)^2/4+(n+1)*τ := by
  classical
  have count : (Gᶜ.card:ℝ)=(n:ℝ)-4 := by
    have num:=Finset.card_compl_add_card G
    rw [card,Fintype.card_fin] at num
    exact_mod_cast (show (Gᶜ.card:ℤ)=(n:ℤ)-4 by omega)
  have bill:=Finset.sum_le_sum cold
  rw [Finset.sum_const,nsmul_eq_mul,count] at bill
  have norm : ‖∑ i∈Gᶜ,q i • x i‖≤∑ i∈Gᶜ,q i := by
    apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum fun i _=>by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (qn i)];simpa using mul_le_mul_of_nonneg_left (hx i) (qn i)
  have bound : ‖∑ i∈Gᶜ,q i • x i‖≤((n:ℝ)-4)/2+τ := by nlinarith only [norm,bill,cap,hn]
  rw [←Finset.sum_add_sum_compl G (fun i=>q i • x i),add_sub_cancel_left]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) bound 2,mul_le_mul_of_nonneg_right tu tn,tn]

lemma fraction {n : ℕ} (x : Fin n → E) (G : Finset (Fin n)) {B θ m τ : ℝ}
    (hp : 0≤θ) (mp : 0<m) (tn : 0≤τ) {s t T : ℕ} (st : s≤t) (last : t≤T)
    (budget : (n:ℝ)*T*θ≤m*τ) (cold : ∀ i∈Gᶜ,∀ v,s≤v → v<t → weight x B v i≤θ) :
    let A:=total x B t-total x B s
    m≤A → (∑ i∈Gᶜ,(coeff x B t i-coeff x B s i)/A)≤τ := by
  intro A floor
  have term i (mem : i∈Gᶜ) : coeff x B t i-coeff x B s i≤T*θ :=
    (coeff_interval_le x B θ s t st i (cold i mem)).trans (by gcongr;omega)
  have bound:=Finset.sum_le_sum term
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  have count : Gᶜ.card≤n := by simpa using Finset.card_le_univ Gᶜ
  rw [←Finset.sum_div]
  apply (div_le_iff₀ (mp.trans_le floor)).mpr
  nlinarith only [bound,mul_le_mul_of_nonneg_right (show (Gᶜ.card:ℝ)≤n by exact_mod_cast count) (show 0≤(T:ℝ)*θ by positivity),
    budget,mul_le_mul_of_nonneg_right floor tn]

lemma short {n : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (G : Finset (Fin n)) (card : G.card=4)
    {B θ m : ℝ} (bp : 0<B) (tn : 0≤θ) (mp : 0<m) (small : (n:ℝ)*θ≤1/4)
    {s t T : ℕ} (st : s≤t) (last : t≤T) (fs : ∀ i,0≤⟪point x B s,x i⟫)
    (thermal : 2*(n:ℝ)*T/B≤m/4) (cold : ∀ v,s≤v → v<t → ∀ i,i∉G → weight x B v i≤θ)
    (V : E) (k : Fin n) (near : ‖V-x k‖≤1/125) (size : 999/1000≤‖x k‖^2) :
    let A:=total x B t-total x B s
    m≤A → A • V=point x B t-point x B s → A≤6 := by
  intro A floor vec
  have cap v (sv : s≤v) (vt : v<t) : mass x B v≤4+n*θ := by
    have term i : weight x B v i≤(if i∈G then (1:ℝ) else 0)+θ := by
      split_ifs with mem
      · exact (Real.sigmoid_le_one _).trans (by linarith only [tn])
      · simpa using cold v sv vt i mem
    have bill:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>term i
    simpa [mass,Finset.sum_add_distrib,card] using bill
  have energy:=SeparableLogisticFourthDisplacement.bounded x bp hx st fs cap
  have step : (2*(n:ℝ)*(t-s:ℕ))/B≤2*(n:ℝ)*T/B := by gcongr;omega
  have rad : 99/100≤‖V‖ := by
    have cmp:=norm_sub_norm_le (x k) V
    rw [norm_sub_rev] at cmp
    by_contra! no
    have low : ‖x k‖≤499/500 := by linarith only [cmp,no,near]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) low 2,size]
  have ap:=mp.trans_le floor
  rw [←vec,norm_smul,Real.norm_eq_abs,abs_of_pos ap,mul_pow] at energy
  change A^2*‖V‖^2≤(4+n*θ)*A+_ at energy
  by_contra! bad
  have bill:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) rad 2) (sq_nonneg A)
  nlinarith only [energy,step,thermal,floor,bill,mul_lt_mul_of_pos_right bad ap,mul_le_mul_of_nonneg_right small ap.le]

end LongTails.Proofs.SeparableLogisticFifthCold
