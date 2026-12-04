import LongTails.Proofs.SeparableLogisticFourthCriticalCost

namespace LongTails.Proofs.SeparableLogisticFourthReturn

open SeparableLogisticTrajectory SeparableLogisticCoverage
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma uncommon {n : ℕ} (x : Fin n → E) (B : ℝ) {s t v : ℕ} (sv : s≤v) (vt : v<t) (k : Fin n) :
    (∑ a,weight x B v a)-weight x B v k≤
      (total x B t-total x B s)-(coeff x B t k-coeff x B s k) := by
  let z:=fun a=>coeff x B t a-coeff x B s a
  have comp a : weight x B v a≤z a := by
    have h:=coeff_mono x B a (show v+1≤t by omega)
    have add : coeff x B (v+1) a=coeff x B v a+weight x B v a := by simp only [coeff,Finset.sum_range_succ]
    change coeff x B (v+1) a≤coeff x B t a at h
    rw [add] at h
    dsimp only [z];linarith only [h,coeff_mono x B a sv]
  have l:=Finset.sum_le_sum (s:=Finset.univ.erase k) (fun a _=>comp a)
  have e₁:=Finset.sum_erase_add (s:=Finset.univ) (fun a=>weight x B v a) (Finset.mem_univ k)
  have e₂:=Finset.sum_erase_add (s:=Finset.univ) z (Finset.mem_univ k)
  have all : (∑ a,z a)=total x B t-total x B s := Finset.sum_sub_distrib _ _
  rw [all] at e₂
  change _≤_-z k
  linarith only [l,e₁,e₂]

lemma twice {n : ℕ} (x : Fin n → E) (hx : ∀ a,‖x a‖≤1) {B θ m : ℝ} (bp : 0<B) (tp : 0<θ)
    (mp : 0<m) (threshold : θ≤m/2) (thermal : 1/(B*θ)≤m/8)
    {s t : ℕ} (apart : s+2≤t) (k : Fin n) (strong : 3/4≤‖x k‖^2)
    (fs : 0≤⟪point x B s,x k⟫) (base : m≤∑ a,weight x B s a) (next : m≤∑ a,weight x B (s+1) a)
    (other : (total x B t-total x B s)-(coeff x B t k-coeff x B s k)≤m/8) : False := by
  have q0:=(uncommon x B le_rfl (show s<t by omega) k).trans other
  have q1:=(uncommon x B (Nat.le_succ s) (show s+1<t by omega) k).trans other
  have touch:=margin_touched x bp tp (s+1) k (show θ≤weight x B (s+1) k by linarith only [q1,next,threshold,mp])
  let w:=fun a=>weight x B s a
  have dot a : -1≤⟪x a,x k⟫ := by
    have ip:=(abs_le.mp (abs_real_inner_le_norm (x a) (x k))).1
    linarith only [ip,mul_le_mul (hx a) (hx k) (norm_nonneg _) zero_le_one]
  have keep a : -w a≤w a*⟪x a,x k⟫ := by
    linarith only [mul_le_mul_of_nonneg_left (dot a) (show 0≤w a from Real.sigmoid_nonneg _)]
  have rest:=Finset.sum_le_sum (s:=Finset.univ.erase k) (fun a _=>keep a)
  rw [Finset.sum_neg_distrib] at rest
  have m0:=Finset.sum_erase_add (s:=Finset.univ) w (Finset.mem_univ k)
  have score:=Finset.sum_erase_add (s:=Finset.univ) (fun a=>w a*⟪x a,x k⟫) (Finset.mem_univ k)
  rw [real_inner_self_eq_norm_sq] at score
  change ⟪point x B s+∑ a,w a • x a,x k⟫≤_ at touch
  simp only [inner_add_left,sum_inner,real_inner_smul_left] at touch
  change (∑ a,w a)-w k≤m/8 at q0
  change m≤∑ a,w a at base
  nlinarith only [q0,base,m0,score,rest,touch,fs,thermal,mp,
    mul_le_mul_of_nonneg_left strong (show 0≤w k from Real.sigmoid_nonneg _)]

lemma shape {n : ℝ} (large : 10^6≤n) :
    let k:=n-3
    let l:=(k^2-3)/(2*n)
    let C:=3+n^2/(k^2-3)
    n/4≤l ∧ k^2≤n^2 ∧ n*(C-4)≤601/100 := by
  intro k l C
  have np : 0<n := by linarith only [large]
  have n2 := mul_le_mul_of_nonneg_right large np.le
  have ke : k^2=n^2-6*n+9 := by dsimp only [k];ring
  have den : 0<k^2-3 := by nlinarith only [large,n2,ke]
  refine ⟨(le_div_iff₀ (by positivity : 0<2*n)).mpr (by nlinarith only [ke,n2,large]),
    by nlinarith only [ke,large],?_⟩
  dsimp only [C]
  field_simp [den.ne']
  nlinarith only [congrArg (fun z:ℝ=>n*z) ke,ke,n2,large]

lemma price {n k l C c S D τ V d : ℝ} (large : 10^6≤n) (ll : n/4≤l) (lu : l≤n)
    (low : n^2/8≤(k^2-3)/4) (ku : k^2≤n^2) (cp : 1≤c) (cu : c≤5) (init : n/2≤S) (tn : 0≤τ)
    (dn : 0≤d) (gap : c-C≤d) (kn : 0≤D+10*τ)
    (debit : V+(l^2/2)*(D+10*τ)≤k^2/4+(n+1)*τ+3*(l^2-1/4)+20*l^2*τ)
    (cone : (S+3*l)^2≤c*V) (identity : (n/2+3*l)^2=C*((k^2-3)/4+3*l^2)) : D+10*τ≤4096*(d+τ) := by
  let P:=(k^2-3)/4+3*l^2
  have np : 0<n := by linarith only [large]
  have lp : 0≤l := by linarith only [ll,np]
  have pos : n^2/8≤P := by dsimp only [P];nlinarith only [low,sq_nonneg l]
  have pn : 0≤P := by nlinarith only [pos,sq_nonneg n]
  have square:=mul_self_le_mul_self lp lu
  have pu : P≤4*n^2 := by dsimp only [P];nlinarith only [ku,square,sq_nonneg n]
  have cc : C*P≤c*V := by
    dsimp only [P];rw [←identity]
    exact (pow_le_pow_left₀ (by linarith only [large,lp]) (show n/2+3*l≤S+3*l by linarith only [init]) 2).trans cone
  have coeff : n+1+20*l^2≤22*n^2 := by nlinarith only [square,large,sq_nonneg (n-2)]
  have bill : V+l^2/2*(D+10*τ)≤P+22*n^2*τ := by
    dsimp only [P];nlinarith only [debit,mul_le_mul_of_nonneg_right coeff tn]
  have cap:=mul_le_mul_of_nonneg_left bill (by linarith only [cp] : 0≤c)
  have scale:=pow_le_pow_left₀ (by positivity : 0≤n/4) ll 2
  have gain:=mul_le_mul_of_nonneg_right scale kn
  have charge:=mul_le_mul_of_nonneg_right cp (mul_nonneg (by positivity : 0≤l^2/2) kn)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos np)).mp
  nlinarith only [cap,cc,gain,charge,mul_le_mul_of_nonneg_right gap pn,mul_le_mul_of_nonneg_left pu dn,
    mul_le_mul_of_nonneg_right cu (show 0≤22*n^2*τ by positivity),mul_nonneg (sq_nonneg n) tn,mul_nonneg (sq_nonneg n) dn]

end LongTails.Proofs.SeparableLogisticFourthReturn
