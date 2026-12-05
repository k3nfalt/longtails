import LongTails.Proofs.SeparableLogisticLastHelperScore
import LongTails.Proofs.SeparableLogisticFirstFaceRadial

namespace LongTails.Proofs.SeparableLogisticSingleHelper

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma radial (w V u:E) {S c g δ:ℝ} (sp:2≤S) (gp:0<g) (cg:c*g^2=1) (dp:0<δ)
    (gap:10^5*δ≤9-c) (hu:‖u‖=1) (wu:g*S≤⟪u,w⟫) (vu:3*g≤⟪u,V⟫)
    (vn:‖V‖^2≤3+4*δ) (touch:⟪w,V⟫≤4*δ) :
    S^2/6+100*δ*S^2≤‖w‖^2 := by
  have cp : 0<c := pos_of_mul_pos_left (by linarith only [cg] : 0<c*g^2) (sq_nonneg _)
  have sn : 0≤S := by linarith only [sp]
  have iv : 1/9+(9-c)/81≤g^2 := (mul_le_mul_iff_right₀ cp).mp (by nlinarith only [cg,sq_nonneg (c-9)])
  let l:=S/6
  have lp : 0≤l := by dsimp only [l];positivity
  have b:=real_inner_le_norm u (w+l • V)
  rw [hu,one_mul,inner_add_right,real_inner_smul_right] at b
  have lower : g*(S+3*l)≤‖w+l • V‖ := by nlinarith only [wu,b,mul_le_mul_of_nonneg_left vu lp]
  have sq:=pow_le_pow_left₀ (by positivity : 0≤g*(S+3*l)) lower 2
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg lp,real_inner_smul_right] at sq
  have gterm:=mul_le_mul_of_nonneg_right iv (sq_nonneg (S+3*l))
  have gpterm:=mul_le_mul_of_nonneg_right gap (sq_nonneg S)
  have ratio:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sp sn) dp.le
  dsimp only [l] at sq gterm
  nlinarith only [sq,gterm,gpterm,ratio,mul_nonneg dp.le (sq_nonneg S),mul_le_mul_of_nonneg_left vn (sq_nonneg (S/6)),mul_le_mul_of_nonneg_left touch sn]

lemma ceiling {n:ℕ} (x:Fin n → E) (z:Fin n) (hn:n=4) {B θ τ:ℝ}
    (bp:0<B) (tp:0<θ) (tn:0<τ) (hx:∀ i,‖x i‖≤1) (far:∀ i j,-(39/50:ℝ)≤⟪x i,x j⟫)
    (t:ℕ) (ht:1≤t) (heat:1/(B*θ)≤τ) (ghost:(t:ℝ)*θ≤τ)
    (cold:∀ i,i≠z → ⟪point x B t,x i⟫≤τ)
    (small:τ≤total x B t/10^5) (wlow:407*total x B t/1000≤‖point x B t‖) :
    ‖point x B t‖^2≤(total x B t)^2/6+3*τ*total x B t := by
  let q:=coeff x B t
  let S:=total x B t
  let w:=point x B t
  have init:=total_mono x B ht
  have n4 : (n:ℝ)=4 := by exact_mod_cast hn
  rw [SeparableLogisticFirstFaceEnergy.initial,Fintype.card_fin,n4] at init
  have sp : 2≤S := by change 2≤total x B t;linarith only [init]
  have sn : 0≤S := by linarith only [sp]
  have cross:=SeparableLogisticLastHelperScore.correlations x z w q tn.le (coeff_nonneg x B t)
    (by change 1≤S;linarith only [sp]) wlow small hx far (point_eq x B t) cold
  have proj:=SeparableLogisticLastHelper.projected x w q z tn.le (coeff_nonneg x B t) (point_eq x B t) cold
  change ‖w‖^2≤q z*⟪w,x z⟫+τ*S at proj
  have zpos : 0≤q z:=coeff_nonneg _ _ _ _
  have az : q z≤S := Finset.single_le_sum (f:=q) (fun i _=>coeff_nonneg x B t i) (Finset.mem_univ z)
  change 407*S/1000≤‖w‖ at wlow
  change ‖w‖^2≤S^2/6+3*τ*S
  change τ≤S/10^5 at small
  have wu : ‖w‖≤S := by
    rw [show w=∑ i,q i • x i from point_eq x B t];apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun i _=>by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg x B t i)];simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i) (coeff_nonneg x B t i))
  rcases SeparableLogisticLastHelperScore.history x z bp tp (by norm_num : (0:ℝ)≤2/3) (hx z) cross heat t ht ghost with first | late
  · exfalso
    have zz : q z≤1/2+τ:=first
    have dot:=(real_inner_le_norm w (x z)).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx z) (norm_nonneg w))
    have low:=mul_le_mul_of_nonneg_right wlow (norm_nonneg w)
    nlinarith only [proj,mul_le_mul_of_nonneg_left dot zpos,mul_le_mul_of_nonneg_right zz (norm_nonneg w),low,
      mul_le_mul_of_nonneg_left wu tn.le,mul_le_mul_of_nonneg_right small sn,
      mul_le_mul_of_nonneg_left wlow sn,mul_le_mul_of_nonneg_right sp (norm_nonneg w),sq_pos_of_pos (by linarith only [sp] : 0<S)]
  · let A:=Finset.univ.erase z
    have card : (A.card:ℝ)=3 := by simp [A,hn]
    have past:=Finset.sum_le_sum (s:=A) (fun k _=>SeparableLogisticTriple.initial_weight x B t ht k)
    rw [Finset.sum_const,nsmul_eq_mul,card] at past
    have start : q z+3/2≤S := by
      have eq : S=q z+∑ k∈A,q k := (Finset.add_sum_erase _ q (Finset.mem_univ z)).symm
      change 3*(1/2)≤∑ k∈A,q k at past
      linarith only [past,eq]
    change ⟪w,x z⟫≤1+2*τ+2/3*(S-q z-((n:ℝ)-1)/2) at late
    rw [n4] at late
    have cost:=SeparableLogisticLastHelper.angular (A:=3/2) (H:=2/3) (by norm_num) zpos start (by norm_num)
      (proj.trans (by nlinarith only [mul_le_mul_of_nonneg_left late zpos] : _≤q z*(1+2*τ+2/3*(S-q z-3/2))+τ*S))
    nlinarith only [cost,mul_le_mul_of_nonneg_right az tn.le]

lemma exclude {n:ℕ} (x:Fin n → E) (z:Fin n) (hn:n=4) {B θ τ:ℝ}
    (bp:0<B) (tp:0<θ) (tn:0<τ) (hx:∀ i,‖x i‖≤1) (far:∀ i j,-(7/9:ℝ)≤⟪x i,x j⟫)
    (t:ℕ) (ht:1≤t) (heat:1/(B*θ)≤τ) (ghost:(t:ℝ)*θ≤τ)
    (cold:∀ i,i≠z → ⟪point x B t,x i⟫≤τ)
    (small:τ≤total x B t/10^5) (bound:(total x B t)^2/6+50*τ*(total x B t)^2≤‖point x B t‖^2) : False := by
  let q:=coeff x B t
  let S:=total x B t
  let w:=point x B t
  have init:=total_mono x B ht
  have n4 : (n:ℝ)=4 := by exact_mod_cast hn
  rw [SeparableLogisticFirstFaceEnergy.initial,Fintype.card_fin,n4] at init
  have sp : 2≤S := by change 2≤total x B t;linarith only [init]
  have sn : 0≤S := by linarith only [sp]
  have wlow : 407*S/1000≤‖w‖ := by
    by_contra! neg
    have low:=mul_self_lt_mul_self (norm_nonneg _) neg
    change S^2/6+50*τ*S^2≤‖w‖^2 at bound
    nlinarith only [low,bound,mul_nonneg tn.le (sq_nonneg S),sq_nonneg S]
  have high i j : -(39/50:ℝ)≤⟪x i,x j⟫ := by linarith only [far i j]
  have cap:=ceiling x z hn bp tp tn hx high t ht heat ghost cold small wlow
  change ‖w‖^2≤S^2/6+3*τ*S at cap
  change S^2/6+50*τ*S^2≤‖w‖^2 at bound
  nlinarith only [cap,bound,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sp sn) tn.le,
    mul_pos tn (by linarith only [sp] : 0<S)]

end LongTails.Proofs.SeparableLogisticSingleHelper
