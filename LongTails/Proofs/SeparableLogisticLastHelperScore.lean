import LongTails.Proofs.SeparableLogisticLastHelper
import LongTails.Proofs.SeparableLogisticTriple

namespace LongTails.Proofs.SeparableLogisticLastHelperScore

open SeparableLogisticTrajectory
open scoped RealInnerProductSpace

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma history {n:ℕ} (x : Fin n → E) (z:Fin n) {B θ h τ:ℝ} (bp:0<B) (tp:0<θ) (hp:0≤h) (hx:‖x z‖≤1)
    (cross:∀ i,i≠z → ⟪x i,x z⟫≤h) (heat:1/(B*θ)≤τ) (t:ℕ) (ht:1≤t) (ghost:(t:ℝ)*θ≤τ) :
    coeff x B t z≤1/2+τ ∨
    ⟪point x B t,x z⟫≤1+2*τ+h*(total x B t-coeff x B t z-((n:ℝ)-1)/2) := by
  classical
  let L:=(Finset.range t).filter (fun j=>1≤j ∧ θ≤weight x B j z)
  have absent s (st:s≤t) (miss:∀ u,s≤u → u<t → u∉L) (s1:1≤s) :
      coeff x B t z-coeff x B s z≤τ := by
    have low u (su:s≤u) (ut:u<t) : weight x B u z≤θ := le_of_not_ge (fun hot=>miss u su ut (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ut,s1.trans su,hot⟩))
    have b:=coeff_interval_le x B θ s t st z low
    have ticks : ((t-s:ℕ):ℝ)≤t := by exact_mod_cast Nat.sub_le t s
    exact b.trans ((mul_le_mul_of_nonneg_right ticks tp.le).trans ghost)
  by_cases ne:L.Nonempty
  · right
    let last:=L.max' ne
    have mem:=Finset.mem_filter.mp (L.max'_mem ne)
    have paid : 1≤last ∧ θ≤weight x B last z := mem.2
    have cut : last<t := Finset.mem_range.mp mem.1
    have tail:=absent (last+1) (by omega) (fun u su _ um=>by have h:=L.le_max' u um;change u≤last at h;omega) (by omega)
    have next : coeff x B (last+1) z=coeff x B last z+weight x B last z := by simp only [coeff,Finset.sum_range_succ]
    rw [next] at tail
    have unit : weight x B last z≤1 := Real.sigmoid_le_one _
    have age : coeff x B t z-coeff x B last z≤1+τ := by linarith only [tail,unit]
    apply SeparableLogisticLastHelper.increment x (point x B t) (point x B last) (coeff x B t) (coeff x B last) z hp hx
      (fun i=>SeparableLogisticTriple.initial_weight x B last paid.1 i) (fun i=>coeff_mono x B i cut.le) age
      ((margin_touched x bp tp last z paid.2).trans heat) cross
    rw [point_eq,point_eq];simp only [sub_smul,Finset.sum_sub_distrib]
  · left
    have b:=absent 1 ht (fun u _ _ m=>ne ⟨u,m⟩) le_rfl
    have first : coeff x B 1 z=1/2 := by simp [coeff,weight,point]
    linarith only [b,first]

lemma direction {n:ℕ} (x : Fin n → E) (z j : Fin n) (h:2/3≤⟪x j,x z⟫) (hx : ∀ i,‖x i‖≤1) :
    ‖x z-(2/3:ℝ) • x j‖≤3/4 := by
  have eq:=norm_sub_sq_real (x z) ((2/3:ℝ) • x j)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2/3),real_inner_smul_right,real_inner_comm (x j) (x z)] at eq
  by_contra! bad
  nlinarith only [mul_self_lt_mul_self (by norm_num : (0:ℝ)≤3/4) bad,eq,h,pow_le_pow_left₀ (norm_nonneg _) (hx z) 2,pow_le_pow_left₀ (norm_nonneg _) (hx j) 2]

lemma correlations {n:ℕ} (x : Fin n → E) (z:Fin n) (w:E) (q : Fin n → ℝ)
    {τ:ℝ} (tn:0≤τ) (qn:∀ i,0≤q i) (mass:1≤∑ i,q i) (low:407*(∑ i,q i)/1000≤‖w‖)
    (hot:τ≤(∑ i,q i)/10^5) (hx:∀ i,‖x i‖≤1) (far:∀ i j,-(39/50:ℝ)≤⟪x i,x j⟫)
    (eq:w=∑ i,q i • x i) (cold:∀ i,i≠z → ⟪w,x i⟫≤τ) :
    ∀ j,j≠z → ⟪x j,x z⟫≤2/3 := by
  let S:=∑ i,q i
  have sp : 0<S := by linarith only [mass]
  have wu : ‖w‖≤S := by
    rw [eq];apply (norm_sum_le _ _).trans
    exact Finset.sum_le_sum (fun i _=>by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (qn i)];simpa only [mul_one] using mul_le_mul_of_nonneg_left (hx i) (qn i))
  intro j jz
  by_contra! big
  have score : (q z)*(2/3)-(39/50)*(S-q z)≤⟪w,x j⟫ := by
    have close:=mul_le_mul_of_nonneg_left big.le (qn z)
    rw [real_inner_comm (x z) (x j)] at close
    have rest:=Finset.sum_le_sum (s:=Finset.univ.erase z) (fun i _=>mul_le_mul_of_nonneg_left (far i j) (qn i))
    rw [←Finset.sum_mul] at rest
    have sum : S=q z+∑ i∈Finset.univ.erase z,q i := (Finset.add_sum_erase _ _ (Finset.mem_univ z)).symm
    rw [eq,sum_inner];simp only [real_inner_smul_left]
    rw [←Finset.add_sum_erase (Finset.univ (α:=Fin n)) (fun i=>q i*⟪x i,x j⟫) (Finset.mem_univ z)]
    linarith only [rest,sum,close]
  have limited : 217*q z≤117*S+150*τ := by linarith only [score,cold j jz]
  have bound:=SeparableLogisticLastHelper.projected x w q z tn qn eq cold
  have angle:=(real_inner_le_norm w (x z-(2/3:ℝ) • x j)).trans (mul_le_mul_of_nonneg_left (direction x z j big.le hx) (norm_nonneg w))
  rw [inner_sub_right,real_inner_smul_right] at angle
  have dot : ⟪w,x z⟫≤(3/4)*‖w‖+τ := by linarith only [angle,cold j jz,tn]
  have az : q z≤S := Finset.single_le_sum (f:=q) (fun i _=>qn i) (Finset.mem_univ z)
  change τ≤S/10^5 at hot
  change ‖w‖^2≤q z*⟪w,x z⟫+τ*S at bound
  change 407*S/1000≤‖w‖ at low
  have error : τ*S≤S^2/10^5 := by nlinarith only [mul_le_mul_of_nonneg_right hot sp.le]
  have supply : 217*q z*‖w‖≤117*S*‖w‖+150*τ*S := by nlinarith only [mul_le_mul_of_nonneg_right limited (norm_nonneg w),mul_le_mul_of_nonneg_left wu tn]
  nlinarith only [bound,mul_le_mul_of_nonneg_left dot (qn z),mul_le_mul_of_nonneg_right az tn,supply,error,
    mul_le_mul_of_nonneg_right low (norm_nonneg w),mul_le_mul_of_nonneg_left low sp.le,sq_pos_of_pos sp]

end LongTails.Proofs.SeparableLogisticLastHelperScore
