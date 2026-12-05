import LongTails.Proofs.SeparableLogisticIsotonic.ThermalInverse
import LongTails.Proofs.SeparableLogisticQuantileEntrance
import LongTails.Proofs.SeparableLogisticFirstFaceSeparator
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Information LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

theorem dataset {p : Params} (D : Instance p) (yg : 0<p.γ) {h : ℝ} (hn : (p.n:ℝ)≤h)
    (T : ℕ) (before : ∀i<T,1/8<h*loss D.val ((step D.val (h/p.R^2))^[i] 0)) :
    let c:=(p.R/p.γ)^2
    ∃J : ℕ,∃k : ℕ→ℕ, ∃w : ℕ→ℝ, (∀j,0<k j ∧ 1≤w j ∧ w j≤131072*h) ∧
    (T:ℝ)≤65536*((J:ℝ)+1)+66*(p.n:ℝ)*c ∧
    (∀l≤J,∀v : ℕ→ℝ,(∀j,0<v j) → Monotone v →
      ∑j∈Finset.range l,k j*contact (w j*v j) ≤ c) :=by
  intro c
  obtain ⟨yr,x,_,_,unit,_,rows⟩:=rows_scaled D yg
  obtain ⟨u,un,sep⟩:=LongTails.Proofs.SeparableLogisticFirstFaceSeparator.exact_margin D yg
  let n:ℝ:=p.n
  let g:=p.γ/p.R
  let B:=h/n
  have np : 0<n:=by dsimp [n];exact_mod_cast p.n.pos
  have n1 : 1≤n:=by dsimp [n];exact_mod_cast p.n.pos
  have hp:=np.trans_le hn
  have gp : 0<g:=div_pos yg yr
  have bp : 0<B:=div_pos hp np
  have hs i : g≤⟪u,x i⟫:=by
    have t:=sep i;rw [rows i,real_inner_smul_right] at t
    exact (div_le_iff₀ yr).mpr (by linarith only [t,mul_comm p.R (inner ℝ u (x i))])
  have margin i : 1≤⟪g⁻¹ • u,x i⟫:=by rw [real_inner_smul_left,←div_eq_inv_mul];exact (one_le_div gp).mpr (hs i)
  obtain ⟨mass,_,_,budget⟩:=LongTails.Proofs.SeparableLogisticQuantileEntrance.prefix_bound D x u yr gp hn un unit hs rows T before
  have bsize : 65536≤65536*h:=by linarith only [n1,hn]
  have lo i (il : i<T) : 1/16≤B*m x B i:=by
    have bound:=mul_le_mul_of_nonneg_left (mass i il) bp.le
    convert bound using 1
    · dsimp [B,n];field_simp
    · rfl
  have hi i (_ : i<T) : 2*(B*m x B i)≤65536*h:=by
    have am : m x B i ≤ n:=by
      calc _ ≤ ∑_j:Fin p.n,(1:ℝ):=Finset.sum_le_sum (fun _ _=>Real.sigmoid_le_one _)
           _ = n := by simp [n]
    have le:=mul_le_mul_of_nonneg_left am bp.le
    have eq : B*n=h:=div_mul_cancel₀ _ np.ne';linarith
  obtain ⟨J,k,s,sz,count,test⟩:=ode x unit (g⁻¹ • u) margin bp bsize T lo hi
  have mpay (t : ℕ) : (∑i∈Finset.range t,m x B i)=total x B t:=by
    induction t with
    | zero => simp [total,coeff]
    | succ t ih => rw [Finset.sum_range_succ,ih,total_succ];rfl
  have ident : (33*n)/g^2=33*n*c:=by dsimp only [g,c];simp [div_eq_mul_inv,mul_pow]
  have mmax : (∑i∈Finset.range T,m x B i)≤33*n*c:=by rw [mpay,←ident];exact budget
  have norm : ‖g⁻¹ • u‖^2=c:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr gp),un,mul_one]
    dsimp only [g,c];rw [inv_div]
  refine ⟨J,k,fun j=>warp (s j),fun j=>⟨(sz j).1,?_,?_⟩,by linarith only [count,mmax],?_⟩
  · have a:= (sz j).2.1
    have eq : warp 8=8/Real.exp 1:=by unfold warp;norm_num;rw [Real.exp_neg];ring
    have one : 1≤warp 8:=by rw [eq];apply (le_div_iff₀ (Real.exp_pos _)).mpr;linarith only [Real.exp_one_lt_three]
    rcases eq_or_lt_of_le a with e|e
    · simpa only [←e] using one
    · exact one.trans (strict (by norm_num) e).le
  · have p : 0<s j:=by linarith only [(sz j).2.1]
    have w : warp (s j)≤s j:=mul_le_of_le_one_right p.le (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) p.le))
    linarith only [w,(sz j).2.2]
  · rw [←norm];exact convert_charge k s J test
end
end LogisticRenewal.Thermal
