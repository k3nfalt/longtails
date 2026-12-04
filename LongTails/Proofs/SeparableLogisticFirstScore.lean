import LongTails.Algorithms.SeparableLogisticFirstRate
import LongTails.Proofs.SeparableLogisticCriticalGeometry

namespace LongTails.Proofs.SeparableLogisticFirstScore

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Algorithms.SeparableLogisticFirstRate
open scoped RealInnerProductSpace

lemma above_two (p : Params) : 2<limit p := by
  unfold limit
  split
  · norm_num
  next h =>
    have hN : 3≤(p.n:ℝ) := by exact_mod_cast (by omega : 3≤(p.n:ℕ))
    have h := div_pos (by norm_num : (0:ℝ)<2) (show 0<(p.n:ℝ)-2 by linarith)
    linarith

lemma outside {p : Params} (hγ : 0<p.γ) (h : ¬(p.R/p.γ)^2<limit p) : ¬p.R^2≤2*p.γ^2 := by
  intro hh
  apply h
  rw [div_pow]
  exact ((div_le_iff₀ (sq_pos_of_pos hγ)).mpr hh).trans_lt (above_two p)

lemma scale_pos {p : Params} (hγ : 0<p.γ) (hlt : (p.R/p.γ)^2<limit p) :
    0<scale p := by
  let N := (p.n:ℝ)
  have hG := sq_pos_of_pos hγ
  have hn : 0<(p.n:ℕ) := p.n.pos
  unfold scale
  dsimp only
  by_cases h : (p.n:ℕ)≤2
  · have h' : (p.n:ℝ)≤2 := by exact_mod_cast h
    rw [max_eq_left (by linarith : (p.n:ℝ)-1≤2)]
    unfold limit at hlt
    rw [ite_eq_left h,div_pow,div_lt_iff₀ hG] at hlt
    obtain h₁|h₂ : (p.n:ℕ)=1 ∨ (p.n:ℕ)=2 := by omega
    · have hx : (p.n:ℝ)=1 := by exact_mod_cast h₁
      rw [hx]; norm_num; positivity
    · have hx : (p.n:ℝ)=2 := by exact_mod_cast h₂
      rw [hx]; norm_num; nlinarith only [hlt]
  · have h' : 3≤(p.n:ℝ) := by exact_mod_cast (by omega : 3≤(p.n:ℕ))
    rw [max_eq_right (by linarith : 2≤(p.n:ℝ)-1)]
    unfold limit at hlt
    rw [ite_eq_right h,div_pow,div_lt_iff₀ hG] at hlt
    apply div_pos _ (by positivity [show 0<(p.n:ℝ)-1 by linarith])
    have hN : 0<(p.n:ℝ)-2 := by linarith
    have hh := mul_lt_mul_of_pos_right hlt hN
    have he : (2+2/((p.n:ℝ)-2))*p.γ^2*((p.n:ℝ)-2)=2*((p.n:ℝ)-1)*p.γ^2 := by field_simp; ring
    rw [he] at hh
    nlinarith only [mul_lt_mul_of_pos_left hh (show 0<2*((p.n:ℝ)-1) by linarith)]

lemma sum_score {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (i : Fin p.n) :
    scale p ≤ ∑ j,⟪signed D.val j,signed D.val i⟫ := by
  classical
  let N := (p.n:ℝ)
  let t := max 2 (N-1)
  let x := signed D.val i
  let M := ∑ j∈Finset.univ.erase i,signed D.val j
  let w := fun j : Fin p.n => if j=i then t else 1
  have ht : 2≤t := le_max_left _ _
  have htp : 0<t := by linarith
  have hweights : ∑ j,w j=t+N-1 := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]
    have hs : ∑ j∈Finset.univ.erase i,w j=∑ _j∈Finset.univ.erase i,(1:ℝ) :=
      Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj))
    simp [hs,w]
    ring
  have hn : 1≤N := by dsimp only [N]; exact_mod_cast (p.n.pos : 1≤(p.n:ℕ))
  have hc := cone_margin D hR w (fun j => by dsimp only [w]; split <;> linarith) (by rw [hweights]; linarith)
  have hsum : (∑ j,w j • signed D.val j)=t • x+M := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [w,ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  have hscale : p.R • (∑ j,w j • row D.val j)=t • x+M := by
    rw [← hsum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [row,smul_smul]
    congr 1
    field_simp
  have hdot : ∑ j,⟪signed D.val j,signed D.val i⟫=‖x‖^2+⟪M,x⟫ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),real_inner_self_eq_norm_sq]
    simp only [M,sum_inner,x]
  have hRn := fun j => (SeparableLogisticComparator.norm_signed_le D.val j).trans_eq D.property.2
  have hMn : ‖M‖≤(N-1)*p.R := by
    apply (norm_sum_le _ _).trans
    exact (Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => hRn j)).trans_eq (by simp [N])
  have hcone : (t+N-1)*p.γ≤‖t • x+M‖ := by
    rw [hweights] at hc
    rw [← hscale,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    have h := mul_le_mul_of_nonneg_right hc hR.le
    convert h using 1 <;> field_simp
  have hsq := pow_le_pow_left₀ (show 0≤(t+N-1)*p.γ by positivity [show 0≤t+N-1 by linarith]) hcone 2
  rw [norm_add_sq_real,real_inner_smul_left,show ⟪x,M⟫=⟪M,x⟫ from real_inner_comm _ _,norm_smul,Real.norm_eq_abs,abs_of_pos htp] at hsq
  change ((t+N-1)^2*p.γ^2-((N-1)^2+t*(t-2))*p.R^2)/(2*t)≤_
  rw [div_le_iff₀ (by positivity),hdot]
  have hnorm := pow_le_pow_left₀ (norm_nonneg x) (hRn i) 2
  nlinarith only [hsq,pow_le_pow_left₀ (norm_nonneg M) hMn 2,
    mul_le_mul_of_nonneg_left hnorm (show 0≤t*(t-2) by positivity [sub_nonneg.mpr ht])]

lemma readout {p : Params} (D : Data p) (η : ℝ) (z : Point p) :
    ⟪step D η 0,z⟫=η/(2*(p.n:ℝ))*(∑ j,⟪signed D j,z⟫) := by
  simp only [step,gradient,smul_neg,sub_neg_eq_add,zero_add,inner_zero_left,neg_zero,Real.sigmoid_zero,
    real_inner_smul_left,sum_inner,← Finset.mul_sum]
  ring

lemma hit {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (hlt : (p.R/p.γ)^2<limit p) :
    0<rate p ∧ loss D.val ((stoppedStep D.val (rate p))^[1] 0)≤p.ε := by
  let L := Real.log (1/p.ε)
  have hp := scale_pos hγ hlt
  have hlog : Real.log 2<1 := by linarith only [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num)]
  have hL : 0<L := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith))
  have hn : 0<(p.n:ℝ) := by exact_mod_cast p.n.pos
  have hη : 0<rate p := by dsimp only [rate]; positivity
  have hscore (i : Fin p.n) : L≤⟪step D.val (rate p) 0,signed D.val i⟫ := by
    rw [readout]
    have hh := mul_le_mul_of_nonneg_left (sum_score D hR hγ i) (show 0≤rate p/(2*(p.n:ℝ)) by positivity)
    exact (show L=rate p/(2*(p.n:ℝ))*scale p by dsimp only [rate,L]; field_simp).trans_le hh
  refine ⟨hη,?_⟩
  simp only [Function.iterate_one,stoppedStep,loss_zero,ite_eq_right (not_le.mpr he)]
  unfold loss
  rw [div_le_iff₀ hn]
  calc
    _ ≤ ∑ _i : Fin p.n,p.ε := by
      apply Finset.sum_le_sum
      intro i _
      have h := Real.log_le_sub_one_of_pos (show 0<1+Real.exp (-⟪step D.val (rate p) 0,signed D.val i⟫) by positivity)
      have hE : Real.exp (-L)=p.ε := by rw [Real.exp_neg,Real.exp_log (by positivity : 0<1/p.ε),one_div,inv_inv]
      linarith only [h,Real.exp_le_exp.mpr (neg_le_neg (hscore i)),hE]
    _ = _ := by simp [mul_comm]

end LongTails.Proofs.SeparableLogisticFirstScore
