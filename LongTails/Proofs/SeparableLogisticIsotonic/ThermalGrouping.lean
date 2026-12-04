import LongTails.Proofs.SeparableLogisticIsotonic.ThermalActual
import LongTails.Proofs.SeparableLogisticIsotonic.ThermalCell
namespace LogisticRenewal.Thermal
noncomputable section

lemma rent {k : ℝ} (hk : 65536≤k) : 2*(1+Real.log k)+4*Real.log 2≤(k-1)/16 := by
  have kp : 0<k:=by linarith
  have sp:=Real.sqrt_pos.mpr kp
  have sq:=Real.sq_sqrt kp.le
  have s256 : 256≤Real.sqrt k:=by nlinarith only [sq,hk,sp]
  have id : Real.log k=2*Real.log (Real.sqrt k):=by conv_lhs => rw [←sq,Real.log_pow];norm_num
  have bound:=Real.log_le_sub_one_of_pos sp
  have two:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  nlinarith only [sq,id,bound,two,mul_nonneg (show 0≤Real.sqrt k-256 by linarith) (show 0≤Real.sqrt k+192 by linarith)]

lemma single {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι→ℝ) (lo : ∀ i,1/16≤a i)
    (large : 65536≤(Fintype.card ι:ℝ)) :
    (∑ i,(a i^2+2*a i*(1+Real.log (2*(∑ j,a j)/a i))))+2*(∑ j,a j)*Real.log 2≤(∑ i,a i)^2 := by
  classical
  let S:=∑ i,a i
  let k:ℝ:=Fintype.card ι
  have ap i : 0<a i:=by linarith only [lo i]
  have sp : 0<S:=Finset.sum_pos (fun i _=>ap i) Finset.univ_nonempty
  have kp : 0<k:=by dsimp [k];positivity
  have ls:=logsum a (fun _=>S) ap (fun _=>sp)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ls
  change (∑ i,a i*Real.log (S/a i))≤S*Real.log (k*S/S) at ls
  rw [mul_div_cancel_right₀ _ sp.ne'] at ls
  have rem i : (k-1)/16 ≤ S-a i:=by
    have q:=Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _=>lo j)
    rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
      Finset.sum_erase_eq_sub (Finset.mem_univ i)] at q
    rw [nsmul_eq_mul,Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance),Nat.cast_one] at q
    change _≤S-a i at q
    dsimp [k];linarith
  have er:=rent large
  let cost i:=a i^2+2*a i*(1+Real.log (2*S/a i))
  have each i : cost i+2*a i*Real.log 2 ≤ a i*S + 2*a i*(Real.log (S/a i)-Real.log k) := by
    have rr:=mul_le_mul_of_nonneg_left (er.trans (rem i)) (ap i).le
    dsimp only [cost]
    rw [mul_div_assoc,Real.log_mul (by norm_num) (div_pos sp (ap i)).ne']
    linarith only [rr]
  have total : (∑ i,cost i) + (∑ i,2*a i*Real.log 2) ≤
      (∑ i,a i*S) + ((∑ i,2*a i*Real.log (S/a i)) - ∑ i,2*a i*Real.log k) := by
    rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum;intro i _;simpa only [mul_sub] using each i
  simp_rw [mul_assoc (2:ℝ)] at total
  simp only [←Finset.mul_sum,←Finset.sum_mul] at total
  change (∑ i,cost i)+2*S*Real.log 2≤S^2
  change (∑ i,cost i)+2*(S*Real.log 2)≤S*S+(2*(∑ i,a i*Real.log (S/a i))-2*(S*Real.log k)) at total
  linarith
end
end LogisticRenewal.Thermal
