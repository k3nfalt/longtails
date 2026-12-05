import LongTails.Proofs.SeparableLogisticIsotonic.ThermalGrouping
namespace LogisticRenewal.Thermal
noncomputable section

lemma multiple {ι : Type*} [Fintype ι] (a : ι→ℝ) {s : ℝ} (large : 65536≤s)
    (lo : ∀i,1/16≤a i) (hi : ∀i,2*a i≤s) :
    (∑ i,(a i^2+2*a i*(1+Real.log (2*s/a i))))+2*(∑j,a j)*Real.log 2≤(∑i,a i)*s := by
  have p : 0<s:=by linarith
  have bound i : a i^2+2*a i*(1+Real.log (2*s/a i))+a i*(2*Real.log 2)≤a i*s := by
    have ap : 0<a i:=by linarith only [lo i]
    have big : 2*s/a i≤32*s:=(div_le_iff₀ ap).mpr (by nlinarith only [mul_le_mul_of_nonneg_left (lo i) p.le])
    have h:=Real.log_le_log (div_pos (by positivity) ap) big
    rw [show 32*s=(2:ℝ)^5*s by norm_num,Real.log_mul (by norm_num) p.ne',Real.log_pow] at h
    have h2:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have gap : 2*(1+Real.log (2*s/a i))+2*Real.log 2≤s/2 := by
      have r:=rent large
      norm_num at h2 h
      linarith only [r,h2,h,large]
    nlinarith only [mul_le_mul_of_nonneg_left gap ap.le,mul_le_mul_of_nonneg_left (hi i) ap.le]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bound i)
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul] at all
  linarith only [all,show (∑j,a j)*(2*Real.log 2)=2*(∑j,a j)*Real.log 2 by ring]
end
end LogisticRenewal.Thermal
