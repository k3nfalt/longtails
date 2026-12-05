import LongTails.Proofs.SeparableLogisticIsotonic.ThermalObservable
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic

lemma onto {t : ℝ} (tp : 0<t) : ∃s : ℝ,0<s ∧ warp s=t:=by
  have ts : t≤t+8:=by linarith
  have cv : ContinuousOn warp (Set.Icc t (t+8)):=by
    apply continuousOn_id.mul
    apply Real.continuous_exp.comp_continuousOn
    exact continuousOn_const.div continuousOn_id (fun x hx=>(tp.trans_le hx.1).ne')
  have lo : warp t≤t:=by
    dsimp [warp];apply mul_le_of_le_one_right tp.le
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) tp.le)
  have hi : t≤warp (t+8):=by
    have p : 0<t+8:=by linarith
    have q:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-8/(t+8))) p.le
    change t≤(t+8)*Real.exp (-8/(t+8))
    convert q using 1;field_simp;ring
  obtain ⟨s,mem,he⟩:=intermediate_value_Icc ts cv (show t∈Set.Icc (warp t) (warp (t+8)) from ⟨lo,hi⟩)
  exact ⟨s,tp.trans_le mem.1,he⟩

lemma convert_charge (k : ℕ→ℕ) (s : ℕ→ℝ) (J : ℕ) {C : ℝ}
    (cert : ∀l≤J,∀h : ℕ→ℝ,(∀j,0<h j) → Antitone h →
      ∑j∈Finset.range l,k j*contact (warp (s j)/warp (h j)) ≤ C) :
    ∀l≤J,∀v : ℕ→ℝ,(∀j,0<v j) → Monotone v →
      ∑j∈Finset.range l,k j*contact (warp (s j)*v j) ≤ C :=by
  intro l le v vp vm
  choose h hp val using fun j=>onto (one_div_pos.mpr (vp j))
  have down : Antitone h:=by
    intro i j ij
    by_contra! fail
    have compare:=strict (hp i) fail
    rw [val i,val j] at compare
    exact (one_div_le_one_div_of_le (vp i) (vm ij)).not_gt compare
  have q:=cert l le h hp down
  simpa [val] using q
end
end LogisticRenewal.Thermal
