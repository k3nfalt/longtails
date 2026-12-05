import LongTails.Proofs.SeparableLogisticTriplePair

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalAngle

open SeparableLogisticTriplePair SeparableLogisticTripleScores

lemma length_angle {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {x : ι→E} {g : ℝ} (z : Rows x g) (e : Fin 3≃ι) (u : E) (unit : ‖u‖=1)
    (gp : 0<g) (sep : ∀ i,g≤⟪u,x i⟫) :
    g^2≤2*angle z e*(z.l (e 1))^2 := by
  let v := z.e (e 0)+z.e (e 1)
  have eq : ‖v‖^2=2*angle z e := by
    dsimp only [v,angle];rw [norm_add_sq_real,z.unit,z.unit];ring
  have lo (i : Fin 3) : g≤z.l (e i)*⟪u,z.e (e i)⟫ := by
    have s := sep (e i)
    rwa [z.decomp (e i),real_inner_smul_right] at s
  have non : 0≤⟪u,z.e (e 0)⟫ := by
    by_contra! h
    have := mul_neg_of_pos_of_neg (gp.trans_le (z.len (e 0)).1) h
    linarith only [this,lo 0,gp]
  have cap := real_inner_le_norm u v
  rw [unit,one_mul] at cap
  change ⟪u,z.e (e 0)+z.e (e 1)⟫≤‖v‖ at cap
  rw [inner_add_right] at cap
  have bp := gp.trans_le (z.len (e 1)).1
  have gain : g≤z.l (e 1)*‖v‖ := by
    linarith only [lo 1,mul_le_mul_of_nonneg_left cap bp.le,mul_nonneg bp.le non]
  have sq := pow_le_pow_left₀ gp.le gain 2
  rwa [mul_pow,eq,mul_comm] at sq

lemma logarithmic_charge {P Q C t : ℝ} (pp : 0<P) (qn : 0≤Q) (cn : 0≤C)
    (linear : Q≤P → t≤C*(Q/P)) (constant : P≤Q → t≤C) :
    t≤2*C*Real.log ((P+Q)/P) := by
  have sum : 0<P+Q := by positivity
  have lb := Real.one_sub_inv_le_log_of_pos (div_pos sum pp)
  rw [inv_div] at lb
  have eq : 1-P/(P+Q)=Q/(P+Q) := by field_simp;ring
  rw [eq] at lb
  rcases le_total Q P with h|h
  · have f : Q/P≤2*(Q/(P+Q)) := by
      rw [mul_div_assoc',div_le_div_iff₀ pp sum]
      nlinarith only [mul_le_mul_of_nonneg_left h qn]
    nlinarith only [linear h,mul_le_mul_of_nonneg_left f cn,mul_le_mul_of_nonneg_left lb cn]
  · have f : 1/2≤Q/(P+Q) := by rw [le_div_iff₀ sum];linarith only [h]
    nlinarith only [constant h,mul_le_mul_of_nonneg_left (f.trans lb) cn]

end LongTails.Proofs.SeparableLogisticThermalAngle
