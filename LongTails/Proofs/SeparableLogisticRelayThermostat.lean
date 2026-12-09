import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticRelayThermostat

noncomputable def lower (β T : ℝ) := β*T/(10*(Real.exp (4*β)-1))
noncomputable def upper (β T : ℝ) := 8*β*T/(Real.exp (3*β/5)-1)

lemma invariant {U V Z T β : ℝ} (b : 0<β) (v : 0<V)
    (start : U∈Set.Icc (lower β T) (upper β T))
    (gain : V-U∈Set.Icc (β*T/10) (8*β*T))
    (drop : Real.log V-Z∈Set.Icc (3*β/5) (4*β)) :
    Real.exp Z∈Set.Icc (lower β T) (upper β T) := by
  have el := Real.exp_pos (4*β)
  have eu := Real.exp_pos (3*β/5)
  have dl : 0<Real.exp (4*β)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith only [b]))
  have du : 0<Real.exp (3*β/5)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith only [b]))
  have idl : lower β T*(Real.exp (4*β)-1)=β*T/10 := by
    dsimp only [lower];rw [←div_div,div_mul_cancel₀ _ dl.ne']
  have idu : upper β T*(Real.exp (3*β/5)-1)=8*β*T := by
    exact div_mul_cancel₀ _ du.ne'
  have eq : Real.exp Z=V/Real.exp (Real.log V-Z) := by
    rw [eq_div_iff (Real.exp_pos _).ne',←Real.exp_add,show Z+(Real.log V-Z)=Real.log V by ring,Real.exp_log v]
  rw [eq]
  constructor
  · apply le_trans _ (div_le_div_of_nonneg_left v.le (Real.exp_pos _) (Real.exp_le_exp.mpr drop.2))
    apply (le_div_iff₀ el).mpr
    linarith only [idl,gain.1,start.1]
  · apply le_trans (div_le_div_of_nonneg_left v.le eu (Real.exp_le_exp.mpr drop.1)) _
    apply (div_le_iff₀ eu).mpr
    linarith only [idu,gain.2,start.2]

lemma range {β T : ℝ} (b : 0<β) (tp : 0<T) (band : 8*β≤Real.log T) :
    β*Real.sqrt T/10≤lower β T ∧ upper β T≤14*T := by
  have base := Real.exp_le_exp.mpr band
  rw [Real.exp_log tp,show 8*β=4*β+4*β by ring,Real.exp_add] at base
  have sr := Real.sq_sqrt tp.le
  have cmp : Real.exp (4*β)≤Real.sqrt T := (sq_le_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    (by nlinarith only [base,sr])
  have dp : 0<Real.exp (4*β)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith only [b]))
  have eq := Real.add_one_le_exp (3*β/5)
  have du : 0<Real.exp (3*β/5)-1 := by linarith only [eq,b]
  unfold lower upper
  constructor
  · apply (le_div_iff₀ (mul_pos (by norm_num) dp)).mpr
    have q := mul_le_mul_of_nonneg_left cmp (Real.sqrt_nonneg T)
    nlinarith only [mul_le_mul_of_nonneg_left q b.le,mul_nonneg b.le (Real.sqrt_nonneg T),
      congrArg (fun x:ℝ=>β*x) sr]
  · apply (div_le_iff₀ du).mpr
    nlinarith only [mul_le_mul_of_nonneg_right eq tp.le,mul_nonneg b.le tp.le]

end LongTails.Proofs.SeparableLogisticRelayThermostat
