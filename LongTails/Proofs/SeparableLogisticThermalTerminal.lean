import LongTails.Proofs.SeparableLogisticThermalLabels
import LongTails.Proofs.SeparableLogisticThermalReturnCharge

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalTerminal

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticThermalRegion SeparableLogisticThermalLabels

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B θ m τ : ℝ}

lemma first {i : ι} {s K : ℕ} (hit : seen x B θ s K i) :
    ∃ j<K,θ≤weight x B (s+j) i ∧ ∀ h<j,weight x B (s+h) i<θ := by
  classical
  let j := Nat.find hit
  obtain ⟨jk,warm⟩ := Nat.find_spec hit
  refine ⟨j,jk,warm,?_⟩
  intro h hj
  by_contra! warm
  exact Nat.find_min hit hj ⟨by change j<K at jk;omega,warm⟩

lemma score (z : Rows x g) (gp : 0<g) (bp : 0<B) (tp : 0<θ) (t : ℕ) (i : ι)
    (warm : θ≤weight x B t i) (ln : Real.log (1/θ)≤B*g*τ) (tn : 0≤τ) : z.score B t i≤τ := by
  let v := z.score B t i
  have ep : Real.exp (B*z.l i*v)≤1/θ := by
    change θ≤Real.sigmoid (-(B*⟪point x B t,x i⟫)) at warm
    rw [z.decomp,real_inner_smul_right,←mul_assoc,Real.sigmoid_def,neg_neg,inv_eq_one_div,le_div_iff₀ (by positivity)] at warm
    rw [le_div_iff₀ tp]
    change θ*(1+Real.exp (B*z.l i*v))≤_ at warm
    nlinarith only [warm,tp]
  have log := Real.log_le_log (Real.exp_pos _) ep
  rw [Real.log_exp] at log
  apply (mul_le_mul_iff_right₀ (mul_pos bp (gp.trans_le (z.len i).1))).mp
  nlinarith only [log,ln,mul_le_mul_of_nonneg_right (z.len i).1 (mul_nonneg bp.le tn)]

lemma raw (z : Rows x g) (e : Fin 3≃ι) {s t : ℕ} (st : s≤t) (gp : 0<g) (_mp : 0<m)
    (tiny : θ≤z.l (e 1)*m) (quiet : ∀ j,s≤j → j<t → weight x B j (e 2)≤θ)
    (active : ∀ j,s≤j → j<t → m≤∑ i,weight x B j i) :
    mass z B s t (e 2)≤z.l (e 1)*(total x B t-total x B s) := by
  have bound := SeparableLogisticTrajectory.coeff_interval_le x B θ s t st (e 2) quiet
  have paid (j : ℕ) (jt : s+j≤t) : (j:ℝ)*m≤total x B (s+j)-total x B s := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,Nat.add_succ,total_succ]
      linarith only [ih (by omega),active (s+j) (by omega) (by omega)]
  have cost := paid (t-s) (by omega)
  rw [Nat.add_sub_of_le st] at cost
  have cl := mul_le_of_le_one_right (sub_nonneg.mpr (coeff_mono x B (e 2) st)) (z.len (e 2)).2
  change mass z B s t (e 2)≤_ at cl
  nlinarith only [bound,cl,mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg (t-s) (α:=ℝ)),
    mul_le_mul_of_nonneg_left cost (gp.le.trans (z.len (e 1)).1)]

lemma short (z : Rows x g) (e : Fin 3≃ι) {s t : ℕ} (st : s≤t) (gp : 0<g) (mp : 0<m)
    {p : ℝ} (pp : 0<p) (pitch : ⟪z.e (e 0),z.e (e 1)⟫= -p)
    (clean : ∀ i,0≤z.score B s i) (feas : 0≤z.score B t (e 1)) (tn : 0≤τ) (hit : z.score B t (e 2)≤τ)
    (low : 8*(∑ i,z.w i)*pairScore z e B s≤p*z.potential B s) (cut : 8*(∑ i,z.w i)*τ≤p*z.potential B s)
    (tiny : θ≤z.l (e 1)*m) (quiet : ∀ j,s≤j → j<t → weight x B j (e 2)≤θ)
    (active : ∀ j,s≤j → j<t → m≤∑ i,weight x B j i) :
    p*z.potential B s≤8*(∑ i,z.w i)*z.l (e 1)*(total x B t-total x B s) := by
  have gain := SeparableLogisticThermalReturnCharge.short_mass z e st gp.le pp pitch clean feas tn hit low cut
  have sh := SeparableLogisticPairMass.mass_total (B:=B) z gp.le st e
  have fr := raw z e st gp mp tiny quiet active
  have wp : 0≤∑ i,z.w i := Finset.sum_nonneg fun i _ => z.wn i
  nlinarith only [gain,mul_le_mul_of_nonneg_left (add_le_add sh fr) wp]

end LongTails.Proofs.SeparableLogisticThermalTerminal
