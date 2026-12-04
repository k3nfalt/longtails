import LongTails.Proofs.SeparableLogisticThermalModel
import LongTails.Proofs.SeparableLogisticThermalCoverage

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalMicro

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticThermalModel SeparableLogisticThermalRegion SeparableLogisticThermalLabels
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma durations (F : Model z y B m θ τ) (e : Fin 3≃ι) :
    let b := z.l (e 1)
    0<width b ∧ 1+8/(m*B*b^2)<(width b:ℝ) ∧ width b≤width g ∧ (width g:ℝ)≤132*y^64 := by
  intro b
  obtain ⟨gp,gu,bp,_,_,cal,_,_⟩ := signs F
  have y0 : 0<y := by linarith only [F.large]
  have len := z.len (e 1)
  have small := SeparableLogisticThermalPure.resources (gp.trans_le len.1) len.2 bp cal
  have large := SeparableLogisticThermalPure.resources gp gu bp cal
  refine ⟨small.1,small.2.1,Nat.ceil_mono (add_le_add_right (div_le_div_of_nonneg_left (by norm_num)
    (sq_pos_of_pos gp) (pow_le_pow_left₀ gp.le len.1 2)) _),?_⟩
  have eq : g^2*y^64=1 := by rw [F.margin];field_simp
  nlinarith only [mul_le_mul_of_nonneg_right large.2.2.1 (pow_nonneg y0.le 64),congrArg (fun a : ℝ => a*(width g:ℝ)) eq]

lemma touches (F : Model z y B m θ τ) (S : Segment z e B m s T)
    (long : 1+8/(m*B*(z.l (e 1))^2)<(T:ℝ)) {i : Fin 3} (hi : i≠2) :
    ∃ t,s≤t ∧ t<s+T ∧ z.score B t (e i)≤τ := by
  have N := SeparableLogisticThermalParameters.noise F.large F.low
  rw [←F.margin,←F.activation,←F.quiet] at N
  have lo := mul_le_mul_of_nonneg_right (z.len (e 1)).1 S.floor.le
  have thin : θ≤z.l (e 1)*m/16 := by linarith only [N.2.1,lo]
  obtain ⟨j,hj,w⟩ := unique z e S long thin hi
  exact ⟨s+j,by omega,by omega,warm F w⟩

lemma tiny (F : Model z y B m θ τ) (b : ℝ) (len : g≤b) :
    θ≤b*m ∧ 2*θ≤(1/y^4)*(b*m) := by
  obtain ⟨gp,_,_,mp,_,_,_,_⟩ := signs F
  have y0 : 0<y := by linarith only [F.large]
  have N := SeparableLogisticThermalParameters.noise F.large F.low
  rw [←F.margin,←F.activation,←F.quiet] at N
  have lo := mul_le_mul_of_nonneg_right len mp.le
  exact ⟨by linarith only [N.2.1,lo,mul_pos gp mp],N.2.2.1.trans (mul_le_mul_of_nonneg_left lo (by positivity))⟩

lemma leak (F : Model z y B m θ τ) (S : Segment z e B m s T) {p : ℝ} (pl : 1/y^4≤p)
    (quiet : ∀ j<T,weight x B (s+j) (e 2)≤θ) :
    mass z B s (s+T) (e 2)≤p*(total x B (s+T)-total x B s) := by
  have tn := (signs F).2.2.2.2.2.2.1
  have one := (tiny F _ (z.len (e 1)).1).2
  have scale := mul_le_mul_of_nonneg_right pl (mul_pos (S.positive.trans_le (z.len (e 1)).1) S.floor).le
  have large := mul_le_of_le_one_left S.floor.le (z.len (e 1)).2
  have y0 : 0<y := by linarith only [F.large]
  have pp := (by positivity : 0<1/y^4).trans_le pl
  have sm : θ≤p*m := by nlinarith only [one,scale,tn,mul_le_mul_of_nonneg_left large pp.le]
  have paid (j : ℕ) (hj : j≤T) : (j:ℝ)*m≤total x B (s+j)-total x B s := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,Nat.add_succ,total_succ]
      linarith only [ih (by omega),S.active j (by omega)]
  have co := coeff_interval_le x B θ s (s+T) (by omega) (e 2) (by
    intro j lo hi
    have h := quiet (j-s) (by omega)
    rwa [Nat.add_sub_of_le lo] at h)
  rw [Nat.add_sub_cancel_left] at co
  have raw := mul_le_of_le_one_right (sub_nonneg.mpr (coeff_mono x B (e 2) (Nat.le_add_right s T))) (z.len (e 2)).2
  change mass z B s (s+T) (e 2)≤_ at raw
  nlinarith only [raw,co,mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg T (α:=ℝ)),mul_le_mul_of_nonneg_left (paid T le_rfl) pp.le]

end LongTails.Proofs.SeparableLogisticThermalMicro
