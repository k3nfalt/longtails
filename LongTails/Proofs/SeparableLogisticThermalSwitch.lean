import LongTails.Proofs.SeparableLogisticThermalMicro

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalSwitch

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalModel SeparableLogisticThermalRegion SeparableLogisticThermalLabels
open SeparableLogisticThermalMicro
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g} {s k : ℕ}

lemma block_segment (F : Model z y B m θ τ) (e : Fin 3≃ι) (ord : z.l (e 1)≤z.l (e 0))
    (active : ∀ j<width g*k,m≤∑ i,weight x B (s+j) i)
    (run : ∀ j<k,label z B θ (s+width g*j) (width g)=some (e 2)) :
    Segment z e B m s (width g*k) := by
  obtain ⟨gp,_,Bp,mp,_,_,_,_⟩ := signs F
  have A := SeparableLogisticThermalModel.angle F e
  have d := durations F e
  exact extract z e gp Bp mp ord A.1 A.2.2 s (width g) k (d.1.trans_le d.2.2.1) active run

lemma changed (F : Model z y B m θ τ) (base : Fin 3≃ι) {s : ℕ} {i : ι}
    (clean : SeparableLogisticThermalLabels.clean z B s (width g))
    (active : ∀ j<width g,m≤∑ i,weight x B (s+j) i)
    (other : label z B θ s (width g)≠some i) : seen x B θ s (width g) i := by
  cases eq : label z B θ s (width g) with
  | none => exact ((no_label z eq).resolve_left (not_not.mpr clean)) i
  | some r =>
    obtain ⟨e,id,ord⟩ := lengths z base r
    have one := block_segment (s:=s) (k:=1) F e ord (by simpa only [Nat.mul_one] using active) (by
      intro j hj;have hj0 : j=0 := by omega
      rw [hj0,Nat.mul_zero,Nat.add_zero,id];exact eq)
    rw [Nat.mul_one] at one
    obtain ⟨a,rfl⟩ := e.surjective i
    have ne : a≠2 := by rintro rfl;exact other (id ▸ eq)
    have dur := durations F e
    have long := dur.2.1.trans_le (Nat.cast_le.mpr dur.2.2.1)
    have thin := SeparableLogisticThermalParameters.noise F.large F.low
    rw [←F.margin,←F.activation,←F.quiet] at thin
    exact unique z e one long (thin.2.1.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (z.len _).1 one.floor.le) (by norm_num))) ne

lemma spent (F : Model z y B m θ τ) {s K : ℕ} (dirty : ¬SeparableLogisticThermalLabels.clean z B s K) :
    1/2≤total x B (s+K)-total x B s := by
  unfold SeparableLogisticThermalLabels.clean at dirty
  push Not at dirty
  obtain ⟨j,jk,i,negative⟩ := dirty
  have H := signs F
  have neg : ⟪point x B (s+j),x i⟫<0 := by
    rw [z.decomp,real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (H.1.trans_le (z.len i).1) negative
  have level : 1/2≤weight x B (s+j) i := by
    simpa only [weight,Real.sigmoid_zero,one_div] using
      Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos H.2.2.1.le neg.le))
  have w := Finset.single_le_sum (f:=weight x B (s+j)) (fun i _ => Real.sigmoid_nonneg _) (Finset.mem_univ i)
  have raw := total_succ x B (s+j)
  linarith only [level,w,raw,total_mono x B (Nat.le_add_right s j),total_mono x B (show s+j+1≤s+K by omega)]

lemma run_absent (F : Model z y B m θ τ) (e : Fin 3≃ι)
    (run : ∀ j<k,label z B θ (s+width g*j) (width g)=some (e 2)) :
    ∀ h,s≤h → h<s+width g*k → weight x B h (e 2)≤θ := by
  let K := width g
  have d := durations F e
  have kp : 0<K := d.1.trans_le d.2.2.1
  intro h lo hi
  let j := (h-s)/K
  have jk : j<k := (Nat.div_lt_iff_lt_mul kp).mpr (by
    have lim : h-s<K*k := by change h<s+K*k at hi;omega
    rwa [Nat.mul_comm])
  have absent := (some_label z (run j jk)).2
  have eq : s+K*j+(h-s)%K=h := by have u:=Nat.mod_add_div (h-s) K;dsimp only [j];omega
  by_contra! hot
  exact absent ⟨(h-s)%K,Nat.mod_lt _ kp,by change θ≤weight x B (s+K*j+(h-s)%K) (e 2);rw [eq];exact hot.le⟩

end LongTails.Proofs.SeparableLogisticThermalSwitch
