import LongTails.Proofs.SeparableLogisticThermalCut
import LongTails.Proofs.SeparableLogisticThermalMotion

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalRegion

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticThermalCut (cutoff)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B m : ℝ}

structure Segment (z : Rows x g) (e : Fin 3≃ι) (B m : ℝ) (s T : ℕ) : Prop where
  positive : 0<g
  temperature : 0<B
  floor : 0<m
  order : z.l (e 1)≤z.l (e 0)
  angle : 0<SeparableLogisticTriplePair.angle z e
  clean : ∀ j<T,∀ i,0≤z.score B (s+j) i
  active : ∀ j<T,m≤∑ i,weight x B (s+j) i
  cold : ∀ j<T,256*weight x B (s+j) (e 2)≤SeparableLogisticTriplePair.angle z e*(z.l (e 1)*m)

variable {z : Rows x g} {e : Fin 3≃ι} {s T : ℕ}

lemma restrict (S : Segment z e B m s T) {j k : ℕ} (room : j+k≤T) : Segment z e B m (s+j) k := by
  refine ⟨S.positive,S.temperature,S.floor,S.order,S.angle,?_,?_,?_⟩
  · intro h hh i;rw [Nat.add_assoc];exact S.clean (j+h) (by omega) i
  · intro h hh;rw [Nat.add_assoc];exact S.active (j+h) (by omega)
  · intro h hh;rw [Nat.add_assoc];exact S.cold (j+h) (by omega)

noncomputable def shift (z : Rows x g) (e : Fin 3≃ι) (B m : ℝ) :=
  cutoff B m (z.l (e 1)) (z.l (e 0))+cutoff B m (z.l (e 1)) (z.l (e 1))

lemma contacts (S : Segment z e B m s T)
    (long : 1+8/(m*B*(z.l (e 1))^2)<(T:ℝ)) (i : Fin 3) (hi : i≠2) :
    ∃ j,s≤j ∧ j<s+T ∧ z.score B j (e i)≤cutoff B m (z.l (e 1)) (z.l (e i)) := by
  have bp := S.positive.trans_le (z.len (e 1)).1
  apply SeparableLogisticThermalCut.both z e S.temperature S.positive.le S.floor bp ⟨S.order,le_rfl⟩
    s T S.clean S.active _ long i hi
  intro j hj
  have up : angle z e≤2 := by dsimp only [angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]
  nlinarith only [S.cold j hj,mul_le_mul_of_nonneg_right up (mul_pos bp S.floor).le,mul_pos bp S.floor]

lemma block (S : Segment z e B m s T) (long : 1+8/(m*B*(z.l (e 1))^2)<(T:ℝ)) :
    let μ := (T:ℝ)*(z.l (e 1)*m/2)
    let D := shift z e B m
    (1+angle z e/4)*(pairScore z e B s-D+μ)≤pairScore z e B (s+T)-D+μ ∧
      pairScore z e B (s+T)-pairScore z e B s≤2*angle z e*(z.used B (s+T)-z.used B s) := by
  intro μ D
  have bp := S.positive.trans_le (z.len (e 1)).1
  obtain ⟨mass,leak⟩ := SeparableLogisticThermalMotion.sums z e s T S.positive.le S.floor bp
    ⟨S.order,le_rfl⟩ S.active S.cold S.angle.le
  apply SeparableLogisticThermalStretch.physical z e B μ _ _ s (s+T) S.positive.le
    (mul_nonneg (Nat.cast_nonneg T) (by positivity [S.floor])) S.angle.le _ _ mass leak
  · obtain ⟨j,lo,up,hit⟩ := contacts S long 0 (by decide)
    exact ⟨j,lo,up.le,hit⟩
  · obtain ⟨j,lo,up,hit⟩ := contacts S long 1 (by decide)
    exact ⟨j,lo,up.le,hit⟩

lemma early (S : Segment z e B m s T) (cap : pairScore z e B (s+T)≤shift z e B m) :
    B*m*(z.l (e 1))^2*angle z e*T≤128*Real.exp 1 := by
  let a := z.l (e 0)
  let b := z.l (e 1)
  have bp : 0<b := S.positive.trans_le (z.len (e 1)).1
  have ap := bp.trans_le S.order
  let v (j : ℕ) := z.score B (s+j) (e 0)
  let w (j : ℕ) := z.score B (s+j) (e 1)
  apply SeparableLogisticThermalContact.duration bp S.order S.temperature S.angle S.floor v w
    (fun j hj => add_nonneg (S.clean j hj _) (S.clean j hj _))
  · intro j hj
    have gain := (SeparableLogisticThermalMotion.single z e (s+j) S.positive.le S.floor bp
      ⟨S.order,le_rfl⟩ (S.active j hj) (S.cold j hj) S.angle.le).2.2.1
    have eq (i : Fin 3) : weight x B (s+j) (e i)=Real.sigmoid (-(B*z.l (e i)*z.score B (s+j) (e i))) := by
      dsimp only [weight,Rows.score];rw [z.decomp (e i),real_inner_smul_right,mul_assoc]
    simpa only [eq,pairScore,v,w,Nat.add_assoc] using gain
  · have eq : B*shift z e B m=(Real.log (16/m)+Real.log (a/b))/a+Real.log (16/m)/b := by
      change B*(Real.log (16*a/(b*m))/(B*a)+Real.log (16*b/(b*m))/(B*b))=_
      have r : 16*a/(b*m)=(16/m)*(a/b) := by ring
      have r' : 16*b/(b*m)=16/m := by field_simp
      rw [r,r',Real.log_mul (by positivity [S.floor]) (div_pos ap bp).ne']
      field_simp [S.temperature.ne']
      rfl
    rw [←eq]
    exact mul_le_mul_of_nonneg_left cap S.temperature.le

end LongTails.Proofs.SeparableLogisticThermalRegion
