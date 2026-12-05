import LongTails.Proofs.SeparableLogisticThermalParameters
import LongTails.Proofs.SeparableLogisticThermalTerminal

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalModel

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalRegion SeparableLogisticThermalParameters SeparableLogisticThermalLabels
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g}

structure Model (z : Rows x g) (y B m θ τ : ℝ) : Prop where
  large : 32≤y
  low : y^64≤B
  high : B≤(y^64)^3
  margin : g=1/y^32
  activation : m=1/(16*B)
  quiet : θ=threshold B y
  limit : τ=level B y
  separator : ∃ u : E,‖u‖=1 ∧ ∀ i,g≤⟪u,x i⟫
  dual : ∀ t,total x B t≤z.potential B t

structure Slice (x : ι→E) (y B m : ℝ) (s T : ℕ) : Prop where
  start : origin B y≤total x B s
  bound : total x B (s+T)≤512*y^64
  active : ∀ j<T,m≤∑ i,weight x B (s+j) i

lemma slice {s T a k : ℕ} (f : Slice x y B m s T) (room : a+k≤T) : Slice x y B m (s+a) k :=
  ⟨f.start.trans (total_mono x B (by omega)),(total_mono x B (by omega)).trans f.bound,
    fun j hj => by rw [Nat.add_assoc];exact f.active (a+j) (by omega)⟩

variable (F : Model z y B m θ τ)

include F in
lemma signs : 0<g ∧ g≤1 ∧ 0<B ∧ 0<m ∧ m≤1 ∧ m*B=1/16 ∧ 0<θ ∧ 0≤τ := by
  have yp : 0<y := by linarith only [F.large]
  have y1 : 1≤y := by linarith only [F.large]
  have bp := (pow_pos yp 64).trans_le F.low
  have N := noise F.large F.low
  rw [←F.margin,←F.activation,←F.quiet] at N
  obtain ⟨tp,tn,_,_⟩ := bounds F.large F.low F.high
  refine ⟨by rw [F.margin];positivity,by rw [F.margin];exact (div_le_one (by positivity)).mpr (one_le_pow₀ y1),
    bp,N.2.2.2.1,N.2.2.2.2.1,by rw [F.activation];field_simp,by rwa [F.quiet],by rwa [F.limit]⟩

include F in
lemma angle (e : Fin 3≃ι) :
    0<SeparableLogisticTriplePair.angle z e ∧ 1≤2*y^64*(SeparableLogisticTriplePair.angle z e*(z.l (e 1))^2) ∧
    256*θ≤SeparableLogisticTriplePair.angle z e*(z.l (e 1)*m) := by
  obtain ⟨u,unit,sep⟩ := F.separator
  have gp := (signs F).1
  have bp := gp.trans_le (z.len (e 1)).1
  have y0 : 0<y := by linarith only [F.large]
  have norm (i : ι) : g≤⟪u,z.e i⟫ := by
    have s := sep i
    rw [z.decomp i,real_inner_smul_right] at s
    have sn := nonneg_of_mul_nonneg_right (gp.le.trans s) (gp.trans_le (z.len i).1)
    exact s.trans (mul_le_of_le_one_left sn (z.len i).2)
  have small := (pair_angle z e u unit gp.le norm).1
  have big := SeparableLogisticThermalAngle.length_angle z e u unit gp sep
  have eq : y^64*g^2=1 := by rw [F.margin];field_simp
  have N := noise F.large F.low
  rw [←F.margin,←F.activation,←F.quiet] at N
  have mp := (signs F).2.2.2.1
  refine ⟨(by positivity : 0<2*g^2).trans_le small,?_,N.1.trans ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left big (pow_nonneg y0.le 64),eq]
  · exact mul_le_mul small (mul_le_mul_of_nonneg_right (z.len _).1 mp.le) (mul_nonneg gp.le mp.le)
      ((by positivity : 0≤2*g^2).trans small)

include F in
lemma weights : 0≤(∑ i,z.w i) ∧ (∑ i,z.w i)≤y^64 := by
  have y0 : 0<y := by linarith only [F.large]
  have eq : 1/g^2=y^64 := by rw [F.margin];field_simp
  exact ⟨Finset.sum_nonneg fun i _ => z.wn i,z.ws.trans_eq eq⟩

include F in
lemma light {s T : ℕ} (f : Slice x y B m s T) :
    64*(∑ i,z.w i)*τ≤total x B s/y^4 := by
  have S := signs F
  have W := weights F
  have p := (bounds F.large F.low F.high).2.2.2
  rw [←F.limit] at p
  have y0 : 0<y := by linarith only [F.large]
  have tn := S.2.2.2.2.2.2.2
  exact (show 64*(∑ i,z.w i)*τ≤64*y^64*τ by nlinarith only [mul_le_mul_of_nonneg_right W.2 tn]).trans
    (p.trans (div_le_div_of_nonneg_right f.start (pow_nonneg y0.le 4)))

include F in
lemma warm {j : ℕ} {i : ι} (hit : θ≤weight x B j i) : z.score B j i≤τ := by
  obtain ⟨gp,_,bp,_,_,_,tp,tn⟩ := signs F
  have l := (bounds F.large F.low F.high).2.2.1
  rw [←F.quiet,←F.limit,←F.margin] at l
  exact SeparableLogisticThermalTerminal.score z gp bp tp j i hit l tn

end LongTails.Proofs.SeparableLogisticThermalModel
