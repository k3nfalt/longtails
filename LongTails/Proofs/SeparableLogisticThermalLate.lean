import LongTails.Proofs.SeparableLogisticThermalMacro
import LongTails.Proofs.SeparableLogisticThermalOne

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalLate

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalModel SeparableLogisticThermalRegion SeparableLogisticThermalMicro
open SeparableLogisticThermalLabels SeparableLogisticThermalLedger
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g} {s T : ℕ}

lemma duration (F : Model z y B m θ τ) (base : Fin 3≃ι) (f : Slice x y B m s T) :
    (T:ℝ)≤2^52*(y^64)^2*(1+Real.log (1+B/y^64)) := by
  let c:=y^64
  let K:=width g
  let n:=T/K
  let t (j : ℕ) := s+K*j
  let tag (j : ℕ) := label z B θ (t j) K
  let V (j : ℕ) := credit c B (total x B (t j))
  have y1 : 1≤y := by linarith only [F.large]
  have cp : 0<c := pow_pos (zero_lt_one.trans_le y1) 64
  have c1 : 1≤c := one_le_pow₀ y1
  have S := signs F
  have R := durations F base
  have kp : 0<K := R.1.trans_le R.2.2.1
  have upper : (K:ℝ)≤132*c := R.2.2.2
  have near : K*n≤T := Nat.mul_div_le T K
  have clock : Monotone t := fun i j le => Nat.add_le_add_left (Nat.mul_le_mul_left K le) s
  have p0 : 0<total x B s := (by dsimp only [SeparableLogisticThermalParameters.origin];positivity [S.2.2.1] :
    0<SeparableLogisticThermalParameters.origin B y).trans_le f.start
  have rise := (total_mono x B).comp clock
  have start (j : ℕ) : 0<total x B (t j) := p0.trans_le (total_mono x B (Nat.le_add_right s (K*j)))
  have Lp := Real.log_nonneg (by linarith only [div_nonneg S.2.2.1.le cp.le] : 1≤1+B/c)
  have mono : Monotone V := by
    intro i j ij
    dsimp only [V,credit]
    have d : total x B (t i)≤total x B (t j) := rise ij
    have l := Real.log_le_log (start i) d
    nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg c),
      mul_le_mul_of_nonneg_left d (mul_nonneg cp.le (by linarith only [Lp] : 0≤1+Real.log (1+B/c)))]
  have window {j k : ℕ} (range : j+k≤n) : Slice x y B m (t j) (K*k) :=
    slice f (a:=K*j) (k:=K*k) (by rw [←Nat.mul_add];exact (Nat.mul_le_mul_left K range).trans near)
  have single (j : ℕ) (jn : j<n) (none : tag j=Option.none) : (K:ℝ)≤V (j+1)-V j := by
    have f' := window (j:=j) (k:=1) jn
    rw [Nat.mul_one] at f'
    simpa only [V,t,Nat.mul_succ,←Nat.add_assoc] using SeparableLogisticThermalOne.cost F base f' none
  have complete (j k : ℕ) (i : ι) (kp' : 0<k) (kn : j+k<n)
      (run : SeparableLogisticTriplePartition.Run tag j k i) (next : tag (j+k)≠some i) :
      (K:ℝ)*((k:ℝ)+1)≤V (j+k+1)-V j := by
    have f' := window (j:=j) (k:=k+1) (by omega)
    rw [Nat.mul_succ] at f'
    have law (h : ℕ) (hj : h<k) : label z B θ (t j+K*h) K=some i := by
      simpa only [tag,t,Nat.mul_add,←Nat.add_assoc] using run h hj
    have last : label z B θ (t j+K*k) K≠some i := by
      simpa only [tag,t,Nat.mul_add,←Nat.add_assoc] using next
    have paid := SeparableLogisticThermalMacro.credit_run F base i f' kp' law last
    change ((K*k+K:ℕ):ℝ)≤credit c B (total x B (t j+(K*k+K)))-_ at paid
    have eq : t (j+k+1)=t j+(K*k+K) := by dsimp only [t];rw [Nat.mul_succ,Nat.mul_add];omega
    change _≤credit c B (total x B (t (j+k+1)))-credit c B (total x B (t j))
    rw [eq]
    push_cast at paid
    linarith only [paid]
  have suffix (j k : ℕ) (i : ι) (endAt : j+k=n) (run : SeparableLogisticTriplePartition.Run tag j k i) :
      (K:ℝ)*k≤2^36*c^2 := by
    have f' := window (j:=j) (k:=k) endAt.le
    obtain ⟨e,id,ord⟩ := lengths z base i
    have seg := SeparableLogisticThermalSwitch.block_segment F e ord f'.active (by
      intro r rk
      simpa only [tag,t,Nat.mul_add,←Nat.add_assoc,id] using run r rk)
    let P := total x B (t j)
    let Q := total x B (t j+(K*k))-P
    have cap : Q≤512*c := by dsimp only [Q,P,c];linarith only [f'.bound,start j]
    have price := (SeparableLogisticThermalRunPrice.rates F seg (Q:=Q) le_rfl cap).1
    change ((K*k:ℕ):ℝ)+(K:ℝ)≤2^36*c^2 at price
    push_cast at price
    linarith only [price,Nat.cast_nonneg K (α:=ℝ)]
  have price := SeparableLogisticThermalLedger.blocks tag V n K kp (by positivity : 0≤2^36*c^2) mono single complete suffix
  have cap := (total_mono x B (Nat.add_le_add_left near s)).trans f.bound
  have init : c^2/B≤total x B s := by
    have eq : c^2/B=SeparableLogisticThermalParameters.origin B y := by dsimp only [c,SeparableLogisticThermalParameters.origin];ring
    exact eq ▸ f.start
  have diff := telescoping cp S.2.2.1 p0 (total_mono x B (Nat.le_add_right s (K*n))) init cap
  change V n-credit c B (total x B s)≤_ at diff
  have zero : V 0=credit c B (total x B s) := by simp [V,t]
  rw [zero] at price
  have rem := Nat.mod_lt T kp
  have eq := Nat.mod_add_div T K
  have bound : T≤K*n+K := by dsimp only [n];omega
  have rt : (T:ℝ)≤(K:ℝ)*n+K := by exact_mod_cast bound
  change (T:ℝ)≤2^52*c^2*(1+Real.log (1+B/c))
  nlinarith only [rt,price,diff,upper,mul_le_mul_of_nonneg_right c1 cp.le,
    mul_nonneg (sq_nonneg c) Lp,sq_nonneg c]

end LongTails.Proofs.SeparableLogisticThermalLate
