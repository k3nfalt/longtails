import LongTails.Proofs.SeparableLogisticThermalComplete
import LongTails.Proofs.SeparableLogisticThermalRunPrice

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalMacro

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTrajectory
open SeparableLogisticThermalModel SeparableLogisticThermalRegion SeparableLogisticThermalMicro
open SeparableLogisticThermalLabels SeparableLogisticThermalExcursion SeparableLogisticThermalLedger
open SeparableLogisticThermalPure (width)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g y B m θ τ : ℝ} {z : Rows x g} {s k : ℕ}

lemma returning (F : Model z y B m θ τ) (base : Fin 3≃ι) (e : Fin 3≃ι) (ord : z.l (e 1)≤z.l (e 0))
    (f : Slice x y B m s (width g*k+width g)) (kp : 0<k)
    (run : ∀ j<k,label z B θ (s+width g*j) (width g)=some (e 2))
    (next : label z B θ (s+width g*k) (width g)≠some (e 2))
    (clean : clean z B (s+width g*k) (width g)) : Return z e y B m θ τ s (width g*k) := by
  have segment := SeparableLogisticThermalSwitch.block_segment F e ord
    (fun j (hj : j<(width g)*k) => f.active j (by omega)) run
  have after := SeparableLogisticThermalSwitch.changed F base clean (by
    intro i hi;rw [Nat.add_assoc];exact f.active ((width g)*k+i) (by omega)) next
  obtain ⟨a,ak,warmHit,quiet⟩ := SeparableLogisticThermalTerminal.first after
  have whole : (width g)≤(width g)*k := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (width g) kp
  refine ⟨f,segment,whole,s+(width g)*k+a,by omega,by omega,warm F warmHit,clean a ak,?_⟩
  intro j sj hi
  by_cases under : j<s+(width g)*k
  · exact SeparableLogisticThermalSwitch.run_absent F e run _ sj under
  have lim := quiet (j-(s+(width g)*k)) (by omega)
  rw [Nat.add_sub_of_le (not_lt.mp under)] at lim
  exact lim.le

lemma credit_run (F : Model z y B m θ τ) (base : Fin 3≃ι) (i : ι)
    (f : Slice x y B m s (width g*k+width g)) (kp : 0<k)
    (run : ∀ j<k,label z B θ (s+width g*j) (width g)=some i)
    (next : label z B θ (s+width g*k) (width g)≠some i) :
    let K := width g
    let q := total x B
    (K*k+K:ℕ)≤credit (y^64) B (q (s+(K*k+K)))-credit (y^64) B (q s) := by
  intro K q
  change Slice x y B m s (K*k+K) at f
  let P := q s
  let Q := q (s+(K*k+K))-P
  obtain ⟨e,id,ord⟩ := lengths z base i
  have word : ∀ j<k,label z B θ (s+K*j) K=some (e 2) := by simpa only [id] using run
  have seg := SeparableLogisticThermalSwitch.block_segment F e ord (fun j (hj : j<K*k) => f.active j (by omega)) word
  have yp : 0<y := by linarith only [F.large]
  have Pp : 0<P := (by dsimp only [SeparableLogisticThermalParameters.origin];positivity [seg.temperature] :
    0<SeparableLogisticThermalParameters.origin B y).trans_le f.start
  have Qn : 0≤Q := sub_nonneg.mpr (total_mono x B (Nat.le_add_right s (K*k+K)))
  have small : total x B (s+K*k)-total x B s≤Q := sub_le_sub_right (total_mono x B (by omega : s+K*k≤s+(K*k+K))) _
  have cap : Q≤512*y^64 := by dsimp only [Q]; linarith only [f.bound,Pp]
  have price := SeparableLogisticThermalRunPrice.rates F seg small cap
  have hook := log_part (c:=y^64) (pow_pos yp 64) seg.temperature.le Pp Qn
  have endEq : P+Q=q (s+(K*k+K)) := by dsimp only [Q];ring
  rw [endEq] at hook
  by_cases cl : clean z B (s+K*k) K
  · have h := returning F base e ord f kp word (by simpa only [id] using next) cl
    have raw := SeparableLogisticThermalComplete.charge F h
    change P*((K*k+K:ℕ):ℝ)≤2^35*(y^64)^2*Q at raw
    have time : ((K*k+K:ℕ):ℝ)≤2^37*(y^64)^2*Real.log ((P+Q)/P) := by
      have res := SeparableLogisticThermalAngle.logarithmic_charge Pp Qn
        (by positivity : 0≤2^36*(y^64)^2) (t:=((K*k+K:ℕ):ℝ)) (by
          intro _
          rw [mul_div_assoc',le_div_iff₀ Pp]
          nlinarith only [raw,mul_nonneg (sq_nonneg (y^64)) Qn]) (by
          intro _
          rw [Nat.cast_add]
          nlinarith only [price.1,sq_nonneg (y^64)])
      have l := Real.log_nonneg (by rw [one_le_div Pp];linarith only [Qn] : 1≤(P+Q)/P)
      nlinarith only [res,mul_nonneg (sq_nonneg (y^64)) l]
    have l := Real.log_nonneg (by rw [one_le_div Pp];linarith only [Qn] : 1≤(P+Q)/P)
    rw [←endEq] at hook
    change ((K*k+K:ℕ):ℝ)≤credit (y^64) B (q (s+(K*k+K)))-credit (y^64) B P
    rw [←endEq]
    nlinarith only [time,hook.1,mul_nonneg (sq_nonneg (y^64)) l]
  · have dirty := SeparableLogisticThermalSwitch.spent F cl
    have grow := total_mono x B (Nat.le_add_right s (K*k))
    have paid : 1/2≤Q := by
      change 1/2≤q (s+K*k+K)-q (s+K*k) at dirty
      dsimp only [Q,P];rw [←Nat.add_assoc];linarith only [dirty,grow]
    rw [Nat.cast_add]
    exact (price.2 paid).trans hook.2

end LongTails.Proofs.SeparableLogisticThermalMacro
