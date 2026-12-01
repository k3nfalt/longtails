import LongTails.Proofs.CorruptedSharpFacets
import LongTails.Proofs.CorruptedSharpTranscript

open OracleTemplate MeasureTheory
open LongTails.Setups.CorruptedSharpConvex LongTails.Proofs.CorruptedSharpFacets
open LongTails.Proofs.CorruptedSharpTranscript
open LongTails.Setups.CorruptedFirstOrderNonconvex (Reachable)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptedSharpMask

noncomputable section

variable (p : Params) {m : ℕ} (π : Fin m ↪ Fin p.d)

def label (x : Space p.d) := active π p.D none (x-p.x0)

def visits (i : Fin m) (h : Hist p.d) :=
  (h.map (fun a => label p π a.1.2)).count (some (some i))

def loss (i : Fin m) (x : Space p.d) := p.L * value π p.D (some i) (x-p.x0)

def baseline (x : Space p.d) := p.L • normal π none (label p π x)

def truthful (i : Fin m) (x : Space p.d) :=
  p.L • normal π (some i) (active π p.D (some i) (x-p.x0))

def oracle (i : Fin m) : Oracle (Space p.d) (Space p.d) where
  answer h q _ := if label p π q.2 = some (some i) ∧ p.k ≤ visits p π i h then truthful p π i q.2
    else baseline p π q.2

lemma scaled_support (hG : 0 ≤ p.L) {i : Fin m} {x v : Space p.d}
    (hs : Supports (value π p.D (some i)) (x-p.x0) v) :
    Supports (loss p π i) x (p.L • v) := by
  intro y
  have hh := hs (y-p.x0)
  rw [sub_sub_sub_cancel_right] at hh
  simpa only [loss, real_inner_smul_left, mul_add] using mul_le_mul_of_nonneg_left hh hG

lemma truthful_support (hG : 0 ≤ p.L) (i : Fin m) (x : Space p.d) :
    Supports (loss p π i) x (truthful p π i x) :=
  scaled_support p π hG (support_active π p.D (some i) (x-p.x0) _ rfl)

lemma baseline_support (hG : 0 ≤ p.L) {i : Fin m} {x : Space p.d}
    (h : label p π x ≠ some (some i)) : Supports (loss p π i) x (baseline p π x) :=
  scaled_support p π hG (safe_reply π p.D i (x-p.x0) h)

lemma visits_append (i : Fin m) (h : Hist p.d) (q v : Space p.d) :
    visits p π i (h ++ [((0,q),v)]) = visits p π i h + if label p π q = some (some i) then 1 else 0 := by
  by_cases he : label p π q = some (some i) <;> simp [visits, he]

lemma fault_limit (hG : 0 ≤ p.L) (i : Fin m) (h : Hist p.d) (hr : Reachable (oracle p π i) h) :
    faults (loss p π i) h ≤ visits p π i h ∧ faults (loss p π i) h ≤ p.k := by
  classical
  induction hr with
  | nil => simp [faults,visits]
  | @snoc hist hr q s ih =>
    rcases q with ⟨j,x⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    rw [faults_append,visits_append]
    by_cases hi : label p π x = some (some i)
    · by_cases hk : p.k ≤ visits p π i hist
      · simpa [oracle,hi,hk,charge,truthful_support p π hG] using
          (show faults (loss p π i) hist ≤ visits p π i hist + 1 ∧ _ from ⟨by omega,ih.2⟩)
      · simp [oracle,hi,hk,charge]
        split <;> omega
    · simpa [oracle,hi,charge,baseline_support p π hG hi] using ih

lemma zero_target (i : Fin m) :
    loss p π i (p.x0+p.D • axis π i) = 0 := by simp [loss,target_zero]

lemma loss_nonneg (hG : 0 ≤ p.L) (i : Fin m) (x : Space p.d) : 0 ≤ loss p π i x :=
  mul_nonneg hG (value_nonneg π p.D _ _)

lemma admissible (hm : 0 < m) (hD : 0 ≤ p.D) (hμ : 0 ≤ p.μ) (hG : 0 ≤ p.L)
    (hcond : 3*(m:ℝ)*p.μ ≤ p.L) (i : Fin m) : spec.admissible p (loss p π i) (oracle p π i) := by
  obtain ⟨_,hl⟩ := regular π hm p.D (some i)
  have hconv := SharpChainLowerBound.convexOn_of_subgradient _ (truthful p π i) (truthful_support p π hG i)
  refine ⟨hconv,?_,⟨p.x0+p.D • axis π i,?_,?_⟩,?_,fun h hr => (fault_limit p π hG i h hr).2⟩
  · intro x y
    rw [loss,loss,← mul_sub, abs_mul,abs_of_nonneg hG]
    have h := hl (x-p.x0) (y-p.x0)
    rw [sub_sub_sub_cancel_right] at h
    exact mul_le_mul_of_nonneg_left h hG
  · exact isMinOn_univ_iff.mpr fun y => (zero_target p π i).trans_le (loss_nonneg p π hG i y)
  · rw [show p.x0-(p.x0+p.D • axis π i) = -(p.D • axis π i) by abel, norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hD,axis_norm,mul_one]
  · intro x
    let t := value π p.D (some i) (x-p.x0)
    let z := repair π (x-p.x0) i t + p.x0
    have hz : loss p π i z = 0 := by simp [loss,z,t,repair_zero π p.D i hm]
    refine ⟨z,isMinOn_univ_iff.mpr (fun y => hz.trans_le (loss_nonneg p π hG i y)),?_⟩
    have he : x-z = (x-p.x0)-repair π (x-p.x0) i t := by dsimp [z]; abel
    rw [hz,sub_zero,he]
    have ht := value_nonneg π p.D (some i) (x-p.x0)
    have hd := repair_distance π (x-p.x0) i ht
    change p.μ*‖(x-p.x0)-repair π (x-p.x0) i t‖ ≤ p.L*t
    change ‖(x-p.x0)-repair π (x-p.x0) i t‖ ≤ 3*m*t at hd
    nlinarith only [mul_le_mul_of_nonneg_left hd hμ,mul_le_mul_of_nonneg_right hcond ht]

end

end LongTails.Proofs.CorruptedSharpMask
