import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic
namespace LogisticRenewal.Period.Empirical
noncomputable section
variable {ι:Type*} [Fintype ι]
def copies (B a:ℝ):ℕ:=⌈2*a/B⌉₊
def odds (B a:ℝ):ℝ:=Real.log (B*copies B a/a-1)
lemma ratio {B a:ℝ} (bp:0<B) (ap:0<a):
    2≤B*copies B a/a ∧ B*copies B a/a≤2+B/a:=by
  have lo:2*a/B≤copies B a:=Nat.le_ceil _
  have hi:(copies B a:ℝ)≤2*a/B+1:= (Nat.ceil_lt_add_one (by positivity)).le
  constructor
  · apply (le_div_iff₀ ap).mpr;linarith only [(div_le_iff₀ bp).mp lo]
  · apply (div_le_iff₀ ap).mpr
    rw [add_mul,div_mul_cancel₀ _ ap.ne']
    nlinarith only [(le_div_iff₀ bp).mp (show (copies B a:ℝ)-1≤(2*a)/B by linarith)]
lemma response {B a:ℝ} (bp:0<B) (ap:0<a):B*copies B a*Real.sigmoid (-(odds B a))=a:=by
  have x:1≤B*copies B a/a-1:=by linarith only [(ratio bp ap).1]
  rw [Real.sigmoid,neg_neg,odds,Real.exp_log (by linarith)]
  have pp:(copies B a:ℝ)≠0:=by intro eq;rw [eq,mul_zero,zero_div] at x;linarith
  field_simp [ap.ne',bp.ne',pp];ring
lemma bounds {B a:ℝ} (bp:0<B) (one:1≤a):0≤odds B a ∧ odds B a≤Real.log (1+B):=by
  have ap:0<a:=by linarith
  obtain ⟨low,high⟩:=ratio bp ap
  have x:1≤B*copies B a/a-1:=by linarith
  exact ⟨Real.log_nonneg x,Real.log_le_log (by linarith) (by linarith only [high,div_le_self bp.le one])⟩
lemma count (a:ι→ℝ) {B:ℝ} (bp:0<B) (ap:∀i,0≤a i):
    (∑i,(copies B (a i):ℝ))≤Fintype.card ι+2*(∑i,a i)/B:=by
  calc
    _ ≤ ∑i:ι,(2*a i/B+1) := Finset.sum_le_sum fun i _=>(Nat.ceil_lt_add_one (div_nonneg (by linarith only [ap i]) bp.le)).le
    _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum];simp;ring
end
end LogisticRenewal.Period.Empirical
