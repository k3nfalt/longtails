import LongTails.Proofs.BatchedOrderConfiguration
import LongTails.Proofs.BatchedOrderOptimization
import LongTails.Proofs.BatchedOrderSampleBudget
import LongTails.Proofs.BatchedOrderObservation

open OracleTemplate MeasureTheory ProbabilityTheory QueryPlan
open LongTails.Setups.BatchedOrderConvex
open LongTails.Algorithms.BatchedOrderSearch LongTails.Algorithms.BatchedOrderGrid
open LongTails.Algorithms.BatchedOrderTuning

namespace LongTails.Proofs.BatchedOrderGuarantee

open BatchedOrderConfiguration BatchedOrderObservation BatchedOrderStage BatchedOrderWindow

lemma continuous_loss {p : Params} (f : Point p → ℝ) (hL : 0 ≤ p.L)
    (hl : ∀ x y : Ball p, |f x.val-f y.val| ≤ p.L*dist x y) :
    Continuous (fun x : Ball p => f x.val) := by
  have h : LipschitzWith (⟨p.L,hL⟩ : NNReal) (fun x : Ball p => f x.val) :=
    LipschitzWith.of_dist_le_mul (fun x y => by
      change dist (f x.val) (f y.val) ≤ p.L*dist x y
      rw [Real.dist_eq]
      exact hl x y)
  exact h.continuous

lemma minimum {p : Params} (f : Point p → ℝ) (hc : Continuous (fun x : Ball p => f x.val)) :
    ∃ z : Ball p, IsMinOn f (Metric.closedBall 0 p.R) z.val := by
  have h : Nonempty (Ball p) := ⟨feasible p 0⟩
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set (Ball p))) Set.univ_nonempty hc.continuousOn
  exact ⟨z,isMinOn_iff.mpr (fun x hx => isMinOn_iff.mp hz ⟨x,hx⟩ (Set.mem_univ _))⟩

lemma actual_depth {p : Params} {s : ℕ} (c : Config p s) (hs : s ≤ directions p) (hk : c.k = precision p) :
    1*stages p*stages p+(((1*c.k)*s+1*s*s)+1)*stages p ≤ decisions p := by
  rw [hk]
  simp only [one_mul]
  calc
    _ ≤ stages p*stages p+((precision p*directions p+directions p*directions p)+1)*stages p := by gcongr
    _ = _ := by unfold decisions; ring

lemma action_error {p : Params} {s J n m : ℕ} [NeZero J]
    (c : Config p s) {γ K η : ℝ} (ht : Tuned J c γ)
    (htune : p.d*(2*p.L*c.h) ≤ J*(2*(γ/p.d)*c.h)*η)
    (f : Point p → ℝ) (hf : ConvexOn ℝ (Metric.closedBall 0 p.R) f)
    (hL : ∀ x y : Ball p, |f x.val-f y.val| ≤ p.L*dist x y)
    {Ξ : Type} [MeasurableSpace Ξ] (ν : ProbabilityMeasure Ξ) (loss : Ball p → Ξ → ℝ)
    (hl : Measurable (Function.uncurry loss))
    (hmean : ∀ x, Integrable (loss x) ν.toMeasure ∧ ∫ ξ, loss x ξ ∂ν.toMeasure = f x.val)
    (hLp : ∀ x y, eLpNorm (fun ξ => loss x ξ - loss y ξ - (f x.val-f y.val)) p.q ν.toMeasure ≤ ENNReal.ofReal (p.G*dist x y))
    (hq : 1 < p.q) (hK : 0 < K) (hGK : p.G ≤ K)
    (hn : 0 < n) (hm : 0 < m) (hb : 4096*K ≤ γ*(n:ℝ)^(1-p.q.toReal⁻¹))
    (hη : 0 ≤ η) (hr : (p.G = 0 ∧ n = 1 ∧ m = 1) ∨ Real.exp (-2*m*(min 1 (Real.sqrt n*γ/K)/64)^2) ≤ η) (w : Action p) :
    let π := (PMF.uniformOfFintype (Grid p.d J)).toMeasure
    let B := Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => ν.toMeasure
    (π.prod B).real {ω | ¬ Valid c γ f w (reply pair loss w ω)} ≤ η := by
  let π := (PMF.uniformOfFintype (Grid p.d J)).toMeasure
  let B := Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => ν.toMeasure
  cases w with
  | inl z =>
    let E := {j : Grid p.d J | ¬ Valid c γ f (.inl z) (j,false)}
    have hmp : MeasurePreserving Prod.fst (π.prod B) π := measurePreserving_fst
    exact (hmp.measureReal_preimage (Set.toFinite E).measurableSet.nullMeasurableSet).le.trans
      (good_window c ht.hd ht.hR ht.ρpos ht.ρR ht.hpos ht.window ht.γpos htune f hf hL z)
  | inr v =>
    obtain ⟨x,y⟩ := v
    let bit := fun (z : Fin m → Fin n → Ξ) => LongTails.Algorithms.BatchedOrderSampling.majority
      (fun i => BatchedOrderVote.bit (loss x) (loss y) (z i))
    let E := {z | ¬BatchedOrderVote.valid (f x.val) (f y.val) (γ*dist x y) (bit z)}
    have hbit : Measurable bit := (measurable_of_finite LongTails.Algorithms.BatchedOrderSampling.majority).comp
      (Measurable.of_eval fun i => (BatchedOrderVote.measurable_bit hl.of_uncurry_left hl.of_uncurry_left n).comp (measurable_pi_apply i))
    have hE : MeasurableSet E := hbit (Set.toFinite {b | ¬BatchedOrderVote.valid (f x.val) (f y.val) (γ*dist x y) b}).measurableSet
    have hmp : MeasurePreserving Prod.snd (π.prod B) B := measurePreserving_snd
    refine (hmp.measureReal_preimage hE.nullMeasurableSet).le.trans ?_
    rcases hr with ⟨hG,rfl,rfl⟩ | hr
    · have he := hLp x y
      rw [hG,zero_mul,ENNReal.ofReal_zero] at he
      exact (BatchedOrderVote.noiseless ν.toMeasure (loss x) (loss y)
        (mul_nonneg ht.γpos.le dist_nonneg) (zero_lt_one.trans hq).ne' (le_antisymm he bot_le)).le.trans hη
    have hbound := BatchedOrderVote.accurate ν.toMeasure (loss x) (loss y)
      hl.of_uncurry_left hl.of_uncurry_left (hmean x).1 (hmean y).1 (hmean x).2 (hmean y).2
      hq hK ht.γpos (dist_nonneg (x := x) (y := y)) (fun he => congrArg (fun z : Ball p => f z.val) (dist_eq_zero.mp he))
      ((hLp x y).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hGK dist_nonneg)))
      (by rw [dist_comm x y]; exact (hLp y x).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hGK dist_nonneg)))
      hn hm hb
    exact hbound.trans hr

noncomputable def sampleBudget (p : Params) :=
  decisions p * (if p.G = 0 then 1 else ⌈8192*scale p^exponent p*Real.log (2*decisions p/p.δ)⌉₊)

lemma solve (p : Params) (hp : regular p) (hsmall : p.ε < p.L*p.R)
    (hcap : 2^28*p.G*p.R ≤ p.ε*(p.B:ℝ)^(1-(p.r:ℝ))) :
    ∃ A : Algorithm (Query p) Reply (Ball p), ∀ f O, admissible p f O →
      spec.successful p f (fun seed : A.Seed × ((k : ℕ) → O.Seed k) =>
        execute O A (fun _ => sampleBudget p) seed.1 seed.2) (⟨A.law.toMeasure.prod O.law.toMeasure,inferInstance⟩) := by
  obtain ⟨s,c,hsp,hs,hk,ht,hgrid,hmesh,hcard,hcover⟩ := configuration p hp hsmall
  let : NeZero s := ⟨hsp.ne'⟩
  let : NeZero (gridSize p) := ⟨Nat.succ_ne_zero _⟩
  let : NeZero (stages p) := ⟨(stage_pos p).ne'⟩
  let γ := tolerance p
  let n := batchSize p
  let b := n-1
  let m := if p.G = 0 then 1 else repeats p
  have hcal := BatchedOrderSampleBudget.calibration p hp hcap (distortion_one p ht.hd) (decision_pos p)
  obtain ⟨hn,hnB,hb,hm,hr,hbm⟩ := hcal
  have hzero (hz : p.G = 0) : n = 1 := by
    have hB := hp.2.2.2.2.2.1
    simp [n,batchSize,scale,hz,min_eq_right (show 1 ≤ p.B from hB)]
  have hmpos : 0 < m := by dsimp [m]; split <;> first | decide | exact hm
  have hbn : 1+b = n := by dsimp [b,n]; omega
  let k := 1*stages p*stages p+(((1*c.k)*s+1*s*s)+1)*stages p
  let π := (PMF.uniformOfFintype (Grid p.d (gridSize p))).toMeasure
  let law : ProbabilityMeasure (ℕ → Grid p.d (gridSize p)) := ⟨Measure.infinitePi fun _ : ℕ => π,inferInstance⟩
  let A := LongTails.Algorithms.BatchedOrderSearch.algorithm (K := stages p) c b m law
  refine ⟨A,?_⟩
  intro f O hf
  obtain ⟨hconv,hL,Ξ,mΞ,ν,P,loss,hiid,hl,hmean,hLp,rfl⟩ := hf
  let O := orderOracle p P loss
  let out := fun seed : A.Seed × ((k : ℕ) → O.Seed k) => execute O A (fun _ => sampleBudget p) seed.1 seed.2
  let D := A.law.toMeasure.prod O.law.toMeasure
  have hcost : ((1+b)*m)*k ≤ sampleBudget p := by
    rw [hbn,Nat.mul_comm (n*m)]
    unfold sampleBudget
    apply Nat.mul_le_mul (actual_depth c hs hk)
    by_cases hz : p.G = 0
    · simp [m,hz,hzero hz]
    · simpa [m,hz] using hbm
  have hcert := BatchedOrderObservation.certified π ν P loss hl hiid (feasible p 0) pair (plan (K := stages p) c)
    b m (sampleBudget p) (hbn ▸ hnB) hcost (Valid c γ f)
    (fun w => action_error c ht hgrid f hconv hL ν loss hl hmean hLp hp.2.2.2.2.1
      (lt_of_lt_of_le (div_pos ht.γpos (by norm_num)) (le_max_right p.G (γ/4096))) (le_max_left _ _)
      (hbn ▸ hn) hmpos (hbn ▸ hb) (div_nonneg hp.2.2.2.2.2.2.2.1.le (by positivity))
      (by by_cases hz : p.G = 0
          · exact Or.inl ⟨hz,hbn.trans (hzero hz),by simp [m,hz]⟩
          · exact Or.inr (by simpa only [m,ite_eq_right hz,hbn] using hr)) w)
  obtain ⟨hout,hfail⟩ := hcert
  have hcf := continuous_loss f ht.hL.le hL
  obtain ⟨u,hu⟩ := minimum f hcf
  refine ⟨hout,u,hu,?_⟩
  let E := {seed | f (out seed).val-f u.val ≤ p.ε}
  have hE : MeasurableSet E := measurableSet_le ((hcf.measurable.comp hout).sub_const _) measurable_const
  have hbad : D.real Eᶜ ≤ k*risk p := by
    refine (measureReal_mono (μ := D) ?_).trans hfail
    intro seed hω hrun
    apply hω
    obtain ⟨x,hx,hclose⟩ := hcover u
    have hg := BatchedOrderOptimization.net_bound c γ ht f hconv hL (out seed) hrun hmesh
      (3*p.d*meshDepth p+1) rfl hcard x hx
    have hxgap := (abs_le.mp (lip hL (mem_closedBall_zero_iff.mpr (hmesh x hx)) u.property)).2
    have htγ := ht.noise
    have hκ := mul_le_mul_of_nonneg_right ht.κone (mul_nonneg ht.γpos.le p.R.coe_nonneg)
    change f (out seed).val-f u.val ≤ p.ε
    nlinarith only [hg,hxgap,hclose,htγ,hκ,ht.hε]
  have hδ := hp.2.2.2.2.2.2.2.1
  have hM' : (0 : ℝ) < decisions p := Nat.cast_pos.mpr (decision_pos p)
  have hh : k*risk p ≤ p.δ := by
    dsimp [risk]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have h := (Nat.cast_le.mpr (actual_depth c hs hk) : (k : ℝ) ≤ decisions p)
    nlinarith [mul_le_mul_of_nonneg_right h hδ.le,mul_nonneg hM'.le hδ.le]
  have heq := measureReal_compl (μ := D) hE
  rw [probReal_univ] at heq
  change 1-p.δ ≤ D.real E
  linarith

lemma origin_success (p : Params) (hp : regular p) (he : p.L*p.R ≤ p.ε) (f : Point p → ℝ)
    (O : Oracle (Query p) Reply) (hf : admissible p f O) :
    let A := origin p
    spec.successful p f (fun seed : A.Seed × ((k : ℕ) → O.Seed k) =>
      execute O A (fun _ => 0) seed.1 seed.2) (⟨A.law.toMeasure.prod O.law.toMeasure,inferInstance⟩) := by
  have hL := hp.2.2.1
  have hc := continuous_loss f hL.le hf.2.1
  obtain ⟨u,hu⟩ := minimum f hc
  have hz : (0 : Point p) ∈ Metric.closedBall 0 p.R := Metric.mem_closedBall_self p.R.coe_nonneg
  have hf0 : (feasible p 0).val = 0 := by simp [feasible,hz]
  have hgap := (abs_le.mp (lip hf.2.1 hz u.property)).2
  have hnor := mem_closedBall_zero_iff.mp u.property
  simp only [zero_sub,norm_neg] at hgap
  have hgood : f (feasible p 0).val-f u.val ≤ p.ε := by rw [hf0]; linarith [mul_le_mul_of_nonneg_left hnor hL.le]
  refine ⟨?_,u,hu,?_⟩
  · change Measurable (fun _ : (origin p).Seed × ((k : ℕ) → O.Seed k) => feasible p 0)
    exact measurable_const
  · change 1-p.δ ≤ ((origin p).law.toMeasure.prod O.law.toMeasure).real
      {seed : (origin p).Seed × ((k : ℕ) → O.Seed k) | f (feasible p 0).val-f u.val ≤ p.ε}
    simp only [hgood,Set.ofPred_true,probReal_univ]
    linarith [hp.2.2.2.2.2.2.2.1]

end LongTails.Proofs.BatchedOrderGuarantee
