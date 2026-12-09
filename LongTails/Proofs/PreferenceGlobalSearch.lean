import LongTails.Proofs.PreferenceLocalSearch
import LongTails.Proofs.PreferenceLocalization
import LongTails.Proofs.AdaptiveIID

open MeasureTheory OracleTemplate Set Metric
open LongTails.Setups.StronglyConvexDueling (Point Ball score)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Proofs.PreferenceSampling LongTails.Proofs.PreferenceLocalization LongTails.Proofs.PreferenceLocalObjective
open LongTails.Proofs.PreferenceLocalSearch

namespace LongTails.Proofs.PreferenceGlobalSearch

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {p : Params} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {g : Pair p.d → Ω → Bool}

noncomputable def runModel (hg : Measurable (Function.uncurry g)) (ρ G ε δ : ℝ) :
    Model ν g (atCenter (localSearch p G ε δ) ρ) :=
  centeredModel ν _ ρ (localModel (ν := (Measure.dirac (center p.d)).prod ν) (marked_measurable hg ρ) G ε δ)

lemma cell_objective {f : Point p.d → ℝ} (hG : LipschitzWith p.G f) (hf : ConvexOn ℝ (Ball p.d) f)
    (x : Ball p.d) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hwin : 2*(ρ*p.G) ≤ p.r) :
    Objective p ⟨ρ*p.G,mul_nonneg hρ.le p.G.coe_nonneg⟩ (fun u => f ((1-ρ) • x.val+ρ • u)) := by
  let T := fun u : Point p.d => (1-ρ) • x.val+ρ • u
  have hT (u : Ball p.d) : T u.val ∈ Ball p.d := DuelingReferenceDrift.convex_ball x.property u.property hρ.le hρ'
  refine ⟨LipschitzWith.of_dist_le_mul (fun u v => ?_),⟨convex_closedBall _ _,?_⟩,hwin⟩
  · have h := hG.dist_le_mul (T u) (T v)
    simp only [T,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos hρ] at h
    exact h.trans_eq (by change p.G * (ρ*dist u v) = (ρ*p.G)*dist u v; ring)
  · intro u hu v hv a b ha hb hab
    have H := hf.2 (hT ⟨u,hu⟩) (hT ⟨v,hv⟩) ha hb hab
    have he : T (a • u+b • v) = a • T u+b • T v := by rw [show b=1-a by linarith only [hab]]; dsimp [T]; module
    change f (T (a • u+b • v)) ≤ _
    rw [he]; exact H

lemma cell_error {f : Point p.d → ℝ} (hf : ConvexOn ℝ (Ball p.d) f)
    (x xstar zstar y : Ball p.d) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hm : IsMinOn (fun u => f ((1-ρ) • x.val+ρ • u)) (Ball p.d) zstar.val)
    (hy : (1-ρ)*(f x-f xstar)+ε < f (localPoint ρ x y)-f xstar) :
    ε < f ((1-ρ) • x.val+ρ • y.val)-f ((1-ρ) • x.val+ρ • zstar.val) := by
  rw [localPoint_value hρ hρ'] at hy
  have h₁ := hm xstar.property
  have h₂ := hf.2 x.property xstar.property (sub_nonneg.mpr hρ') hρ (sub_add_cancel 1 ρ)
  change f ((1-ρ) • x.val+ρ • xstar.val) ≤ (1-ρ)*f x+ρ*f xstar at h₂
  change f ((1-ρ) • x.val+ρ • zstar.val) ≤ f ((1-ρ) • x.val+ρ • xstar.val) at h₁
  linarith only [hy,h₁,h₂]

lemma center_transfer (ρ : ℝ) (A : Block (Pair p.d) Unit (Ball p.d))
    (M : Model ((Measure.dirac (center p.d)).prod ν) (marked g ρ) A)
    (x : Ball p.d) (N : Model ν (fun q ω => marked g ρ q (x,ω)) A)
    (S T : Set (Ball p.d)) (hS : MeasurableSet S) (hT : ∀ y, localPoint ρ x y ∈ S → y ∈ T)
    {δ : ℝ} (h : (N.law : Measure N.Draw).real {z | N.val () z ∈ T} ≤ δ) :
    let H := centeredModel ν A ρ M
    (H.law : Measure H.Draw).real {z | H.val x z ∈ S} ≤ δ := by
  intro H
  exact (centered_probability ν A ρ M x N S hS).le.trans ((measureReal_mono (fun z hz => hT (N.val () z) hz)).trans h)

lemma contraction {f : Point p.d → ℝ} (hG : LipschitzWith p.G f) (hf : ConvexOn ℝ (Ball p.d) f)
    {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hg : Measurable (Function.uncurry g))
    (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val))
    (hk : 0 < p.k) (hc : 0 < p.c) (hC : p.c ≤ p.C) (hr : 0 ≤ p.r)
    {ρ ε δ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hwin : 2*(ρ*p.G) ≤ p.r)
    (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ ≤ 1) (xstar x : Ball p.d) :
    let H := runModel (ν := ν) hg ρ (ρ*p.G) ε δ
    (H.law : Measure H.Draw).real {z | (1-ρ)*(f x-f xstar)+ε < f (H.val x z)-f xstar} ≤ δ := by
  intro H
  let T := fun u : Point p.d => (1-ρ) • x.val+ρ • u
  let F := f ∘ T
  let G : NNReal := ⟨ρ*p.G,mul_nonneg hρ.le p.G.coe_nonneg⟩
  have he (u : Ball p.d) : (localPoint ρ x u : Point p.d) = T u.val := localPoint_value hρ.le hρ' x u
  have hF : Objective p G F := cell_objective hG hf x hρ hρ' hwin
  let gx := fun q ω => marked g ρ q (x,ω)
  let lift := fun z : Pair p.d × Ω => (z.1,(x,z.2))
  have hlift : Measurable lift := measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hgm : Measurable (Function.uncurry gx) := by
    change Measurable (Function.uncurry (marked g ρ) ∘ lift)
    exact (marked_measurable hg ρ).comp hlift
  have hmean' (q : Pair p.d) : (∫ z, score (gx q z) ∂ν) = ψ (F q.1.val-F q.2.val) := by
    change (∫ z, score (g (localPoint ρ x q.1,localPoint ρ x q.2) z) ∂ν) =
      ψ (f (T q.1.val)-f (T q.2.val))
    rw [← he q.1,← he q.2]
    exact hmean (localPoint ρ x q.1,localPoint ρ x q.2)
  obtain ⟨zstar,_,hmin,_⟩ := minmax hF
  have hlocal := local_success hψ hF hgm hmean' hk hc hC hr zstar hmin hε hδ hδ'
  let N := localModel (ν := ν) hgm (ρ*p.G) ε δ
  let S := {u : Ball p.d | (1-ρ)*(f x-f xstar)+ε < f u-f xstar}
  have hS : MeasurableSet S := measurableSet_lt measurable_const ((hG.continuous.measurable.comp measurable_subtype_coe).sub_const _)
  let B := {u : Ball p.d | ε < F u.val-F zstar.val}
  have hB (y : Ball p.d) (hy : localPoint ρ x y ∈ S) : y ∈ B :=
    cell_error hf x xstar zstar y hρ.le hρ' hmin hy
  exact center_transfer ρ (localSearch p (ρ*p.G) ε δ)
    (localModel (ν := (Measure.dirac (center p.d)).prod ν) (marked_measurable hg ρ) _ _ _) x N S B hS hB hlocal

lemma power_contraction {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    (1-ρ)^⌈2/ρ⌉₊ ≤ 1/4 := by
  let K := ⌈2/ρ⌉₊
  have hK := (div_le_iff₀ hρ).mp (Nat.le_ceil (2/ρ))
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr hρ') (Real.one_sub_le_exp_neg ρ) K
  rw [← Real.exp_nat_mul] at hp
  have hb : (K:ℝ)*(-ρ) ≤ -2 := by linarith only [hK]
  refine (hp.trans (Real.exp_le_exp.mpr hb)).trans ?_
  rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num),show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  norm_num
  nlinarith only [Real.exp_one_gt_two,sq_nonneg (Real.exp 1-2)]

lemma phase_success {f : Point p.d → ℝ} (hG : LipschitzWith p.G f) (hf : ConvexOn ℝ (Ball p.d) f)
    {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hg : Measurable (Function.uncurry g))
    (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val))
    (hk : 0 < p.k) (hc : 0 < p.c) (hC : p.c ≤ p.C) (hr : 0 ≤ p.r)
    {ρ u η : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hwin : 2*(ρ*p.G) ≤ p.r)
    (hu : 0 < u) (hη : 0 < η) (hη' : η ≤ 1) (xstar x : Ball p.d) (hx : f x-f xstar ≤ u) :
    let K := ⌈2/ρ⌉₊
    let A := runModel (ν := ν) hg ρ (ρ*p.G) (ρ*u/4) η
    let H := Model.iterate (fun _ => A) K
    (H.law : Measure H.Draw).real {z | u/2 < f (H.val x z)-f xstar} ≤ K*η := by
  intro K A H
  let S := fun (i : ℕ) => {y : Ball p.d | f y-f xstar ≤ (1-ρ)^i*u+u/4}
  have hS (i) : MeasurableSet (S i) := measurableSet_le ((hG.continuous.measurable.comp measurable_subtype_coe).sub_const _) measurable_const
  have hstart : x ∈ S 0 := by change _ ≤ (1-ρ)^0*u+u/4; linarith only [hx,hu,show (1-ρ)^0 = 1 by simp]
  have h := iterate_safe (fun _ => A) S hS (fun _ => η) (fun _ => hη.le) K x hstart (by
    intro i _ y hy
    refine (measureReal_mono ?_).trans (contraction hG hf hψ hg hmean hk hc hC hr hρ hρ' hwin (by positivity) hη hη' xstar y)
    intro z hz
    change ¬f (A.val y z)-f xstar ≤ (1-ρ)^(i+1)*u+u/4 at hz
    change f y-f xstar ≤ (1-ρ)^i*u+u/4 at hy
    change (1-ρ)*(f y-f xstar)+ρ*u/4 < _
    rw [pow_succ] at hz
    linarith only [lt_of_not_ge hz,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hρ')])
  refine (measureReal_mono ?_).trans (h.trans_eq (by simp))
  intro z hz hy
  change f (H.val x z)-f xstar ≤ (1-ρ)^K*u+u/4 at hy
  change u/2 < f (H.val x z)-f xstar at hz
  linarith only [hz,hy,mul_le_mul_of_nonneg_right (power_contraction hρ hρ') hu.le]

noncomputable def phaseModel (hg : Measurable (Function.uncurry g)) (j : ℕ) :
    let ρ := min 1 (p.r/(2*p.G))
    let S := Nat.clog 2 ⌈(p.G:ℝ)/p.ε⌉₊
    let K := ⌈2/ρ⌉₊
    let u := p.ε*(2:ℝ)^(S-j)
    let η := p.δ/((K:ℝ)*(2:ℝ)^(S-j))
    Model ν g (Block.iterate (fun _ => atCenter (localSearch p (ρ*p.G) (ρ*u/4) η) ρ) K) :=
  Model.iterate (fun _ => runModel hg _ _ _ _) _

noncomputable def searchModel (hg : Measurable (Function.uncurry g)) : Model ν g (search p) :=
  (Model.iterate (phaseModel hg) _).adapt _ measurable_const _ measurable_snd

lemma reverse_sum (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ j ∈ Finset.range n, δ/(2:ℝ)^(n-j)) ≤ δ := by
  have eq (k : ℕ) : (∑ j ∈ Finset.range k, δ/(2:ℝ)^(k-j)) = δ-δ/2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,show k+1-k = 1 by omega,pow_one]
      have he : (∑ j ∈ Finset.range k, δ/(2:ℝ)^(k+1-j)) = (∑ j ∈ Finset.range k, δ/(2:ℝ)^(k-j))/2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j hj
        have h := Finset.mem_range.mp hj
        rw [show k+1-j=(k-j)+1 by omega,pow_succ]; ring
      rw [he,ih,pow_succ]; ring
  rw [eq]; linarith only [show 0 ≤ δ/(2:ℝ)^n by positivity]

lemma search_success {f : Point p.d → ℝ} (hG : LipschitzWith p.G f) (hf : ConvexOn ℝ (Ball p.d) f)
    {ψ : ℝ → ℝ} (hψ : Transfer p ψ) (hg : Measurable (Function.uncurry g))
    (hmean : ∀ x, (∫ z, score (g x z) ∂ν) = ψ (f x.1.val-f x.2.val))
    (hv : spec.valid p) (xstar : Ball p.d) :
    let H := searchModel (ν := ν) hg
    (H.law : Measure H.Draw).real {z | p.ε < f (H.val () z)-f xstar} ≤ p.δ := by
  intro H
  obtain ⟨hk,hGp,hc,hC,hr,_,hε,hδ,hδ'⟩ := hv
  let ρ := min 1 (p.r/(2*p.G))
  let J := Nat.clog 2 ⌈(p.G:ℝ)/p.ε⌉₊
  let K := ⌈2/ρ⌉₊
  let u := fun j : ℕ => p.ε*(2:ℝ)^(J-j)
  let S := fun j => {y : Ball p.d | f y-f xstar ≤ u j}
  have hrG : (0:ℝ) < p.G := hGp
  have hρ : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ' : ρ ≤ 1 := min_le_left _ _
  have hK : 0 < K := Nat.ceil_pos.mpr (by positivity)
  have hKr : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hwin : 2*(ρ*p.G) ≤ p.r := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*(p.G:ℝ))).mp (min_le_right (1:ℝ) (p.r/(2*p.G)))
    dsimp only [ρ]; linarith only [H]
  have hS (i) : MeasurableSet (S i) := measurableSet_le ((hG.continuous.measurable.comp measurable_subtype_coe).sub_const _) measurable_const
  have hstart : center p.d ∈ S 0 := by
    have ha := hG.dist_le_mul 0 xstar.val
    rw [Real.dist_eq,dist_zero_left] at ha
    have h₁ : f 0-f xstar ≤ p.G := (le_abs_self _).trans (ha.trans ((mul_le_mul_of_nonneg_left (DuelingReferenceDrift.norm_ball xstar.property) hrG.le).trans_eq (mul_one _)))
    have h₂ : (p.G:ℝ)/p.ε ≤ (2:ℝ)^J := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) ⌈(p.G:ℝ)/p.ε⌉₊)
    change f (center p.d)-f xstar ≤ p.ε*2^(J-0)
    rw [center_value,Nat.sub_zero,mul_comm]
    exact h₁.trans ((div_le_iff₀ hε).mp h₂)
  have h := iterate_safe (phaseModel (ν := ν) hg) S hS (fun j => p.δ/2^(J-j)) (fun _ => by positivity)
    J (center p.d) hstart (by
      intro j hj x hx
      have hden : 1 ≤ (K:ℝ)*(2:ℝ)^(J-j) := one_le_mul_of_one_le_of_one_le hKr (one_le_pow₀ (by norm_num))
      let η := p.δ/((K:ℝ)*(2:ℝ)^(J-j))
      have hη : 0 < η := div_pos hδ (zero_lt_one.trans_le hden)
      have hη' : η ≤ 1 := (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr (by linarith only [hδ',hden])
      have hz := phase_success hG hf hψ hg hmean hk hc hC hr.le hρ hρ' hwin
        (show 0 < u j by dsimp [u]; positivity) hη hη' xstar x hx
      let A := phaseModel (ν := ν) hg j
      have hnext : u (j+1) = u j/2 := by
        dsimp only [u]; rw [show J-j = J-(j+1)+1 by omega,pow_succ]; ring
      have he : (K:ℝ)*η = p.δ/2^(J-j) := by dsimp [η]; field_simp
      rw [← he]
      refine (measureReal_mono ?_).trans hz
      intro z hbad
      change ¬f (A.val x z)-f xstar ≤ u (j+1) at hbad
      rw [hnext] at hbad
      exact lt_of_not_ge hbad)
  refine (measureReal_mono ?_).trans (h.trans (reverse_sum J p.δ hδ.le))
  intro z hz
  change ¬f (H.val () z)-f xstar ≤ u J
  simpa only [u,Nat.sub_self,pow_zero,mul_one,not_le,Set.mem_ofPred_eq] using hz

lemma successful_execution (p : Params) (hv : spec.valid p) (I : Point p.d → ℝ)
    (O : Oracle (Pair p.d) Bool) (hO : spec.admissible p I O) (N : ℕ) (hN : (search p).calls ≤ N) :
    spec.successful p I (fun z : (algorithm p).Seed × ((k : ℕ) → O.Seed k) => output p O N z.1 z.2)
      ⟨((algorithm p).law : Measure _).prod (O.law : Measure _),inferInstance⟩ := by
  obtain ⟨hconv,hLip,ψ,hψ,Ω,m,ν,P,g,hIID,hg,hmean,rfl⟩ := hO
  obtain ⟨F,hG,hF⟩ := hLip.extend_real
  have hconv' : ConvexOn ℝ (Ball p.d) F := hconv.congr hF
  let A := search p
  let H := searchModel (ν := (ν:Measure Ω)) hg
  have hp : (P : Measure (ℕ → Ω)) = Measure.infinitePi fun _ : ℕ => (ν:Measure Ω) := by
    simpa only [show (fun (ω : ℕ → Ω) k => ω k) = id from rfl,Measure.map_id] using hIID.stream_law.map_eq
  let O : Oracle (Pair p.d) Bool := {Seed := fun _ => Ω,law := P,answer := fun _ (_,q) ω => g q ω}
  have hx (z : A.Seed × (ℕ → Ω)) :
      output p O N z.1 z.2 =
      QueryPlan.sampledEval g z.2 (A.plan () z.1) 0 :=
    QueryPlan.execute_sampledPlan_of_le A.law P (center p.d,center p.d) (center p.d) A.calls N (A.plan ()) g z.1 z.2 hN
  obtain ⟨w,hw,hwmin⟩ := (isCompact_closedBall (0:Point p.d) 1).exists_isMinOn
    (show (Ball p.d).Nonempty from ⟨0,by simp [Ball]⟩) hG.continuous.continuousOn
  let xstar : Ball p.d := ⟨w,hw⟩
  have hmin : IsMinOn I (Ball p.d) xstar.val := by
    intro z hz; change I xstar.val ≤ I z; rw [hF hw,hF hz]; exact hwmin hz
  refine ⟨?_,xstar,hmin,?_⟩
  · change Measurable (fun z : A.Seed × (ℕ → Ω) => output p O N z.1 z.2)
    simp_rw [hx]
    exact H.actual_measurable ()
  · let S := {x : Ball p.d | p.ε < F x.val-F xstar.val}
    have hS : MeasurableSet S := measurableSet_lt measurable_const ((hG.continuous.measurable.comp measurable_subtype_coe).sub_const _)
    have hmean' (q : Pair p.d) : (∫ z, score (g q z) ∂(ν:Measure Ω)) = ψ (F q.1.val-F q.2.val) := by
      rw [hmean,hF q.1.property,hF q.2.property]
    have h := search_success hG hconv' hψ hg hmean' hv xstar
    change ((A.law : Measure A.Seed).prod (P : Measure (ℕ → Ω))).real _ ≤ p.δ
    rw [hp]
    refine (measureReal_mono ?_).trans ((H.actual_probability () S hS).le.trans h)
    intro z hz
    change p.ε < I (output p O N z.1 z.2).val-I xstar.val at hz
    rw [hx,hF (QueryPlan.sampledEval g z.2 (A.plan () z.1) 0).property,hF xstar.property] at hz
    exact hz


end

end LongTails.Proofs.PreferenceGlobalSearch
