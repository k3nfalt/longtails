import LongTails.Proofs.PreferenceProjectedSearch

open MeasureTheory Set OracleTemplate
open scoped ENNReal RealInnerProductSpace
open LongTails.Algorithms.FlatPreferenceSearch
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Proofs.PreferenceSampling LongTails.Proofs.PreferenceProjectedSearch

namespace LongTails.Proofs.PreferenceDescentExecution

attribute [-instance] LongTails.Setups.AdaptiveHeavyTailSimplex.instMeasurableSpaceVector in
section

variable {d : ℕ} [NeZero d] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {g : Pair d → Ω → Bool}

set_option maxHeartbeats 1800000 in
lemma averaged_descent (hg : Measurable (Function.uncurry g)) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/4)
    (R : References d) {N : ℕ} (hN : 0 < N) {f : Point d → ℝ} (hcf : Continuous f)
    (hf : ConvexOn ℝ (Ball d) f) (xstar : Ball d) {m ε L : ℝ} (hm : 0 < m) (hε : 0 < ε) (hL : 1 ≤ L)
    (hsize : 32*((d:ℝ)/s)*Real.sqrt L ≤ Real.sqrt N*m*ε)
    (hrow : ∀ w : Ball d,
      m*(f ((1-2*s) • w.val)-f xstar - ε/8) ≤
      ⟪∫ z, PreferenceProbeSampling.sample g ((1-2*s) • w.val,s,R) z ∂(drawLaw d : Measure _).prod ν,
        (1-2*s) • (w.val-xstar.val)⟫) :
    let H := Model.iterate (fun _ => stepModel ν hg N) N
    let init : DescentState d := ((s,R),center d,0)
    (H.law : Measure H.Draw).real {z | ε/2 < f (retract ((N:ℝ)⁻¹ • (H.val init z).2.2)).val-f xstar} ≤ Real.exp (-L) := by
  intro H init
  let α := 1-2*s
  let D := (d:ℝ)/s
  let τ := s/((d:ℝ)*Real.sqrt N)
  let t := Real.sqrt L/(D*Real.sqrt N)
  have hd : (0:ℝ)<d := Nat.cast_pos.mpr (NeZero.pos d)
  have hn : (0:ℝ)<N := Nat.cast_pos.mpr hN
  have hsn := Real.sqrt_pos.mpr hn
  have hsl := Real.sqrt_pos.mpr (zero_lt_one.trans_le hL)
  have hsl' : 1 ≤ Real.sqrt L := (Real.one_le_sqrt).mpr hL
  have hD : 0 < D := div_pos hd hs
  have hτ : 0 < τ := div_pos hs (mul_pos hd hsn)
  have ht : 0 < t := div_pos hsl (mul_pos hD hsn)
  have ha : 0 ≤ α := by dsimp [α]; linarith
  have ha' : α ≤ 1 := by dsimp [α]; linarith
  let S := fun (i : ℕ) => {w : DescentState d |
    w.1 = (s,R) ∧ (i = 0 → w.2.2 = 0) ∧ (i:ℝ)⁻¹ • w.2.2 ∈ Ball d}
  let B := τ*D^2/2+2*D^2*t
  let V := fun (i : ℕ) (w : DescentState d) =>
    m*i*(f ((i:ℝ)⁻¹ • w.2.2)-f xstar-ε/8) + α/(2*τ)*‖w.2.1.val-xstar.val‖^2 - i*B
  have hV (i : ℕ) : Measurable (V i) := by dsimp only [V]; fun_prop
  have h0 : init ∈ S 0 := ⟨rfl,fun _ => rfl,by simp [init,Ball]⟩
  have hI := iterate_potential (fun _ => stepModel ν hg N) S (fun i w => ENNReal.ofReal (Real.exp (t*V i w)))
    (fun i => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul (hV i)))) init h0 N (by
      intro i _ y hy
      rcases hy with ⟨hpar,hzero,hprev⟩
      let w := y.2.1
      let u := α • w.val
      let v := α • (w.val-xstar.val)
      let M := PreferenceProbeSampling.model ν hg
      let W := M.val (u,s,R)
      let P := (M.law : Measure M.Draw)
      let next : M.Draw → DescentState d := fun z => ((s,R),retract (w.val-τ • W z),y.2.2+u)
      have he (z : M.Draw) : (stepModel ν hg N).val y z = next z := by
        change (y.1,retract (y.2.1.val-(y.1.1/(d*Real.sqrt N)) • PreferenceProbeSampling.sample g
          ((1-2*y.1.1) • y.2.1.val,y.1) z),y.2.2+(1-2*y.1.1) • y.2.1.val) = _
        rw [hpar]; rfl
      have hum : u ∈ Ball d := by
        apply DuelingReferenceDrift.mem_ball
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
        exact (mul_le_mul_of_nonneg_left (DuelingReferenceDrift.norm_ball w.property) ha).trans (by simpa using ha')
      have hav := average_append hf i hprev hzero hum
      constructor
      · intro z
        rw [he z]
        exact ⟨rfl,fun h => False.elim (by omega),hav.1⟩
      · let Y := fun z : M.Draw => -⟪W z,v⟫
        have hW := M.measurable.of_uncurry_left (x := (u,s,R))
        have hY : Measurable Y := (hW.inner measurable_const).neg
        have hnW (z : M.Draw) : ‖W z‖ = D := (PreferenceProbeSampling.norm_sample g (u,s,R) z).trans (abs_of_pos hD)
        have hnv : ‖w.val-xstar.val‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [DuelingReferenceDrift.norm_ball w.property,DuelingReferenceDrift.norm_ball xstar.property])
        have hv : ‖v‖ ≤ 2 := by
          dsimp [v]; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
          exact (mul_le_mul_of_nonneg_left hnv ha).trans (by linarith only [ha'])
        have hyb (z : M.Draw) : |Y z| ≤ 2*D := by
          dsimp only [Y]; rw [abs_neg]
          have hh := abs_real_inner_le_norm (W z) v
          rw [hnW] at hh
          exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hv hD.le])
        have hi : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable D (Filter.Eventually.of_forall fun z => (hnW z).le)
        have hex : (∫ z, Y z ∂P) = -⟪∫ z, W z ∂P,v⟫ := by
          simp only [Y,integral_neg,real_inner_comm v,integral_inner (𝕜 := ℝ) hi v]
        have hleft := hrow w
        change m*(f u-f xstar-ε/8) ≤ ⟪∫ z, W z ∂P,v⟫ at hleft
        change (∫⁻ z, ENNReal.ofReal (Real.exp (t*V (i+1) ((stepModel ν hg N).val y z))) ∂P) ≤ _
        simp_rw [he]
        apply exp_step P hY (by positivity : 0 ≤ 2*D) hyb ht.le
        intro z
        rw [hex]
        have hen := projection_energy w xstar (W z) hτ
        rw [hnW] at hen
        have hen' := mul_le_mul_of_nonneg_left hen ha
        have heY : Y z = -α*⟪W z,w.val-xstar.val⟫ := by dsimp [Y,v]; rw [real_inner_smul_right]; ring
        rw [heY]
        change _*((_ : ℕ):ℝ)*_+_ - _ ≤ _
        dsimp only [V,next,B]
        push_cast
        have hnz := mul_le_mul_of_nonneg_left hav.2 hm.le
        push_cast at hnz
        have hadd := mul_le_mul_of_nonneg_right ha' (show 0 ≤ τ*D^2/2 by positivity)
        dsimp only [w] at hen' ⊢
        ring_nf at hen' hnz hleft hadd ⊢
        linarith only [hen',hnz,hleft,hadd])
  have hx := hI.1
  have hi := hI.2
  change (∫⁻ z, ENNReal.ofReal (Real.exp (t*V N (H.val init z))) ∂(H.law : Measure H.Draw)) ≤
    ENNReal.ofReal (Real.exp (t*V 0 init)) at hi
  have htail := exp_probability (H.law : Measure H.Draw) ((hV N).comp (H.measurable.of_uncurry_left (x := init))) ht
    (b := V 0 init+L/t) hi
  change (H.law : Measure H.Draw).real {z | V 0 init+L/t ≤ V N (H.val init z)} ≤ _ at htail
  rw [show t*(V 0 init-(V 0 init+L/t)) = -L by field_simp; ring] at htail
  refine (measureReal_mono ?_).trans htail
  intro z hz
  have hz' := hx z
  change ε/2 < f (retract _).val-f xstar at hz
  rw [DuelingReferenceDrift.retract_eq hz'.2.2] at hz
  have hcenter := DuelingReferenceDrift.norm_ball (center d).property
  have hinit : V 0 init ≤ 1/(2*τ) := by
    have hc : (center d : Point d) = 0 := DuelingReferenceDrift.retract_eq (by simp [Ball])
    have hx0 := pow_le_pow_left₀ (norm_nonneg xstar.val) (DuelingReferenceDrift.norm_ball xstar.property) 2
    simp only [V,init,Nat.cast_zero,mul_zero,zero_mul,zero_add,sub_zero,hc,zero_sub,norm_neg]
    exact (mul_le_mul_of_nonneg_left hx0 (div_nonneg ha (by positivity))).trans (by simpa using div_le_div_of_nonneg_right ha' (by positivity : 0 ≤ 2*τ))
  have hτeq : τ*(D*Real.sqrt N) = 1 := by dsimp [τ,D]; field_simp
  have heq : (1/(2*τ))+(N:ℝ)*B+L/t = D*Real.sqrt N*(1+3*Real.sqrt L) := by
    let v := Real.sqrt (N:ℝ)
    let r := Real.sqrt L
    have hv : 0 < v := hsn
    have hr : 0 < r := hsl
    have hτ' : τ = 1/(D*v) := (eq_div_iff (mul_pos hD hv).ne').mpr hτeq
    have hn' : (N:ℝ) = v^2 := (Real.sq_sqrt hn.le).symm
    have hL' : L = r^2 := (Real.sq_sqrt (zero_le_one.trans hL)).symm
    change 1/(2*τ)+(N:ℝ)*(τ*D^2/2+2*D^2*(r/(D*v)))+L/(r/(D*v)) = D*v*(1+3*r)
    rw [hτ',hn',hL']
    field_simp
    ring
  change V 0 init+L/t ≤ V N (H.val init z)
  have hnterm := mul_le_mul_of_nonneg_left hsize hsn.le
  change 32*D*Real.sqrt L ≤ Real.sqrt N*m*ε at hsize
  have hnum : D*Real.sqrt N*(1+3*Real.sqrt L) ≤ (N:ℝ)*m*ε/4 := by
    have h₁ := mul_le_mul_of_nonneg_left hsize hsn.le
    nlinarith only [h₁,mul_le_mul_of_nonneg_left hsl' (mul_nonneg hD.le hsn.le),
      show (Real.sqrt (N:ℝ))^2*m*ε = (N:ℝ)*m*ε by rw [Real.sq_sqrt hn.le],mul_nonneg (mul_nonneg hD.le hsn.le) hsl.le]
  have hgap := mul_lt_mul_of_pos_left hz (mul_pos hm hn)
  have hnon := mul_nonneg (div_nonneg ha (by positivity : 0≤2*τ)) (sq_nonneg ‖(H.val init z).2.1.val-xstar.val‖)
  change V 0 init+L/t ≤ m*N*(f ((N:ℝ)⁻¹ • (H.val init z).2.2)-f xstar-ε/8)+α/(2*τ)*‖(H.val init z).2.1.val-xstar.val‖^2-N*B
  linarith only [hgap,hnon,hinit,hnum,heq,mul_nonneg (mul_nonneg hm.le hn.le) hε.le]

end

end LongTails.Proofs.PreferenceDescentExecution
