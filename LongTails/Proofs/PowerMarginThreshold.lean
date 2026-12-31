import LongTails.Proofs.PowerMarginDistance
import LongTails.Proofs.PowerMarginTube

section

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace unitInterval
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)

namespace LongTails.Proofs.PowerMarginFamily

open DuelingTestingExecution PowerMarginLink PowerMarginExecution PowerMarginMatrix
open PowerMarginMasked PowerMarginTube PowerMarginDistance PowerMarginJoint PowerMarginHistory

variable {p : Params} {a : ℝ} {n : ℕ}

lemma select_probability {Θ : Type*} [Fintype Θ] (c : Θ → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc (1/4:ℝ) (3/4))
    (E : Θ → Bool → ℝ) {r : ℝ} (hr : 0 < r) (δ : ℝ)
    (hd : ∀ i j t, 1 ≤ t → (∀ b, E i b ≤ t*r) → (∀ b, E j b ≤ t*r) → |c i - c j| ≤ δ*t) :
    ∃ q, q ∈ Set.Icc (1/4:ℝ) (3/4) ∧ (∀ _ : Θ, ∃ j, c j = q) ∧ ∀ i, δ < |c i - q| →
      ∃ b t, 1 ≤ t ∧ |c i - q| ≤ δ*t ∧ t*r ≤ E i b := by
  classical
  let F := fun i => max (E i true) (E i false)
  by_cases h : Nonempty Θ
  · obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ F Finset.univ_nonempty
    refine ⟨c j,hc j,fun _ => ⟨j,rfl⟩,fun i hi => ?_⟩
    have hu : F j ≤ F i := hj i (Finset.mem_univ _)
    have ha (i b) : E i b ≤ F i := by cases b; exact le_max_right _ _; exact le_max_left _ _
    have hl : r ≤ F i := by
      by_contra! h'
      have hh := hd i j 1 le_rfl (fun b => by rw [one_mul]; exact (ha i b).trans h'.le)
        (fun b => by rw [one_mul]; exact (ha j b).trans (hu.trans h'.le))
      linarith
    obtain ⟨b,hb⟩ : ∃ b, F i = E i b := by
      rcases le_total (E i true) (E i false) with h'|h'
      · exact ⟨false,max_eq_right h'⟩
      · exact ⟨true,max_eq_left h'⟩
    have ht := (one_le_div hr).mpr hl
    refine ⟨b,F i / r,ht,hd i j _ ht ?_ ?_,?_⟩
    · intro b'
      rw [div_mul_cancel₀ _ hr.ne']
      exact ha i b'
    · intro b'
      rw [div_mul_cancel₀ _ hr.ne']
      exact (ha j b').trans hu
    · rw [div_mul_cancel₀ _ hr.ne',hb]
  · exact ⟨1/2,by norm_num,fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim⟩

lemma stretch {x t κ b : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t) (hk : 0 < κ) (hb : b ≤ 1) :
    κ * (x*t)^b ≤ κ * x^b * t := by
  rw [Real.mul_rpow hx (by linarith), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ht hb).trans_eq
    (Real.rpow_one _)) (by positivity)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma valley_failure (H : Range p a) (hn₀ : 100 ≤ n) (hd : 2*n ≤ p.d) (hd' : p.d ≤ 3*n)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d))
    {r η τ L : ℝ} (hr : 0 < r) (hη : 0 < η) (hτ : 0 < τ)
    (hs : 96*p.ε*scale n ≤ a*r*Real.sqrt n)
    {μ : ℝ} (hμ : μ = 8 * (strength p a * (32*p.ε)^min p.β 1)^2)
    (k N : ℕ)
    (hc : N * (12 * (strength p a * (2*(8*p.ε*(2*(2*η*(16*r))))) ^ min p.β 1)^2) +
      32/η^2 + 8*k + 8 ≤ (n:ℝ)/1024)
    (hμ' : 2*N*(4*μ)*Real.exp (-L) ≤ 1)
    (hc' : N * (8 * (strength p a * (2*(a*(32*τ))) ^ min p.β 1)^2 + 4 * (strength p a * (2*(a*(32*τ))) ^ min p.β 1)^2) +
      8/τ^2 * (32*n) + k * L + 9 ≤ (n:ℝ)*k/2) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => N) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have hn : 1 ≤ n := by omega
  obtain ⟨U⟩ := split_exists hd
  obtain ⟨l,W,w,hW,hw,hw₁,h⟩ := prior hn hr
  have ht := scale_pos hn
  let T := fun i => (scale n)⁻¹ • W i
  have hT (i) : ‖T i‖ ≤ 1 := by
    unfold T
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (scale n)⁻¹), inv_mul_le_iff₀ ht, mul_one]
    exact hW i
  let α := min (1/64) (η*(16*r))
  obtain ⟨m,v,d,hv,hd₀,hd₁,hv'⟩ := PowerMarginShell.prior hn₀
    (by unfold α; positivity : 0 < α) (min_le_left _ _)
  let V : PowerMarginCoding.Direction n (Fin m) α := ⟨v,d,hv,hd₀,hd₁,hv'⟩
  have hu (θ) := (hv θ).2
  let Θ := Fin l × Fin m
  let F := fun j : Θ => valley (p := p) U a (T j.1) (v j.2)
  choose z hz using fun j : Θ => witness H.valid U a (hT j.1) (hv j.2).1
  let test := fun (θ : Fin m) (x : Ball p.d) => decide (1/16 ≤ ⟪U.X x.val, v θ⟫)
  have hw₂ : 0 < ∑ j : Θ, w j.1 * d j.2 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    have hd₂ : 0 < ∑ i, d i := by linarith only [hd₁.1]
    have : 0 < ∑ i, w i := by linarith only [hw₁.1]
    positivity
  suffices hacc : ∀ s, (∑ j : Θ, w j.1 * d j.2 * DuelingBinaryTesting.acceptance A.update
      (fun t => (chance H.transfer (F j) (A.query t).2 : ℝ)) (fun t => test j.2 (A.output t))
      N (A.initial s)) ≤ (∑ j : Θ, w j.1 * d j.2) / (4:ℝ) by
    have hm (j : Θ) : Measurable (test j.2) := by
      apply measurable_to_bool
      simp only [Set.preimage, Set.mem_singleton_iff, test, decide_eq_true_eq]
      exact measurableSet_le measurable_const (show Measurable
        (fun x : Ball p.d => ⟪U.X x.val,v j.2⟫) from Continuous.measurable (by fun_prop))
    have hg (j : Θ) (x) (he : test j.2 x = false) : 3/2*p.ε ≤ F j x.val - F j (z j).val := by
      simp only [test, decide_eq_false_iff_not, not_le] at he
      exact test_gap H.valid U (hz j) x he.le
    obtain ⟨j,hj⟩ := weighted_failure (r := 3/2) (b := 1/4) (c := 1/3) (by norm_num) (by norm_num) (by norm_num)
      (fun j : Θ => w j.1 * d j.2) (fun j => mul_nonneg (hw j.1) (hd₀ j.2))
      hw₂ H.valid H.transfer F z (fun j => test j.2) hm hg A N (by simpa only [div_eq_mul_inv,one_mul] using hacc)
    have hreg := regularity H.valid U H.lower H.lipschitz (hT j.1) (hu j.2)
    exact ⟨F j, oracle (chance H.transfer (F j)), admissible H.transfer hreg.1 hreg.2, hj⟩
  intro s
  let Z := fun t => (A.query t).2
  let q := fun t j => probe U (scale n) (side (Z t) j)
  let x := fun t j => (side (Z t) j).val
  let R := fun i => residual U (T i)
  have hR (i) : ‖R i‖ ≤ 5 := (R i).opNorm_le_bound (by norm_num) (residual_le U (hT i))
  classical
  let E := fun i t (m : Model p.d) j => |‖R i (x t j)‖ - min 5 ‖m.M (x t j)‖|
  let D := fun i θ t (m : Point n) j => if hits (W i) r (q t j) then
    |⟪v θ - m,(q t j).1⟫| else 0
  have hε := H.valid.2.2.2.2.2.2
  have ha : 0 < a := by linarith only [H.lower,hε]
  let c := fun i θ t => reply H U (T i) (v θ) (Z t)
  have hprob i θ t := reply_range H U (hT i) (hu θ) (Z t)
  choose g hg _hg he using fun θ t (m : Model p.d) =>
    select_probability (fun i => c i θ t) (fun i => hprob i θ t)
      (fun i => E i t m) (by positivity : 0 < 16*τ) (strength p a * (2*(a*(32*τ))) ^ min p.β 1)
      (fun i i' u hu' hi hi' => by
        refine (matrix_change H U (hT i) (hT i') (hu θ) (Z t) (τ := u*τ) ?_).trans ?_
        · intro j
          have h₁ := abs_le.mp (hi j)
          have h₂ := abs_le.mp (hi' j)
          change |‖R i (x t j)‖ - ‖R i' (x t j)‖| ≤ _
          exact abs_le.mpr (by constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2])
        · rw [show 2*(a*(32*(u*τ))) = 2*(a*(32*τ))*u by ring]
          exact stretch (by positivity) hu' (strength_pos H) (min_le_right _ _))
  choose f hf hval herr using fun i t (m : Point n) =>
    select_probability (fun θ => c i θ t) (fun θ => hprob i θ t)
      (fun θ => D i θ t m) (by positivity : 0 < 2*η*(16*r))
      (strength p a * (2*(8*p.ε*(2*(2*η*(16*r))))) ^ min p.β 1)
      (fun θ θ' u hu' hi hi' => by
        have hpos : 0 < u := by linarith
        refine (sign_change H U ht hs (W i) (hT i) (hu θ) (hu θ') (Z t)
          (by positivity : 0 ≤ 2*(u*(2*η*(16*r)))) ?_).trans ?_
        · intro j hh
          have h₁ := hi j
          have h₂ := hi' j
          change hits (W i) r (q t j) at hh
          simp only [D,ite_eq_left hh] at h₁ h₂
          change |⟪v θ-v θ',(q t j).1⟫| ≤ _
          rw [show v θ-v θ' =
            v θ-m-(v θ'-m) by abel,inner_sub_left]
          exact (abs_sub _ _).trans (by linarith only [h₁,h₂])
        · rw [show 2*(8*p.ε*(2*(u*(2*η*(16*r))))) = 2*(8*p.ε*(2*(2*η*(16*r))))*u by ring]
          exact stretch (by positivity) hu' (strength_pos H) (min_le_right _ _))
  refine joint_test (D := strength p a * (2*(a*(32*τ))) ^ min p.β 1) V (min_le_left _ _) w hw hw₁ W h hn A.update q c (fun θ t => test θ (A.output t))
    (fun i θ t => (chance H.transfer (F (i,θ)) (Z t)).property)
    (fun t => U.X (A.output t).val) (fun t => point_unit U _) (fun θ t hh => of_decide_eq_true hh)
    (start p.d) (fun i => energy (R i)) (fun i => initial (hR i) hd')
    (fun i => energy_nonneg (R i)) (fun t m j => revise m (x t j) τ)
    g hg f hf hr hη hτ (min_le_right _ _) ?_ (μ := μ) (by rw [hμ]; positivity) ?_ ?_ k N (A.initial s) hc hμ' ?_
  · intro i θ t m hh
    obtain ⟨j,u,hu',he',hd''⟩ := he θ t m i hh
    rw [show u*(16*τ) = 16*(u*τ) by ring] at hd''
    obtain ⟨b,hb'⟩ := drop (hR i) m (mem_closedBall_zero_iff.mp (side (Z t) j).property) hτ hu' hd''
    exact ⟨j,b,u,hu',he',hb'⟩
  · intro i θ t m
    obtain ⟨θ',hf'⟩ := hval i t m θ
    rw [← hf',hμ]
    have hh := sign_change H U ht hs (W i) (hT i) (hu θ) (hu θ') (Z t)
      (by norm_num : (0:ℝ) ≤ 2) (fun j _ => by
        refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right
          (norm_nonneg _) (point_unit U _)).trans ((norm_sub_le _ _).trans ?_))
        linarith only [hu θ,hu θ'])
    rw [show 2*(8*p.ε*2) = 32*p.ε by ring] at hh
    have hh' := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at hh'
    exact mul_le_mul_of_nonneg_left hh' (by norm_num)
  · intro i θ t m hh
    obtain ⟨j,u,hu',he',hd''⟩ := herr i t m θ hh
    rw [show u*(2*η*(16*r)) = 2*(u*η)*(16*r) by ring] at hd''
    unfold D at hd''
    split at hd''
    next hz' => exact ⟨j,u,hu',he',hz',hd''⟩
    next =>
      have hpos : 0 < u := by linarith
      exact (not_lt.mpr hd'' (by positivity)).elim
  · simpa using hc'
end LongTails.Proofs.PowerMarginFamily

end

section

namespace LongTails.Proofs.PowerMarginTuning

open Real PowerMarginMatrix

variable {n B N k : ℕ} {μ b κ L r η τ a ε D δ : ℝ}

lemma mark_cost (hn : 268435456 ≤ (n:ℝ)) (hN : (N:ℝ)*μ ≤ (n:ℝ)^3) :
    2*N*(4*μ)*exp (-((n:ℝ)/16)) ≤ 1 := by
  have h := Real.add_one_le_exp ((n:ℝ)/64)
  have hh := pow_le_pow_left₀ (by positivity) h 4
  rw [← Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(n/64) = n/16 by push_cast; ring] at hh
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  apply le_trans _ hh
  have he : 8*(n:ℝ)^3 ≤ ((n:ℝ)/64)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show (2:ℝ)^27 ≤ n by linarith) (by positivity : 0 ≤ (n:ℝ)^3)]
  exact (show 2*N*(4*μ) ≤ 8*(n:ℝ)^3 by linarith only [hN]).trans (he.trans (by gcongr; linarith))

lemma marked (hn : (1:ℝ) ≤ n) (hL : 8 ≤ L) (hk : 0 < κ) (he : 0 < ε) (ha : ε ≤ a)
    (hb : 0 < b) (hb' : b ≤ 1)
    (hD : (N:ℝ)*(κ*(1048576*a*√L/√n)^b)^2 ≤ (n:ℝ)^2/(65536*L)) :
    (N:ℝ) * (8*(κ*(32*ε)^b)^2) ≤ (n:ℝ)^3 := by
  have hn' : (0:ℝ) < n := by linarith
  have hL' : (1:ℝ) ≤ √L := le_sqrt_of_sq_le (by linarith)
  have ha' := he.trans_le ha
  have hn₁ : (1:ℝ) ≤ √n := le_sqrt_of_sq_le (by linarith)
  have hz : (32*ε)^b ≤ (1048576*a*√L/√n)^b * √n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_le hn₁ hb').trans_eq (rpow_one _)) (by positivity))
    rw [← mul_rpow (by positivity) (by positivity),div_mul_cancel₀ _ (by positivity)]
    apply rpow_le_rpow (by positivity) _ hb.le
    nlinarith only [mul_le_mul_of_nonneg_left hL' ha'.le,he,ha]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz hk.le) 2)
    (by norm_num : (0:ℝ) ≤ 8)) (Nat.cast_nonneg _)) ?_
  rw [← mul_assoc κ,mul_pow,sq_sqrt hn'.le]
  have hD' := (le_div_iff₀ (by positivity)).mp hD
  have hD₁ : (N:ℝ)*(κ*(1048576*a*√L/√n)^b)^2 * 8 ≤ (n:ℝ)^2 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hD'
  linarith only [mul_le_mul_of_nonneg_right hD₁ hn'.le]

lemma tuning (hL : 1024 ≤ L) (hn : 262144*L ≤ (n:ℝ))
    (hk : k = ⌊n/(512*L)⌋₊) (hη : η = 1024/√n) (hτ : τ = 16384*√L/√n)
    (hd : (N:ℝ)*δ^2 ≤ n/32768) (hD : (N:ℝ)*D^2 ≤ (n:ℝ)^2/(65536*L))
    :
    N * (12 * δ^2) + 32/η^2 + 8*k + 8 ≤ (n:ℝ)/1024 ∧
    N * (8 * D^2 + 4 * D^2) + 8/τ^2 * (32*n) + k * ((n:ℝ)/16) + 9 ≤ (n:ℝ)*k/2 := by
  have hl : 0 < L := by linarith
  have h₀ : (0:ℝ) < n := by linarith
  have hk₁ : k*(512*L) ≤ n := by
    rw [hk]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hk₂ : (n:ℝ) ≤ k*(1024*L) := by
    have h := Nat.lt_floor_add_one ((n:ℝ)/(512*L))
    rw [← hk, div_lt_iff₀ (by positivity)] at h
    linarith
  have h₁ : 32/η^2 = (n:ℝ)/32768 := by
    rw [hη,div_pow,sq_sqrt h₀.le]
    field_simp
    ring
  have h₃ : 8/τ^2 * (32*n) ≤ (n:ℝ)^2/(65536*L) := by
    rw [hτ,div_pow,mul_pow,sq_sqrt h₀.le,sq_sqrt hl.le]
    field_simp
    nlinarith
  have h₄ : (n:ℝ)^2/(65536*L) ≤ n*k/64 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hk₂ h₀.le]
  have h₅ : 1 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_right _ hl
    linarith
  constructor
  · rw [h₁]
    linarith only [hn,hL,hd,hk₁,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α := ℝ) k)]
  · linarith only [hD,h₃,h₄,
      mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left h₅ h₀.le,hn,hL]

end LongTails.Proofs.PowerMarginTuning

end

section

open OracleTemplate MeasureTheory Real LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginThreshold

open PowerMarginTuning PowerMarginFamily PowerMarginMasked PowerMarginMatrix

variable {p : Params} {a L b : ℝ} {n N : ℕ}

lemma defeat (H : Range p a) (hd : 2*n ≤ p.d) (hd' : p.d ≤ 2*n+1)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d))
    (hb : b = min p.β 1)
    (hl : 1024 ≤ L)
    (hn : 262144*L ≤ (n:ℝ))
    (hN : N ≤ ⌊min (n/(32768*(strength p a * (4294967296*p.ε^2/(a*√n))^b)^2))
      ((n:ℝ)^2/(65536*L*(strength p a * (1048576*a*√L/√n)^b)^2))⌋₊) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => N) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have he := H.valid.2.2.2.2.2.2
  have ha : 0 < a := by linarith only [H.lower,he]
  have hk := strength_pos H
  have h₀ : 0 < L := by linarith
  have hn' : (1:ℝ) ≤ n := by linarith
  have hn₀ : (0:ℝ) < n := by linarith
  have hbp : 0 < b := by rw [hb]; exact lt_min H.valid.2.1.1 one_pos
  have hN' := le_min_iff.mp ((Nat.le_floor_iff (by positivity)).mp hN)
  let r := 4096*p.ε/a
  let η := 1024/√n
  let τ := 16384*√L/√n
  have hr : 0 < r := by unfold r; positivity
  have hw : 96*p.ε*scale n ≤ a*r*√n := by
    unfold scale r
    rw [mul_div_cancel₀ _ ha.ne']
    nlinarith only [show 0 ≤ p.ε*√n by positivity]
  have hδ : 2*(8*p.ε*(2*(2*η*(16*r)))) = 4294967296*p.ε^2/(a*√n) := by
    unfold η r
    field_simp
    ring
  have hD : 2*(a*(32*τ)) = 1048576*a*√L/√n := by
    unfold τ
    ring
  have ht₁ := (le_div_iff₀ (by positivity)).mp hN'.1
  have ht₂ := (le_div_iff₀ (by positivity)).mp hN'.2
  have hD' : (N:ℝ)*(strength p a*(1048576*a*√L/√n)^b)^2 ≤ (n:ℝ)^2/(65536*L) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ht₂]
  have ha' : p.ε ≤ a := by linarith only [H.lower,he]
  have hM := marked hn' (by linarith only [hl]) hk he ha' hbp (hb.le.trans (min_le_right _ _)) hD'
  have h₄ := mark_cost (by linarith only [hn,hl] : 268435456 ≤ (n:ℝ)) hM
  have hh := tuning (N := N) (η := η) (τ := τ) (δ := strength p a * (4294967296*p.ε^2/(a*√n))^b)
    (D := strength p a * (1048576*a*√L/√n)^b) hl hn rfl rfl rfl (by linarith only [ht₁])
    (by rw [le_div_iff₀ (by positivity)]; linarith only [ht₂])
  have hh₀ : 100 ≤ n := by exact_mod_cast (show (100:ℝ) ≤ n by linarith)
  refine valley_failure H hh₀ hd (by omega) A hr (η := η) (τ := τ) (by unfold η; positivity)
    (by unfold τ; positivity) hw (μ := 8 * (strength p a * (32*p.ε)^b)^2) (by rw [hb]) ⌊n/(512*L)⌋₊ N ?_ h₄ ?_
  · rw [hδ, ← hb]
    exact hh.1
  · rw [hD, ← hb]
    exact hh.2

end LongTails.Proofs.PowerMarginThreshold

end

section

open Real LongTails.Setups.PowerMarginConvex

namespace LongTails.Proofs.PowerMarginBudget

open PowerMarginMasked PowerMarginExecution PowerMarginLink

variable {p : Params} {n a L b ε κ : ℝ}

lemma range (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ)
    (ha : a ≤ min (p.G / 5 : ℝ) (min p.ρ ((1/(2*p.κ))^(1/p.β))/6))
    (he : 8*p.ε ≤ a) : Range p a := by
  have hb := hp.2.1.1
  have hk := hp.2.2.1
  have hε := hp.2.2.2.2.2.2
  have h₁ : a ≤ p.G / 5 := ha.trans (min_le_left _ _)
  have h₂ : a ≤ min p.ρ ((1/(2*p.κ))^(1/p.β))/6 := ha.trans (min_le_right _ _)
  rw [le_div_iff₀ (by norm_num),le_min_iff] at h₂
  refine ⟨hp,he,by linarith,by linarith [h₂.1],?_,canonical hp hf⟩
  have hu := Real.rpow_le_rpow (by linarith : 0 ≤ 6*a) (show 6*a ≤ (1/(2*p.κ))^(1/p.β) by rw [mul_comm]; exact h₂.2) hb.le
  rw [← Real.rpow_mul (by positivity), one_div p.β, inv_mul_cancel₀ hb.ne', Real.rpow_one] at hu
  refine (mul_le_mul_of_nonneg_left hu hk.le).trans_eq ?_
  field_simp


lemma simplified (ha : 0 < a) (hε : 0 < ε) (hb : 0 < b) (hb' : b ≤ 1)
    (hk : 0 < κ) (hn : 0 < n) (hL : 0 < L) (ht : (a/ε)^(4*b) ≤ n/(64*L^(1+b))) :
    (n / (κ * (ε^2/(a*√n))^b)^2) / 2^79 ≤
    min (n/(32768*(κ * (4294967296*ε^2/(a*√n))^b)^2))
      (n^2/(65536*L*(κ * (1048576*a*√L/√n)^b)^2)) := by
  have h₁ : (n / (κ * (ε^2/(a*√n))^b)^2) / 2^79 ≤
      n/(32768*(κ * (4294967296*ε^2/(a*√n))^b)^2) := by
    have hu : (4294967296:ℝ)^b ≤ 4294967296 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) hb').trans_eq (rpow_one _)
    rw [mul_div_assoc (4294967296:ℝ),mul_rpow (by norm_num) (by positivity)]
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left hn.le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity)) hk.le) 2)
        (by norm_num : (0:ℝ) ≤ 32768)))
    ring
  refine le_min h₁ (h₁.trans ?_)
  have hu : (1048576*a*√L/√n)^b ≤
      (4294967296*ε^2/(a*√n))^b * ((a/ε)^2)^b * (√L)^b := by
    rw [← mul_rpow (by positivity) (by positivity),← mul_rpow (by positivity) (by positivity)]
    apply rpow_le_rpow (by positivity) _ hb.le
    field_simp
    nlinarith
  have heq : (a/ε)^(4*b) = (((a/ε)^2)^b)^2 := by
    rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  have hl : L^(1+b) = L * ((√L)^b)^2 := by
    rw [rpow_add hL,rpow_one,← Real.rpow_mul_natCast (by positivity : 0 ≤ √L),
      mul_comm b (↑(2:ℕ) : ℝ), Real.rpow_natCast_mul (by positivity : 0 ≤ √L),sq_sqrt hL.le]
  rw [heq,hl,le_div_iff₀ (by positivity)] at ht
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hu hk.le) 2) (by positivity : 0 ≤ 65536*L)))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 ≤ n^2*(κ*(4294967296*ε^2/(a*√n))^b)^2 by positivity, mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ n*32768*(κ*(4294967296*ε^2/(a*√n))^b)^2)]

lemma choose_scale (ha : 8 * ε ≤ a) (he : 0 < ε) (hb : 0 < b) (hb' : b ≤ 1)
    (hL : 0 < L) (hn : 262144 * L ≤ n) :
    ∃ c, 8*ε ≤ c ∧ c ≤ a ∧ (c/ε)^(2*b) = min ((a/ε)^(2*b)) (√(n/(64*L))) := by
  have ha' : 0 < a := by linarith
  let s := √(n/(64*L))
  have hs : 64 ≤ s := by
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hs' : 0 < s := by linarith
  rcases le_total ((a/ε)^(2*b)) s with hl | hl
  · exact ⟨a,ha,le_rfl,(min_eq_left hl).symm⟩
  let z := s^(1/(2*b))
  have hz : 0 < z := by unfold z; positivity
  have hze : z^(2*b) = s := by
    unfold z
    rw [← Real.rpow_mul hs'.le,one_div,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hz₁ : 8 ≤ z := by
    apply le_of_not_gt
    intro h
    have ht := Real.rpow_lt_rpow hz.le h (show 0 < 2*b by positivity)
    have hu := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 8)
      (show 2*b ≤ (↑(2:ℕ) : ℝ) by push_cast; linarith)
    rw [Real.rpow_natCast] at hu
    linarith only [ht,hu,hze,hs]
  have hz₂ : z ≤ a/ε := by
    by_contra! h
    exact (not_lt_of_ge (hze.le.trans hl))
      (Real.rpow_lt_rpow (by positivity) h (by positivity))
  refine ⟨z*ε,mul_le_mul_of_nonneg_right hz₁ he.le,(le_div_iff₀ he).mp hz₂,?_⟩
  rw [mul_div_cancel_right₀ _ he.ne',hze,min_eq_right hl]


noncomputable def baseline (p : Params) (d : ℝ) :=
  d / (p.κ * p.ε^p.β * (1/√d)^min p.β 1)^2

lemma baseline_ratio (hp : parameterRange p) (hn : 0 < n) {d : ℝ} (hd : n ≤ d) (hd' : d ≤ 3*n) :
    baseline p n ≤ baseline p d ∧ baseline p d ≤ 12 * baseline p n := by
  have hk := hp.2.2.1
  have he := hp.2.2.2.2.2.2
  have hb := lt_min hp.2.1.1 one_pos
  have hd₀ := hn.trans_le hd
  have hr : (1/√n)^min p.β 1 ≤ 2 * (1/√d)^min p.β 1 := by
    have h₁ : 1/√n ≤ 2*(1/√d) := by
      field_simp
      nlinarith only [sq_sqrt hn.le,sq_sqrt hd₀.le,hd',hn,
        sqrt_nonneg d,sqrt_nonneg n]
    have h₂ := rpow_le_rpow (by positivity) h₁ hb.le
    rw [mul_rpow (by norm_num) (by positivity)] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right
      ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (min_le_right p.β 1)).trans_eq
        (rpow_one _)) (by positivity))
  unfold baseline
  constructor
  · gcongr
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul hd' (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ p.κ * p.ε^p.β)) 2)
      (by positivity) (by positivity)).trans_eq ?_
    ring

lemma rescale (hp : parameterRange p) (hn : 0 < n) (ha : 0 < a)
    (hb : b = min p.β 1) :
    n / (strength p a * (p.ε^2/(a*√n))^b)^2 =
      baseline p n * (a/p.ε)^(4*b-2*p.β) / ((6:ℝ)^(p.β-b))^2 := by
  have he := hp.2.2.2.2.2.2
  have hh : (a/p.ε)^(4*b-2*p.β) = (((a/p.ε)^b)/((a/p.ε)^(p.β-b)))^2 := by
    rw [← rpow_sub (by positivity),← rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [hh,strength,baseline,← hb,show p.ε^2/(a*√n) = p.ε * (1/√n) / (a/p.ε) by field_simp,
    div_rpow (by positivity) (by positivity),mul_rpow he.le (by positivity),
    mul_rpow (by norm_num : (0:ℝ) ≤ 6) ha.le,div_rpow ha.le he.le (p.β-b),
    rpow_sub ha,rpow_sub he]
  have hk := hp.2.2.1
  field_simp

lemma exponent (hp : parameterRange p) (hb : b = min p.β 1) :
    0 < 4*b-2*p.β ∧ 0 ≤ p.β-b ∧ p.β-b ≤ 1 ∧ 0 < 1-p.β/(2*b) ∧ 1-p.β/(2*b) ≤ 1 := by
  have hb' : 0 < b := hb.symm ▸ lt_min hp.2.1.1 one_pos
  have he : 4*b-2*p.β > 0 ∧ 0 ≤ p.β-b ∧ p.β-b ≤ 1 := by
    rw [hb,min_def]
    split <;> constructor <;> try constructor
    all_goals linarith [hp.2.1.1,hp.2.1.2]
  refine ⟨he.1,he.2.1,he.2.2,sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr ?_),?_⟩
  · linarith only [he.1]
  · exact sub_le_self _ (div_nonneg hp.2.1.1.le (by positivity))

lemma threshold_case {d : ℝ} (hd : 0 < d) (hL : 1 ≤ L) (hb : 0 < b)
    {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hx : 2^20 < max 1 (min v ((d/L^(1+b))^u))) :
    3*(262144*L^(1+b)) ≤ d ∧ 3 ≤ d ∧ 1 ≤ v := by
  have hl : 1 ≤ L^(1+b) := one_le_rpow hL (by positivity)
  have hl' : 0 < L^(1+b) := by linarith
  have hx₁ := (lt_min_iff.mp ((lt_max_iff.mp hx).resolve_left (by norm_num)))
  have hr : 1 ≤ d/L^(1+b) := by
    by_contra! hh
    linarith only [hx₁.2,rpow_le_one (by positivity) hh.le hu.le]
  have hh := (rpow_le_rpow_of_exponent_le hr hu').trans_eq (rpow_one _)
  have hs := (lt_div_iff₀ hl').mp (hx₁.2.trans_le hh)
  exact ⟨by linarith, by linarith, by linarith only [hx₁.1]⟩

lemma boost_factor {d z γ : ℝ} (he : 0 < ε) (ha : 8*ε ≤ a) (hc : 8*ε ≤ z)
    (hb : 0 < b) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hl : 0 < L) (hd₀ : 0 < d) (hd : d ≤ 3*n) (hn : 262144*L ≤ n)
    (hh : (z/ε)^(2*b) = min ((a/ε)^(2*b)) (√(n/(64*L)))) :
    max 1 (min ((a/ε)^(4*b*γ)) ((d/L)^γ)) ≤ 192 * (z/ε)^(4*b*γ) := by
  have hz : 0 < z := by linarith
  have ha' : 0 < a := by linarith
  have hn' : 0 < n := by linarith
  have h₁ : 1 ≤ (z/ε)^(4*b*γ) := one_le_rpow ((one_le_div he).mpr (by linarith)) (by positivity)
  apply max_le (by linarith)
  have h (x : ℝ) (hx : 0 < x) : (x/ε)^(4*b*γ) = (((x/ε)^(2*b))^2)^γ := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [h z hz,hh,min_def ((a/ε)^(2*b))]
  split
  · rw [← h a ha']
    exact (min_le_left _ _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  · rw [sq_sqrt (by positivity)]
    refine (min_le_right _ _).trans ?_
    have h₃ : d/L ≤ 192*(n/(64*L)) := by field_simp; linarith
    have h₄ := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 192) hg').trans_eq (rpow_one _)
    have hh' := rpow_le_rpow (by positivity) h₃ hg.le
    rw [mul_rpow (by norm_num) (by positivity)] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_right h₄ (by positivity))

lemma baseline_eq (p : Params) {d : ℝ} (hd : 0 < d) :
    baseline p d = d^(1+min p.β 1) / (p.κ * p.ε^p.β)^2 := by
  have h : ((1/√d)^min p.β 1)^2 = (d^min p.β 1)⁻¹ := by
    rw [one_div,inv_rpow (by positivity),inv_pow,← Real.rpow_mul_natCast (by positivity),
      mul_comm (min p.β 1),Real.rpow_natCast_mul (by positivity),sq_sqrt hd.le]
  rw [baseline,mul_pow,h,rpow_add hd,rpow_one]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

lemma optimize (hp : parameterRange p) (ha : 8*p.ε ≤ a) (hb : b = min p.β 1)
    {d : ℝ} (hd : 0 < d) (hd' : n ≤ d) (hd'' : d ≤ 3*n)
    (hL : 1 ≤ L) (hn : 262144*L^(1+b) ≤ n)
    :
    ∃ c, 8*p.ε ≤ c ∧ c ≤ a ∧ 262144*L ≤ n ∧
    baseline p d / 2^99 * max 1 (min ((a/p.ε)^(4*b-2*p.β)) ((d/L^(1+b))^(1-p.β/(2*b)))) ≤
    min (n/(32768*(strength p c * (4294967296*p.ε^2/(c*√n))^b)^2))
      (n^2/(65536*L*(strength p c * (1048576*c*√L/√n)^b)^2)) := by
  have he := hp.2.2.2.2.2.2
  have hb₀ : 0 < b := by rw [hb]; exact lt_min hp.2.1.1 one_pos
  have hb₁ : b ≤ 1 := hb.le.trans (min_le_right _ _)
  have hL₀ : 0 < L := by linarith
  have hn' : 0 < n := by linarith
  have hk := hp.2.2.1
  obtain ⟨_,_,hv',hg,hg'⟩ := exponent hp hb
  obtain ⟨c,hc,hc',hu'⟩ := choose_scale ha he hb₀ hb₁ (by positivity : 0 < L^(1+b)) hn
  refine ⟨c,hc,hc',?_⟩
  let U := n / (strength p c * (p.ε^2/(c*√n))^b)^2
  have ha₀ : 0 < a := by linarith
  have hc₀ : 0 < c := by linarith
  have hs : 0 < strength p c := by unfold strength; positivity
  have h₂ : (6:ℝ)^(p.β-b) ≤ 6 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) hv').trans_eq (rpow_one _)
  have hU : U = baseline p n * (c/p.ε)^(4*b-2*p.β) / ((6:ℝ)^(p.β-b))^2 :=
    rescale hp hn' hc₀ hb
  obtain ⟨_,ht₄⟩ := baseline_ratio hp hn' hd' hd''
  have hh : L ≤ L^(1+b) := by
    simpa using rpow_le_rpow_of_exponent_le hL (le_add_of_nonneg_right hb₀.le : (1:ℝ) ≤ 1+b)
  have hx : (c/p.ε)^(4*b) ≤ n/(64*L^(1+b)) := by
    rw [show 4*b = 2*b*(↑(2:ℕ) : ℝ) by push_cast; ring,Real.rpow_mul_natCast (by positivity),hu']
    refine (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2).trans ?_
    rw [sq_sqrt (by positivity)]
  refine ⟨by linarith,le_trans ?_ (simplified hc₀ he hb₀ hb₁ hs hn' hL₀ hx)⟩
  have hc₁ := boost_factor he ha hc hb₀ hg hg' (by positivity : 0 < L^(1+b)) hd hd'' hn hu'
  rw [show 4*b*(1-p.β/(2*b)) = 4*b-2*p.β by field_simp; ring] at hc₁
  change _ ≤ U / 2^79
  rw [hU]
  have ht₁ : 0 ≤ baseline p n := by unfold baseline; positivity
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_right ht₄ (by positivity)) hc₁
    (le_trans zero_le_one (le_max_left _ _)) (by positivity)) ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) h₂ 2)) (by positivity))
  linarith only [show 0 ≤ baseline p n * (c/p.ε)^(4*b-2*p.β) by positivity]

end LongTails.Proofs.PowerMarginBudget

end
