import LongTails.Proofs.PowerMarginLinear

open MeasureTheory OracleTemplate Finset Real
open scoped RealInnerProductSpace unitInterval
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.HeavyTailedEnergyProbe (initialVector)
open LongTails.Proofs.HeavyTailedProbeGeometry (initialVector_norm)

namespace LongTails.Proofs.PowerMarginSaturation

open DuelingTestingExecution PowerMarginLink PowerMarginExecution PowerMarginMasked
open PowerMarginTesting PowerMarginLinear DuelingBinaryTesting PowerMarginFamily

variable {d : ℕ} {S : Type} {p : Params}

lemma tail_cost {N : ℕ} {L q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hL : 0 < L)
    (hn : 1 ≤ N) (hc : (N:ℝ)*2^60 ≤ L^2*q^2) :
    exp (L/256) * (2*exp (-L/8)) ≤ (q/(8*(N+1)))^2 := by
  have h₀ : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ : (N:ℝ)*2^60 ≤ L^2 := hc.trans
    (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith))
  have h₂ : ((N:ℝ)+1)^2 ≤ (2*N)^2 := by gcongr; linarith
  have h₃ := mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2) hc
    (by positivity) (by positivity)
  have h₄ := Real.pow_div_factorial_le_exp (L/8-L/256) (by linarith) 6
  norm_num [Nat.factorial] at h₄
  rw [mul_left_comm,← exp_add,show L/256 + -L/8 = -(L/8-L/256) by ring,
    exp_neg,← div_eq_mul_inv,div_pow,div_le_div_iff₀ (exp_pos _) (by positivity)]
  have h₅ : (N:ℝ)^2 ≤ N^2*(N:ℝ) := le_mul_of_one_le_right (sq_nonneg _) h₀
  linarith only [h₂,h₃,h₅,mul_le_mul_of_nonneg_left h₄ (sq_nonneg q),sq_nonneg ((N:ℝ)+1)]

lemma cost (hd : (1:ℝ) ≤ d) {b q : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (hq : 0 < q) (hu : q ≤ 1) {N : ℕ}
    (hn : N ≤ ⌊(d:ℝ)^(1+b) * q^6 / 2^60⌋₊) :
    let L := (d:ℝ)*q^2
    (N:ℝ)*2^60 ≤ L^2*q^2 ∧ N*((2*(64/√L)/q)^b)^2 ≤ L/8192 := by
  intro L
  have hd' : (0:ℝ) < d := by linarith
  have hl : 0 < L := by unfold L; positivity
  have hh := (Nat.le_floor_iff (by positivity)).mp hn
  rw [le_div_iff₀ (by positivity)] at hh
  constructor
  · refine hh.trans ?_
    have ht : (d:ℝ)^(1+b) ≤ (d:ℝ)^2 :=
      (rpow_le_rpow_of_exponent_le hd (by linarith : 1+b ≤ 2)).trans_eq (rpow_two _)
    exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ q^6)).trans_eq (by unfold L; ring)
  have he : ((2*(64/√L)/q)^b)^2 = (128:ℝ)^(2*b) / ((d:ℝ)^b*(q^4)^b) := by
    rw [← rpow_mul_natCast (by positivity),Nat.cast_ofNat,mul_comm b, rpow_mul (by positivity),
      rpow_two, div_pow, mul_pow, div_pow, sq_sqrt hl.le]
    rw [show 2^2*(64^2/L)/q^2 = 128^2/((d:ℝ)*q^4) by unfold L; field_simp; ring,
      div_rpow (by positivity) (by positivity),mul_rpow hd'.le (by positivity),
      ← rpow_natCast_mul (by positivity),Nat.cast_ofNat]
  rw [he,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [rpow_add hd',rpow_one] at hh
  have hr : (128:ℝ)^(2*b) ≤ 128^2 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2*b ≤ 2)).trans_eq (rpow_two _)
  have ht : q^4 ≤ (q^4)^b := (rpow_one _).symm.le.trans
    (rpow_le_rpow_of_exponent_ge' (by positivity) (pow_le_one₀ hq.le hu) hb.le hb')
  refine (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (d:ℝ)^b)) (show 0 ≤ L/8192 by positivity))
  unfold L
  linarith only [hh,Nat.cast_nonneg (α := ℝ) N]

lemma split_experiment (step : S → Bool → S) (P Q : S → ℝ)
    (hP : ∀ s, P s ∈ Set.Icc 0 1) (hQ : ∀ s, Q s ∈ Set.Icc 0 1)
    (bad test : S → Bool) (h : ∀ s, bad s = false → P s = Q s) (N : ℕ) (s : S) :
    acceptance step P test N s ≤ acceptance step Q test N s +
      ∑ i ∈ Finset.range N, acceptance step Q bad i s := by
  induction N generalizing s with
  | zero => simp [acceptance]
  | succ n ih =>
    rw [sum_range_succ']
    cases hs : bad s
    · simp only [acceptance,hs,Bool.false_eq_true,ite_false,add_zero,h s hs,mix,← mul_sum,sum_add_distrib]
      have h₁ := mul_le_mul_of_nonneg_left (ih (step s true)) (hQ s).1
      have h₂ := mul_le_mul_of_nonneg_left (ih (step s false)) (sub_nonneg.mpr (hQ s).2)
      linarith only [h₁,h₂]
    · rw [show acceptance step Q bad 0 s = 1 by simp [acceptance,hs]]
      exact (acceptance_mem step P test hP _ _).2.trans
        ((le_add_of_nonneg_left (sum_nonneg (fun i _ => (acceptance_mem step Q bad hQ (i+1) s).1))).trans
          (le_add_of_nonneg_left (acceptance_mem step Q test hQ _ _).1))

noncomputable def clipped (q x : ℝ) := max (-(q/2)) (min (q/2) x)

lemma clip_abs {q : ℝ} (hq : 0 < q) (x : ℝ) : |clipped q x| ≤ q/2 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

lemma clip_sub (q x y : ℝ) : |clipped q x - clipped q y| ≤ |x-y| := by
  unfold clipped
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  · simpa using abs_min_sub_min_le_max (q/2) x (q/2) y

lemma clip_law (hp : parameterRange p) {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (hw : r ≤ p.ρ) (hs : p.κ*r^p.β ≤ 1/2) (x : ℝ) :
    (1+power p (r*(clipped q x/q)))/2 ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have hu : |r*(clipped q x/q)| ≤ r := by
    rw [abs_mul,abs_of_pos hr,abs_div,abs_of_pos hq]
    exact mul_le_of_le_one_right hr.le ((div_le_one hq).mpr (by linarith [clip_abs hq x]))
  have hk := hp.2.2.1
  have hb := hp.2.1.1
  have hh := (mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hu hb.le) hk.le).trans hs
  have hn : 0 ≤ p.κ * |r*(clipped q x/q)|^p.β := by positivity
  rw [power,ite_eq_left (hu.trans hw)]
  split <;> constructor <;> linarith only [hh,hn]

lemma proxy (hp : parameterRange p) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hu : q ≤ 1)
    (hw : r ≤ p.ρ) (hs : p.κ*r^p.β ≤ 1/2) (step : S → Bool → S)
    (X : S → Point p.d) (hx : ∀ s, ‖X s‖ ≤ 1)
    (test : (Fin p.d → Bool) → S → Bool)
    (Y : S → Point p.d) (hy : ∀ s, ‖Y s‖ ≤ 1)
    (ht : ∀ θ s, test θ s → q/2 ≤ |⟪Y s,initialVector θ⟫|)
    {N : ℕ} (hn : 1 ≤ N) (hc : N ≤ ⌊(p.d:ℝ)^(1+min p.β 1)*q^6/2^60⌋₊)
    {i : ℕ} (hi : i ≤ N) (s : S) :
    let Q := fun θ a => (1+power p (r*(clipped q ⟪initialVector θ,X a⟫/q)))/2
    (∑ θ, acceptance step (Q θ) (test θ) i s) ≤ 2^p.d * (q/(8*(N+1))) := by
  intro Q
  have hd := NeZero.pos p.d
  have hd' : (1:ℝ) ≤ p.d := by exact_mod_cast hd
  have hb := hp.2.1.1
  have hk := hp.2.2.1
  let L := (p.d:ℝ)*q^2
  have hL : 0 < L := by unfold L; positivity
  let η := 64/√L
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨h₁,h₂⟩ := cost hd' (lt_min hb one_pos) (min_le_right _ _) hq hu hc
  have hq' (z) : |clipped q z/q| ≤ 1 := by
    rw [abs_div,abs_of_pos hq]
    exact (div_le_one hq).mpr (by linarith [clip_abs hq z])
  choose g hg _hg herr using fun a (m : Point p.d) =>
    select_probability (fun θ => Q θ a) (fun θ => clip_law hp hr hq hw hs _)
      (fun θ _ => |⟪initialVector θ - m,X a⟫|) hη ((2*η/q)^min p.β 1)
      (fun θ θ' t ht' h₃ h₄ => by
        have ha := h₃ true
        have hb' := h₄ true
        rw [inner_sub_left] at ha hb'
        have h := normalize_gap hp hr hw (hq' ⟪initialVector θ,X a⟫)
          (hq' ⟪initialVector θ',X a⟫) (h := 2*η/q*t) (by
            rw [← sub_div,abs_div,abs_of_pos hq,div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ((clip_sub _ _ _).trans (abs_le.mpr ?_)) hq.le
            constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
              (abs_le.mp hb').1,(abs_le.mp hb').2])
        have hh := stretch (by positivity : 0 ≤ 2*η/q) ht'
          (mul_pos hk (rpow_pos_of_pos hr p.β)) (min_le_right p.β 1)
        have he := mul_le_mul_of_nonneg_right hs
          (by positivity : 0 ≤ (2*η/q)^min p.β 1*t)
        unfold Q
        rw [abs_le]
        constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,hh,he])
  refine precision hd step Q test hL (by positivity) (fun a => ?_) X hx g hg rfl
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (sq_nonneg _)).trans h₂) ?_ s
  · refine (mul_le_mul_of_nonneg_left (rare_projection hd hq (hy a) _
      (fun θ => ht θ a)) (exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tail_cost hq hu hL hn h₁) (by positivity)
  · intro θ a m h
    obtain ⟨_, t, h₃,h₄,h₅⟩ := herr a m θ h
    exact ⟨t,h₃,h₄,h₅⟩

lemma actual (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ) {q : ℝ}
    (hq : 0 < q) (hu : q ≤ 1) (hw : 2*p.G*q ≤ p.ρ)
    (hs : p.κ*(2*p.G*q)^p.β ≤ 1/2)
    (step : S → Bool → S) (Z : S → Ball p.d × Ball p.d) (o : S → Ball p.d)
    (test : (Fin p.d → Bool) → Ball p.d → Bool)
    (ht : ∀ θ x, test θ x → q/2 ≤ ⟪x.val,initialVector θ⟫)
    {N : ℕ} (hn : 1 ≤ N) (hc : N ≤ ⌊(p.d:ℝ)^(1+min p.β 1)*q^6/2^60⌋₊) (s : S) :
    let F := fun θ (x : Point p.d) => -(p.G:ℝ) * ⟪initialVector θ,x⟫
    (∑ θ, acceptance step (fun a => (chance (canonical hp hf) (F θ) (Z a) : ℝ))
      (fun a => test θ (o a)) N s) ≤ 2^p.d * (q/8) := by
  intro F
  have hG : 0 < (p.G:ℝ) := hp.1
  let X := fun a => (1/2:ℝ) • ((Z a).2.val - (Z a).1.val)
  have hx (a) : ‖X a‖ ≤ 1 := by
    unfold X
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith only [(norm_sub_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp (Z a).2.property)
      (mem_closedBall_zero_iff.mp (Z a).1.property))]
  let P := fun θ a => (chance (canonical hp hf) (F θ) (Z a) : ℝ)
  let r := 2*(p.G:ℝ)*q
  have hr : 0 < r := by unfold r; positivity
  let Q := fun θ a => (1+power p (r*(clipped q ⟪initialVector θ,X a⟫/q)))/2
  let bad := fun θ a => decide (q/2 ≤ |⟪X a,initialVector θ⟫|)
  have heq (θ a) (h : bad θ a = false) : P θ a = Q θ a := by
    simp only [bad,decide_eq_false_iff_not,not_le] at h
    rw [real_inner_comm] at h
    have he : clipped q ⟪initialVector θ,X a⟫ = ⟪initialVector θ,X a⟫ :=
      by rw [clipped,min_eq_right (abs_le.mp h.le).2,max_eq_right (abs_le.mp h.le).1]
    unfold Q
    rw [he]
    simp only [P,F,chance,X,r,real_inner_smul_right,inner_sub_right]
    congr 3
    field_simp
    ring
  have hh := sum_le_sum (s := univ) (fun θ _ =>
    split_experiment step (P θ) (Q θ) (fun a => (chance (canonical hp hf) (F θ) (Z a)).property)
      (fun a => by
        have h := clip_law hp hr hq hw hs ⟪initialVector θ,X a⟫
        exact ⟨le_trans (by norm_num) h.1,h.2.trans (by norm_num)⟩)
      (bad θ) (fun a => test θ (o a)) (heq θ) N s)
  apply hh.trans
  rw [sum_add_distrib,sum_comm (s := univ) (t := Finset.range N)]
  have h₀ := proxy hp hr hq hu hw hs step X hx (fun θ a => test θ (o a))
    (fun a => (o a).val) (fun a => mem_closedBall_zero_iff.mp (o a).property)
    (fun θ a h => (ht θ _ h).trans (le_abs_self _)) hn hc (le_refl N) s
  have h₁ := sum_le_sum (s := Finset.range N) (fun i hi =>
    proxy hp hr hq hu hw hs step X hx bad X hx (fun _ _ h => of_decide_eq_true h)
      hn hc (mem_range.mp hi).le s)
  refine (add_le_add h₀ h₁).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma failure (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ) (he : p.ε < p.G)
    {a q : ℝ} (ha : a = min (p.G / 5 : ℝ) (min p.ρ ((1/(2*p.κ))^(1/p.β))/6))
    (hq₀ : q = min (1-p.ε/p.G) (a/p.G))
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) {N : ℕ}
    (hc : N ≤ ⌊(p.d:ℝ)^(1+min p.β 1)*q^6/2^60⌋₊) :
    ∃ (f : Point p.d → ℝ) (O : Oracle (Ball p.d × Ball p.d) Bool),
      spec.admissible p f O ∧ ¬spec.successful p f
        (fun s : A.Seed × ((i : ℕ) → O.Seed i) => execute O A (fun _ => N) s.1 s.2)
        ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  rcases Nat.eq_zero_or_pos N with rfl|hn
  · exact no_calls hp hf he A
  have hG : 0 < (p.G:ℝ) := hp.1
  have hε := hp.2.2.2.2.2.2
  have hρ := hp.2.2.2.2.1.1
  have hk := hp.2.2.1
  have hb := hp.2.1.1
  have ha' : 0 < a := by rw [ha]; positivity
  have hq : 0 < q := by
    rw [hq₀]
    exact lt_min (sub_pos.mpr ((div_lt_one hG).mpr he)) (by positivity)
  have hu : q ≤ 1-p.ε/p.G := hq₀.le.trans (min_le_left _ _)
  have hu' : q < 1 := by linarith [show 0 < p.ε/p.G by positivity]
  have h₁ := (le_div_iff₀ hG).mp (hq₀.le.trans (min_le_right _ _))
  have h₂ : a ≤ min p.ρ ((1/(2*p.κ))^(1/p.β))/6 := ha.le.trans (min_le_right _ _)
  rw [le_div_iff₀ (by norm_num),le_min_iff] at h₂
  have hw : 2*p.G*q ≤ p.ρ := by linarith [h₂.1]
  have hs : p.κ*(2*p.G*q)^p.β ≤ 1/2 := by
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ 2*(p.G:ℝ)*q)
      (show 2*p.G*q ≤ (1/(2*p.κ))^(1/p.β) by linarith [h₂.2]) hb.le
    rw [← Real.rpow_mul (by positivity), one_div p.β, inv_mul_cancel₀ hb.ne', Real.rpow_one] at hh
    refine (mul_le_mul_of_nonneg_left hh hk.le).trans_eq ?_
    field_simp
  let Θ := Fin p.d → Bool
  have hv := initialVector_norm (NeZero.pos p.d)
  let z := fun θ : Θ => (⟨initialVector θ,mem_closedBall_zero_iff.mpr (hv θ).le⟩ : Ball p.d)
  let F := fun θ : Θ => fun x : Point p.d => -(p.G:ℝ) * ⟪initialVector θ,x⟫
  let test := fun θ : Θ => fun x : Ball p.d => decide (q/2 ≤ ⟪x.val,initialVector θ⟫)
  have hm (θ) : Measurable (test θ) := by
    apply measurable_to_bool
    simp only [Set.preimage,Set.mem_singleton_iff,test,decide_eq_true_eq]
    exact measurableSet_le measurable_const (show Measurable
      (fun x : Ball p.d => ⟪x.val,initialVector θ⟫) from Continuous.measurable (by fun_prop))
  let r := (1-q/2)/(1-q)
  have hd : 0 < 1-q := by linarith
  have hd' : 0 < 2-q := by linarith
  have hr : 0 < r := div_pos (by linarith) hd
  have hg (θ) (x) (hh : test θ x = false) : r*p.ε ≤ F θ x.val - F θ (z θ).val := by
    simp only [test,decide_eq_false_iff_not,not_le] at hh
    simp only [F,z,real_inner_self_eq_norm_sq,hv]
    rw [real_inner_comm] at hh
    have ht : p.ε ≤ (1-q)*p.G := (div_le_iff₀ hG).mp (by linarith)
    refine (mul_le_mul_of_nonneg_left ht hr.le).trans ?_
    unfold r
    rw [← mul_assoc,div_mul_cancel₀ _ hd.ne']
    linarith only [mul_le_mul_of_nonneg_right hh.le hG.le]
  have hw' : 0 < ∑ _ : Θ, (1:ℝ) := by
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have h₃ : q/8 < q/(2-q) := by rw [lt_div_iff₀ hd']; nlinarith
  have h₄ : q/(2-q)*r = r-1 := by unfold r; field_simp; ring
  obtain ⟨θ,hθ⟩ := weighted_failure hr h₃ h₄ (fun _ => 1) (fun _ => zero_le_one) hw' hp
    (canonical hp hf) F z test hm hg A N (fun s => by
      simpa only [Θ,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using
        actual hp hf hq hu'.le hw hs A.update (fun t => (A.query t).2) A.output test
          (fun _ _ h => of_decide_eq_true h) hn hc (A.initial s))
  have ht := canonical hp hf
  refine ⟨F θ,oracle (chance ht (F θ)),admissible ht ?_ ?_,hθ⟩
  · refine ⟨convex_closedBall _ _, fun x _ y _ b c _ _ _ => ?_⟩
    simp only [F,smul_eq_mul,inner_add_right,real_inner_smul_right]
    exact le_of_eq (by ring)
  · refine lipschitzOnWith_iff_norm_sub_le.mpr (fun x _ y _ => ?_)
    change ‖-(p.G:ℝ) * ⟪initialVector θ,x⟫ - -(p.G:ℝ) * ⟪initialVector θ,y⟫‖ ≤ _
    rw [← mul_sub,← inner_sub_right,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hG]
    exact mul_le_mul_of_nonneg_left (by simpa [hv] using abs_real_inner_le_norm (initialVector θ) (x-y))
      hG.le

end LongTails.Proofs.PowerMarginSaturation
