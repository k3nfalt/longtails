import LongTails.Proofs.MeanLogisticCover

open LongTails.Setups.SeparableLogisticLossGDExpectation MeasureTheory
open LongTails.Proofs.MeanLogistic
open scoped ENNReal RealInnerProductSpace
open Real

namespace LongTails.Proofs.RandomLower

noncomputable section

variable {p : Params}

abbrev Sign := Equiv.Perm (Fin 4) × (Fin 4 → Bool)

lemma signs : Fintype.card Sign = 384 := by
  simp [Sign, Fintype.card_perm, Nat.factorial]

def signFrame (n4 : 4 ≤ (p.d:ℕ)) (σ : Sign) : Frame p where
  e := σ.1.toEmbedding.trans (Fin.castLEEmb n4)
  s j := if σ.2 j then 1 else -1
  unit j := by split <;> norm_num

lemma good_of (n4 : 4 ≤ (p.d:ℕ)) (w : Point p) (q : Equiv.Perm (Fin 4))
    (h2 : ∀ k, |w (Fin.castLEEmb n4 (q k))| ≤ |w (Fin.castLEEmb n4 (q 2))|)
    (h13 : |w (Fin.castLEEmb n4 (q 3))| ≤ |w (Fin.castLEEmb n4 (q 1))|) :
    let u := fun k => w (Fin.castLEEmb n4 (q k))
    Good (signFrame n4 (q, fun k => decide (if k = 1 then 0 ≤ u k else u k ≤ 0))) w := by
  intro u
  have he (k : Fin 4) : (signFrame n4 (q, fun k => decide (if k = 1 then 0 ≤ u k else u k ≤ 0))).coord w k =
      if k = 1 then |u k| else -|u k| := by
    change (if decide (if k = 1 then 0 ≤ u k else u k ≤ 0) then (1:ℝ) else -1) * u k = _
    by_cases hk : k = 1
    · by_cases ht : 0 ≤ u k
      · subst k; simp [ht, abs_of_nonneg ht]
      · subst k; simp [ht, abs_of_neg (lt_of_not_ge ht)]
    · by_cases ht : u k ≤ 0
      · simp [hk, ht, abs_of_nonpos ht]
      · simp [hk, ht, abs_of_pos (lt_of_not_ge ht)]
  have h2' (k : Fin 4) : |u k| ≤ |u 2| := h2 k
  have h13' : |u 3| ≤ |u 1| := h13
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [he] <;> norm_num <;>
    first | exact abs_nonneg _ | exact h13' | linarith [h2' 0]

lemma three_good (n4 : 4 ≤ (p.d:ℕ)) (w : Point p) :
    ∃ F : Fin 3 → Sign, Function.Injective F ∧ ∀ t, Good (signFrame n4 (F t)) w := by
  classical
  let a := fun k : Fin 4 => |w (Fin.castLEEmb n4 k)|
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  let c : Fin 3 → Fin 4 := ![0, 1, 3]
  let base (t : Fin 3) : Equiv.Perm (Fin 4) := (Equiv.swap 0 (c t)).trans (Equiv.swap 2 j)
  let flip (b : Bool) : Equiv.Perm (Fin 4) := if b then Equiv.swap 1 3 else Equiv.refl _
  let pick (t : Fin 3) : Bool := decide (a (base t 1) < a (base t 3))
  let pm (t : Fin 3) : Equiv.Perm (Fin 4) := (flip (pick t)).trans (base t)
  have c0 (t : Fin 3) : Equiv.swap 0 (c t) 2 = 2 := by
    fin_cases t <;> decide
  have f0 (b : Bool) : flip b 0 = 0 := by unfold flip; split <;> decide
  have f2 (b : Bool) : flip b 2 = 2 := by unfold flip; split <;> decide
  have p2 (t : Fin 3) : pm t 2 = j := by
    simp only [pm, base, Equiv.trans_apply, f2, c0, Equiv.swap_apply_left]
  have p0 (t : Fin 3) : pm t 0 = Equiv.swap 2 j (c t) := by
    simp only [pm, base, Equiv.trans_apply, f0, Equiv.swap_apply_left]
  have p13 (t : Fin 3) : a (pm t 3) ≤ a (pm t 1) := by
    simp only [pm, Equiv.trans_apply]
    by_cases h : a (base t 1) < a (base t 3)
    · have e : pick t = true := decide_eq_true h
      have e1 : flip (pick t) 1 = 3 := by rw [e]; decide
      have e3 : flip (pick t) 3 = 1 := by rw [e]; decide
      rw [e1, e3]; exact h.le
    · have e : pick t = false := decide_eq_false h
      have e1 : flip (pick t) 1 = 1 := by rw [e]; decide
      have e3 : flip (pick t) 3 = 3 := by rw [e]; decide
      rw [e1, e3]; exact le_of_not_gt h
  refine ⟨fun t => (pm t, fun k => decide (if k = 1 then 0 ≤ w (Fin.castLEEmb n4 (pm t k))
      else w (Fin.castLEEmb n4 (pm t k)) ≤ 0)), ?_, fun t => ?_⟩
  · intro s t h
    have e := congrArg (fun σ : Sign => σ.1 0) h
    simp only [p0] at e
    have := (Equiv.swap 2 j).injective e
    fin_cases s <;> fin_cases t <;> simp_all [c]
  · exact good_of n4 w (pm t) (fun k => by rw [p2]; exact hj _ (Finset.mem_univ _)) (p13 t)

def slope (ρ : ℝ) : ℝ := 1/(8*max 1 (min ρ 2))

lemma slope_range (ρ : ℝ) : 1/16 ≤ slope ρ ∧ slope ρ ≤ 1/8 := by
  have h1 : 1 ≤ max 1 (min ρ 2) := le_max_left _ _
  have h2 : max 1 (min ρ 2) ≤ 2 := max_le (by norm_num) (min_le_right _ _)
  unfold slope
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

def four (S : Shape p) (n4 : 4 ≤ (p.d:ℕ)) (σ : Sign) (ρ : ℝ) (c : Bool) : Family p :=
  ⟨S.G, signFrame n4 σ, slope ρ, if c then 1/2 else 0, (slope_range ρ).1,
    (slope_range ρ).2, by split <;> norm_num, by split <;> norm_num, S.mass, S.order⟩

lemma axes (D : Family p) {w : Point p} (o : Good D.f w) (gp : 0 < p.γ) {B : ℝ} (bp : 0 < B) :
    D.X B w ≤ 0 ∧ D.Z B w ≤ D.X B w := by
  refine ⟨div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos gp.le o.hx) bp.le, ?_⟩
  apply div_le_div_of_nonneg_right _ bp.le
  have h : 1 ≤ √3 := by norm_num
  linarith only [mul_le_mul_of_nonpos_right h (mul_nonpos_of_nonneg_of_nonpos gp.le
    (o.hz.trans o.hx)), mul_le_mul_of_nonneg_left o.hz gp.le]

def Far (y : ℝ) : Prop := ∀ i : ℤ, 1/8 ≤ |y - i|

lemma far_away {y : ℝ} (h : Far y) : Away y := by
  by_contra h'
  obtain ⟨i, hi⟩ := near_integer h'
  linarith [h i]

lemma far_split {u b : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1) : Far u ∨ Far (u + -(1/2*b)) := by
  by_contra! h
  simp only [Far, not_forall, not_le] at h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  rw [abs_lt] at hi hj
  have a : (j:ℝ) < i := by linarith
  have c : (i:ℝ) < j+1 := by linarith
  have a' : j < i := by exact_mod_cast a
  have c' : i < j+1 := by exact_mod_cast c
  omega

lemma positive (S : Shape p) (n4 : 4 ≤ (p.d:ℕ)) (gp : 0 < p.γ) (ra : 8*p.γ ≤ p.R) {T : ℕ}
    (s : Seed p) (σ : Sign) (good : Good (signFrame n4 σ) s.2) (ρ : ℝ)
    (big : 2^40 ≤ s.1.val*p.R^2) (time : (T:ℝ)*S.G.α*(p.γ/p.R)^2 ≤ 1/2^60)
    (H : ∀ c : Bool, ∃ t, 0 < t ∧ t ≤ T ∧ (four S n4 σ ρ c).Near (s.1.val*p.R^2)
      ((step (four S n4 σ ρ c).rows s.1.val)^[t] s.2)) :
    ∃ q : ℕ, 1 ≤ q ∧ |(four S n4 σ ρ false).Y (s.1.val*p.R^2) s.2 - q| < 1/64 := by
  have rp : 0 < p.R := by linarith
  set B := s.1.val*p.R^2 with hB
  set w := s.2
  have bp : 0 < B := by linarith
  have L (c : Bool) {t : ℕ} (h : t ≤ T) : (four S n4 σ ρ c).Large B w t :=
    (four S n4 σ ρ c).oriented good gp rp big
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
        (four S n4 σ ρ c).freq.2.2.2.le) (sq_nonneg _)).trans time)
  obtain ⟨t0, p0, h0, n0⟩ := H false
  obtain ⟨t1, p1, h1, n1⟩ := H true
  set Y0 := (four S n4 σ ρ false).Y B w
  have y0 : 0 ≤ Y0 := (L false h0).hy
  have ha : ¬ Away Y0 := fun a => (four S n4 σ ρ false).far_miss (L false h0) hB rfl a n0
  set j := ⌊Y0⌋₊
  have jl : (j:ℝ) ≤ Y0 := Nat.floor_le y0
  have ju : Y0 < j+1 := Nat.lt_floor_add_one Y0
  have hn : Y0 < j + 1/64 ∨ j+1-1/64 < Y0 := by
    by_contra! h
    exact ha ⟨j, by rw [abs_of_nonneg y0]; exact h.1, by rw [abs_of_nonneg y0]; exact h.2⟩
  rcases hn with hn|hn
  rotate_left
  · refine ⟨j+1, by omega, ?_⟩
    rw [abs_lt]; push_cast; constructor <;> linarith
  by_cases j1 : 1 ≤ j
  · refine ⟨j, j1, ?_⟩
    rw [abs_lt]; constructor <;> linarith
  have jz : j = 0 := by omega
  rw [jz] at hn
  push_cast at hn
  have small : Y0 < 1/8 := by linarith
  let D := four S n4 σ ρ false
  let E := four S n4 σ ρ true
  rcases (far_split (u := swing (B*D.k) (D.H B w) (D.Y B w))
    (E.launch_weight (L true h1)) (Real.sigmoid_le_one _)).imp far_away far_away with e|e
  · refine absurd n0 (D.tiny_miss p0 gp ra (L false h0) hB good small ?_)
    rw [Family.moveY _ rp bp hB, show D.c = 0 from rfl, zero_mul, neg_zero, add_zero]
    exact e
  · refine absurd n1 (E.tiny_miss p1 gp ra (L true h1) hB good small ?_)
    rw [Family.moveY _ rp bp hB, show E.c = 1/2 from rfl]
    exact e

lemma single_eq (i : Fin p.d) (x : ℝ) :
    EuclideanSpace.single i x = x • EuclideanSpace.single i (1:ℝ) := by
  ext j; simp

lemma slope_cont : Continuous slope :=
  continuous_const.div (by fun_prop) (fun ρ => by positivity)

lemma vec_cont (f : Frame p) {a b c d : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun ρ => f.vec (a ρ) (b ρ) (c ρ) (d ρ)) := by
  have hs (i : Fin p.d) : Continuous (fun x : ℝ => EuclideanSpace.single i x) := by
    rw [show (fun x : ℝ => EuclideanSpace.single i x) =
      fun x => x • EuclideanSpace.single i (1:ℝ) from funext (single_eq i)]
    fun_prop
  unfold Frame.vec
  simp only [Fin.sum_univ_four]
  exact ((((hs _).comp (continuous_const.mul ha)).add ((hs _).comp (continuous_const.mul hb))).add
    ((hs _).comp (continuous_const.mul hc))).add ((hs _).comp (continuous_const.mul hd))

lemma four_cont (S : Shape p) (n4 : 4 ≤ (p.d:ℕ)) (σ : Sign) (c : Bool) :
    Continuous (fun ρ => (four S n4 σ ρ c).rows) := by
  apply continuous_pi
  intro j
  show Continuous fun ρ => S.G.rows (four S n4 σ ρ c).A (four S n4 σ ρ c).C
    (four S n4 σ ρ c).rare (four S n4 σ ρ c).launch j
  unfold Groups.rows
  have sa := slope_cont
  rcases S.G.idx.symm j with x|x|x|x <;>
    simp only [Sum.elim_inl, Sum.elim_inr, four, Family.A, Family.C, Family.rare, Family.launch,
      Family.b, Family.q]
  · exact vec_cont _ continuous_const (sa.mul continuous_const) continuous_const continuous_const
  · exact vec_cont _ continuous_const (sa.mul continuous_const).neg continuous_const
      continuous_const
  · exact continuous_const
  · exact vec_cont _ continuous_const ((continuous_const.mul sa).mul continuous_const).neg
      continuous_const ((Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_const.mul sa).pow 2))).mul continuous_const)

def ystar (S : Shape p) (n4 : 4 ≤ (p.d:ℕ)) (s : Seed p) (σ : Sign) : ℝ :=
  p.R * (signFrame n4 σ).coord s.2 1 / (s.1.val*p.R^2*S.G.m*(1/8))

lemma Y_eq (S : Shape p) (n4 : 4 ≤ (p.d:ℕ)) (rp : 0 < p.R) (s : Seed p) (σ : Sign) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (1:ℝ) 2) :
    (four S n4 σ ρ false).Y (s.1.val*p.R^2) s.2 = ystar S n4 s σ * ρ := by
  have e : max 1 (min ρ 2) = ρ := by rw [min_eq_left hρ.2, max_eq_right hρ.1]
  change p.R * (signFrame n4 σ).coord s.2 1 / (s.1.val*p.R^2*S.G.m*slope ρ) = _
  rw [slope, e, ystar]
  have : 0 < ρ := by linarith [hρ.1]
  have hη : 0 < s.1.val := s.1.property
  have mp : 0 < S.G.m := lt_of_lt_of_le (by norm_num) S.mass
  field_simp

def window (S : Shape p) (n4 : 4 ≤ (p.d:ℕ)) (s : Seed p) (σ : Sign) : Set ℝ :=
  ⋃ q ∈ Finset.Ico 1 ⌈4*ystar S n4 s σ⌉₊, {ρ | |ystar S n4 s σ * ρ - q| < 1/64}

lemma window_meas (S : Shape p) (n4 : 4 ≤ (p.d:ℕ)) (s : Seed p) (σ : Sign) :
    MeasurableSet (window S n4 s σ) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_lt (by fun_prop) measurable_const

lemma window_small' (y : ℝ) :
    volume (⋃ q ∈ Finset.Ico 1 ⌈4*y⌉₊, {ρ : ℝ | |y * ρ - q| < 1/64}) ≤ ENNReal.ofReal (1/8) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  rcases le_or_gt y 0 with hy|hy
  · rw [Nat.ceil_eq_zero.mpr (by linarith)]
    simp
  have e (q : ℕ) : {ρ : ℝ | |y*ρ - q| < 1/64} = Set.Ioo ((q-1/64)/y) ((q+1/64)/y) := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_lt, div_lt_iff₀ hy, lt_div_iff₀ hy]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have h1 : 1 ≤ ⌈4*y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hc : ((⌈4*y⌉₊ - 1 : ℕ) : ℝ) ≤ 4*y := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4*y by linarith)
    push_cast [Nat.cast_sub h1]
    linarith
  calc ∑ q ∈ Finset.Ico 1 ⌈4*y⌉₊, volume {ρ : ℝ | |y*ρ - q| < 1/64}
      = ∑ q ∈ Finset.Ico 1 ⌈4*y⌉₊, ENNReal.ofReal (1/(32*y)) :=
        Finset.sum_congr rfl fun q _ => by
          rw [e, Real.volume_Ioo]; congr 1; field_simp; ring
    _ = ENNReal.ofReal ((⌈4*y⌉₊ - 1 : ℕ) * (1/(32*y))) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (1/8) := ENNReal.ofReal_le_ofReal (by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)

lemma window_small (S : Shape p) (n4 : 4 ≤ (p.d:ℕ)) (s : Seed p) (σ : Sign) :
    volume (window S n4 s σ) ≤ ENNReal.ofReal (1/8) := window_small' _

lemma in_window (S : Shape p) (n4 : 4 ≤ (p.d:ℕ)) (rp : 0 < p.R) (s : Seed p) (σ : Sign) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (1:ℝ) 2)
    (h : ∃ q : ℕ, 1 ≤ q ∧ |(four S n4 σ ρ false).Y (s.1.val*p.R^2) s.2 - q| < 1/64) :
    ρ ∈ window S n4 s σ := by
  obtain ⟨q, q1, hq⟩ := h
  rw [Y_eq S n4 rp s σ hρ] at hq
  set y := ystar S n4 s σ
  have ⟨l, u⟩ := abs_lt.mp hq
  have q1' : (1:ℝ) ≤ q := by exact_mod_cast q1
  have yp : 0 < y := by
    by_contra! h
    nlinarith [hρ.1]
  have yr : y*ρ ≤ 2*y := by nlinarith [hρ.2]
  exact Set.mem_iUnion₂.mpr ⟨q, Finset.mem_Ico.mpr ⟨q1, Nat.lt_ceil.mpr (by linarith)⟩, hq⟩

lemma average {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Sign → ι → Set (Ω × ℝ)) (hE : ∀ σ i, MeasurableSet (E σ i))
    (card : Fintype.card ι ≤ 3) (W : Ω → Sign → Set ℝ) (hW : ∀ s σ, MeasurableSet (W s σ))
    (small : ∀ s σ, volume (W s σ) ≤ ENNReal.ofReal (1/8)) (G : Ω → Sign → Prop)
    (three : ∀ s, ∃ F : Fin 3 → Sign, Function.Injective F ∧ ∀ t, G s (F t))
    (cover : ∀ s σ, G s σ → ∀ ρ ∈ Set.Icc (1:ℝ) 2, ρ ∉ W s σ → ∃ i, (s, ρ) ∈ E σ i) :
    ∃ σ i ρ, ENNReal.ofReal (1/512) ≤ μ {s | (s, ρ) ∈ E σ i} := by
  by_contra! good
  let g (σ : Sign) (i : ι) (s : Ω) (ρ : ℝ) : ℝ≥0∞ := (E σ i).indicator 1 (s, ρ)
  have gm (σ : Sign) (i : ι) : Measurable (Function.uncurry (g σ i)) :=
    measurable_one.indicator (hE σ i)
  let ν := volume.restrict (Set.Icc (1:ℝ) 2)
  have each (s : Ω) (σ : Sign) (hg : G s σ) :
      ENNReal.ofReal (7/8) ≤ ∑ i, ∫⁻ ρ, g σ i s ρ ∂ν := by
    rw [← lintegral_finsetSum _ (fun i _ => ?_)]
    rotate_left
    · exact (gm σ i).comp (f := fun ρ : ℝ => (s, ρ)) measurable_prodMk_left
    calc ENNReal.ofReal (7/8) ≤ volume (Set.Icc (1:ℝ) 2) - volume (W s σ) := by
          rw [Real.volume_Icc, show (7/8:ℝ) = (2-1) - 1/8 by norm_num,
            ENNReal.ofReal_sub _ (by norm_num)]
          exact tsub_le_tsub_left (small s σ) _
      _ ≤ volume (Set.Icc (1:ℝ) 2 \ W s σ) := le_measure_sdiff
      _ = ∫⁻ _ in Set.Icc (1:ℝ) 2 \ W s σ, 1 := (setLIntegral_one _).symm
      _ ≤ ∫⁻ ρ in Set.Icc (1:ℝ) 2 \ W s σ, ∑ i, g σ i s ρ := by
          refine setLIntegral_mono' (measurableSet_Icc.diff (hW s σ)) fun ρ hρ => ?_
          obtain ⟨i, hi⟩ := cover s σ hg ρ hρ.1 hρ.2
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ i))
          simp only [g, Set.indicator_of_mem hi, Pi.one_apply, le_refl]
      _ ≤ _ := lintegral_mono_set Set.sdiff_subset
  have lower : ENNReal.ofReal (21/8) ≤ ∫⁻ s, ∑ σ, ∑ i, ∫⁻ ρ, g σ i s ρ ∂ν ∂μ := by
    calc ENNReal.ofReal (21/8) = ∫⁻ _, ENNReal.ofReal (21/8) ∂μ := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ _ := lintegral_mono fun s => by
          obtain ⟨F, inj, hF⟩ := three s
          calc ENNReal.ofReal (21/8) = ∑ _t : Fin 3, ENNReal.ofReal (7/8) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num)]
                norm_num
            _ ≤ ∑ t : Fin 3, ∑ i, ∫⁻ ρ, g (F t) i s ρ ∂ν :=
                Finset.sum_le_sum fun t _ => each s (F t) (hF t)
            _ = ∑ σ ∈ Finset.univ.image F, ∑ i, ∫⁻ ρ, g σ i s ρ ∂ν := by
                rw [Finset.sum_image fun a _ b _ e => inj e]
            _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have upper : ∫⁻ s, ∑ σ, ∑ i, ∫⁻ ρ, g σ i s ρ ∂ν ∂μ ≤ ENNReal.ofReal (9/4) := by
    rw [lintegral_finsetSum _ (fun σ _ => ?_)]
    rotate_left
    · exact Finset.measurable_sum _ fun i _ => (gm σ i).lintegral_prod_right'
    calc ∑ σ, ∫⁻ s, ∑ i, ∫⁻ ρ, g σ i s ρ ∂ν ∂μ
        ≤ ∑ _σ : Sign, ∑ _i : ι, ENNReal.ofReal (1/512) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [lintegral_finsetSum _ (fun i _ => ?_)]
          rotate_left
          · exact (gm σ i).lintegral_prod_right'
          refine Finset.sum_le_sum fun i _ => ?_
          rw [lintegral_lintegral_swap (gm σ i).aemeasurable]
          calc ∫⁻ ρ, ∫⁻ s, g σ i s ρ ∂μ ∂ν = ∫⁻ ρ, μ {s | (s, ρ) ∈ E σ i} ∂ν :=
                lintegral_congr fun ρ =>
                  lintegral_indicator_one (measurable_prodMk_right (hE σ i))
            _ ≤ ∫⁻ _, ENNReal.ofReal (1/512) ∂ν := lintegral_mono fun ρ => (good σ i ρ).le
            _ = ENNReal.ofReal (1/512) := by
                rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
      _ ≤ ENNReal.ofReal (9/4) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, signs,
            nsmul_eq_mul, nsmul_eq_mul]
          have c3 : (Fintype.card ι : ℝ≥0∞) ≤ 3 := by exact_mod_cast card
          calc ((384:ℕ):ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞) * ENNReal.ofReal (1/512))
              ≤ 384 * (3 * ENNReal.ofReal (1/512)) := by gcongr; norm_num
            _ = ENNReal.ofReal (9/4) := by
                rw [← mul_assoc, show (384:ℝ≥0∞)*3 = ENNReal.ofReal 1152 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num)]
                norm_num
  have h := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (lower.trans upper)
  norm_num at h

end

end LongTails.Proofs.RandomLower
