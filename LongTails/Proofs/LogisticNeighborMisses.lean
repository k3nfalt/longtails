import LongTails.Algorithms.LogisticTargetLoss
import LongTails.Proofs.LogisticNeighborDistance
import LongTails.Proofs.SeparableLogisticCriticalGeometry
import LongTails.Proofs.SeparableLogisticFeasibleTimes
import LongTails.Proofs.SeparableLogisticBinomialCount
import LongTails.Proofs.SeparableLogisticCoverage

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticBinomialCount
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.LogisticNeighborDistance
open scoped RealInnerProductSpace

namespace LongTails.Proofs.LogisticNeighborMisses

noncomputable def rankCount (p : Params) : ℕ :=
  let κ := (p.R/p.γ)^2
  let K := ⌊Real.log (4*κ/p.ε)/Real.log 2⌋₊+1
  ⌈4*p.n*κ⌉₊+(∑ i ∈ Finset.range (⌊κ⌋₊+2), K.choose i)+1

noncomputable def rankStep (p : Params) : ℝ :=
  32*(p.R/p.γ)^2*rankCount p/p.ε^2/p.R^2

noncomputable def sampleCount (p : Params) : ℕ :=
  let κ := (p.R/p.γ)^2
  let K := ⌊Real.log (4*κ/p.ε)/Real.log (1+1/(2*κ))⌋₊+1
  (⌊4*p.n*κ⌋₊+1)*(K+1)^(p.n : ℕ)

noncomputable def sampleRate (p : Params) : ℝ :=
  256*((p.R/p.γ)^2)^3*sampleCount p/p.ε^3/p.R^2

section Rows

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma interval_energy (x : ι → E) {B : ℝ} (hB : 0 < B) (hx : ∀ i, ‖x i‖ ≤ 1) {a b : ℕ}
    (hab : a ≤ b) :
    ‖point x B b‖^2-‖point x B a‖^2 ≤
      (total x B b-total x B a)^2+2*(Fintype.card ι : ℝ)*((b : ℝ)-a)/B := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    let d := ∑ i, weight x B b i • x i
    let s := ∑ i, weight x B b i
    have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Real.sigmoid_nonneg _
    have hp : point x B (b+1) = point x B b+d := rfl
    have hd : ‖d‖ ≤ s := by
      have h := norm_diff_le x B hx (Nat.le_succ b)
      rwa [Nat.succ_eq_add_one, hp, add_sub_cancel_left, total_succ, add_sub_cancel_left] at h
    have hi : B*⟪point x B b, d⟫ ≤ (Fintype.card ι : ℝ) := by
      have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        SeparableLogisticMass.logistic_work (B*⟪point x B b, x i⟫)
      simpa [d, weight, inner_sum, real_inner_smul_right, Finset.mul_sum, mul_comm,
        mul_left_comm, mul_assoc] using hh
    have hw : 2*⟪point x B b, d⟫ ≤ 2*(Fintype.card ι : ℝ)/B := by
      rw [le_div_iff₀ hB]; linarith only [hi]
    have split : 2*(Fintype.card ι : ℝ)*(((b+1 : ℕ) : ℝ)-a)/B =
        2*(Fintype.card ι : ℝ)*((b : ℝ)-a)/B+2*(Fintype.card ι : ℝ)/B := by push_cast; ring
    have mono := sub_nonneg.mpr (total_mono x B hab)
    rw [hp, norm_add_sq_real, total_succ, split]
    change _ ≤ (total x B b+s-total x B a)^2+_
    nlinarith only [ih, hw, pow_le_pow_left₀ (norm_nonneg d) hd 2, mul_nonneg mono hs]

structure Moves (x : ι → E) (u : E) (B g δ : ℝ) (t j : ℕ) (W : ℝ) where
  sum : E
  energy : ‖sum‖^2 ≤ (1+δ)*j
  progress : g*j ≤ ⟪u, sum⟫
  order : ∀ i, W*⟪sum, x i⟫ ≤ ⟪point x B t, x i⟫

noncomputable def Moves.extend {x : ι → E} {u : E} {B g δ W m : ℝ} {a b j N : ℕ}
    (P : Moves x u B g δ a j W) (hB : 0 < B) (hx : ∀ i, ‖x i‖ ≤ 1) (hs : ∀ i, g ≤ ⟪u, x i⟫)
    (hm : 0 < m) (hab : a ≤ b) (hb : b ≤ N) (feas : ∀ i, 0 ≤ ⟪point x B a, x i⟫)
    (hlow : m ≤ total x B b-total x B a) (hW : total x B b-total x B a ≤ W)
    (work : 2*(Fintype.card ι : ℝ)*N/B ≤ δ*m^2) (hδ : 0 ≤ δ) :
    Moves x u B g δ b (j+1) (total x B b-total x B a) := by
  let V := total x B b-total x B a
  let c := fun i => coeff x B b i-coeff x B a i
  let d := ∑ i, c i • x i
  have hV : 0 < V := hm.trans_le hlow
  have hc (i) : 0 ≤ c i := sub_nonneg.mpr (coeff_mono x B i hab)
  have hsum : ∑ i, c i = V := Finset.sum_sub_distrib _ _
  have hp : point x B b = point x B a+d := (point_interval x B a b).symm
  have order (i) : V*⟪P.sum, x i⟫ ≤ ⟪point x B a, x i⟫ := by
    by_cases h : 0 ≤ ⟪P.sum, x i⟫
    · exact (mul_le_mul_of_nonneg_right hW h).trans (P.order i)
    · exact (mul_nonpos_of_nonneg_of_nonpos hV.le (le_of_not_ge h)).trans (feas i)
  refine ⟨P.sum+V⁻¹ • d, ?_, ?_, ?_⟩
  · have hin : V*⟪P.sum, d⟫ ≤ ⟪point x B a, d⟫ := by
      simp only [d, inner_sum, real_inner_smul_right, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith only [mul_le_mul_of_nonneg_left (order i) (hc i)]
    have hen := interval_energy x hB hx hab
    rw [hp, norm_add_sq_real] at hen
    have hlen : 2*(Fintype.card ι : ℝ)*((b : ℝ)-a)/B ≤ δ*V^2 := by
      have hN : (b : ℝ)-a ≤ N := by
        have : (b : ℝ) ≤ N := by exact_mod_cast hb
        linarith only [this, Nat.cast_nonneg (α := ℝ) a]
      calc
        _ ≤ 2*(Fintype.card ι : ℝ)*N/B := by gcongr
        _ ≤ δ*m^2 := work
        _ ≤ _ := by gcongr
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hV), mul_pow]
    have key : 2*(V⁻¹*⟪P.sum, d⟫)+V⁻¹^2*‖d‖^2 ≤ 1+δ := by
      have e : 2*(V⁻¹*⟪P.sum, d⟫)+V⁻¹^2*‖d‖^2 = (2*(V*⟪P.sum, d⟫)+‖d‖^2)/V^2 := by field_simp
      rw [e, div_le_iff₀ (by positivity)]
      change _ ≤ V^2+_ at hen
      linarith only [hen, hin, hlen]
    push_cast
    linarith only [P.energy, key]
  · have hd : g*V ≤ ⟪u, d⟫ := by
      rw [← hsum, Finset.mul_sum]
      simp only [d, inner_sum, real_inner_smul_right]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith only [mul_le_mul_of_nonneg_left (hs i) (hc i)]
    have hq : g ≤ V⁻¹*⟪u, d⟫ := by rw [le_inv_mul_iff₀ hV]; linarith only [hd]
    rw [inner_add_right, real_inner_smul_right]; push_cast
    linarith only [P.progress, hq]
  · intro i
    change V*⟪P.sum+V⁻¹ • d, x i⟫ ≤ _
    rw [hp, inner_add_left, inner_add_left, real_inner_smul_left, mul_add, ← mul_assoc,
      mul_inv_cancel₀ hV.ne', one_mul]
    linarith only [order i]

lemma labels (x : ι → E) (u : E) {B g δ m : ℝ} (hB : 0 < B) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hs : ∀ i, g ≤ ⟪u, x i⟫) (hu : ‖u‖ = 1) (hg : 0 ≤ g) (hm : 0 < m) (hδ : 0 ≤ δ) {N F d : ℕ}
    (work : 2*(Fintype.card ι : ℝ)*N/B ≤ δ*m^2) (hd : 1+δ < g^2*((d : ℝ)+1))
    (hmass : ∀ t < N, m ≤ ∑ i, weight x B t i) (σ : ℕ → ℕ) (hσ : StrictMono σ) (hN : σ F ≤ N)
    (feas : ∀ k ≤ F, ∀ i, 0 ≤ ⟪point x B (σ k), x i⟫) (k r j s l : ℕ) (W : ℝ)
    (P : Moves x u B g δ (σ s) j W) (hj : j+r = d) (hW : 2^k*m ≤ W) (hend : s+l ≤ F)
    (hcap : total x B (σ (s+l))-total x B (σ s) < 2^k*m) :
    l+1 ≤ volume k r := by
  let S := fun a => total x B (σ a)
  have mono : Monotone S := fun i j hij => total_mono x B (hσ.monotone hij)
  have first (s : ℕ) (hs : s < F) : m ≤ S (s+1)-S s := by
    have hst := hσ (show s < s+1 by omega)
    have hh := total_mono x B (Nat.succ_le_of_lt hst)
    rw [total_succ] at hh
    have hl := (hσ.monotone (show s+1 ≤ F by omega)).trans hN
    dsimp only [S]; linarith only [hh, hmass _ (hst.trans_le hl)]
  induction k generalizing r j s l W with
  | zero =>
    have : l = 0 := by
      by_contra! h
      have h₁ := first s (by omega)
      have h₂ := mono (show s+1 ≤ s+l by omega)
      change S (s+l)-S s < 2^0*m at hcap
      linarith only [h₁, h₂, hcap]
    have := positive 0 r
    omega
  | succ k ih =>
    let A := 2^k*m
    have hA : 0 < A := by positivity
    have two : (2:ℝ)^(k+1)*m = 2*A := by dsimp only [A]; ring
    rw [two] at hcap hW
    by_cases cut : A ≤ S (s+l)-S s
    · obtain ⟨i, hi, left, right⟩ := crossing S s l hA cut
      have hb : s+(i+1) ≤ s+l := by omega
      have hM := first s (by omega)
      have hgrow := mono (show s+1 ≤ s+(i+1) by omega)
      have hpre := mono hb
      change S (s+l)-S s < 2*A at hcap
      let P' := P.extend hB hx hs hm (hσ.monotone (show s ≤ s+(i+1) by omega))
        ((hσ.monotone (hb.trans hend)).trans hN) (feas s (by omega))
        (show m ≤ S (s+(i+1))-S s by linarith only [hM, hgrow])
        (show S (s+(i+1))-S s ≤ W by linarith only [hpre, hcap, hW]) work hδ
      cases r with
      | zero =>
        exfalso
        have hp := P'.progress
        have he := P'.energy
        have hn := real_inner_le_norm u P'.sum
        rw [hu, one_mul] at hn
        have hj' : ((j+1 : ℕ) : ℝ) = (d : ℝ)+1 := by rw [← hj]; push_cast; ring
        rw [hj'] at hp he
        have sq := pow_le_pow_left₀ (by positivity) (hp.trans hn) 2
        have dp : 0 < (d : ℝ)+1 := by positivity
        nlinarith only [sq.trans he, mul_lt_mul_of_pos_right hd dp]
      | succ r =>
        have h₁ := ih (r+1) j s i W P hj (by linarith only [hW, hA]) (by omega) left
        have h₂ := ih r (j+1) (s+(i+1)) (l-(i+1)) _ P' (by omega) right (by omega) (by
          rw [show s+(i+1)+(l-(i+1)) = s+l by omega]
          change S (s+l)-S (s+(i+1)) < A
          linarith only [hcap, right])
        rw [pascal]; omega
    · have h := ih r j s l W P hj (by linarith only [hW, hA]) hend (lt_of_not_ge cut)
      cases r with
      | zero => simpa [volume] using h
      | succ r => rw [pascal]; omega

variable [DecidableEq ι]

lemma active_rows (x : ι → E) {B θ g m U : ℝ} (u : E) (hx : ∀ i, ‖x i‖ ≤ 1) (hu : ‖u‖ = 1)
    (hs : ∀ i, g ≤ ⟪u, x i⟫) (hg : 0 < g) (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m) {K N : ℕ}
    (hmass : ∀ t < N, m ≤ ∑ i, weight x B t i) (hsize : (Fintype.card ι : ℝ)*θ < m)
    (hcap : 1/(B*θ) ≤ g^2*m/4)
    (hrest : total x B N*((Fintype.card ι : ℝ)*N*θ) ≤ g^2*m^2/4)
    (hU : total x B N ≤ U) (hgrow : U < (1+g^2/2)^K*m) (r : ℕ) (A : Finset ι) (a : ℕ)
    (hA : A.card ≤ r) (hend : a+(K+1)^r ≤ N)
    (feas : ∀ t, a ≤ t → t < a+(K+1)^r → ∀ i, 0 ≤ ⟪point x B t, x i⟫)
    (hact : ∀ t, a ≤ t → t < a+(K+1)^r → touch x B θ t ⊆ A) : False := by
  induction r generalizing A a with
  | zero =>
    rw [pow_zero] at hend hact
    have empty : touch x B θ a = ∅ := Finset.subset_empty.mp
      ((hact a le_rfl (by omega)).trans (Finset.card_eq_zero.mp (Nat.le_zero.mp hA)).subset)
    have small (i : ι) : weight x B a i ≤ θ := by
      by_contra! h
      have : i ∈ touch x B θ a := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h.le⟩
      simp [empty] at this
    have sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => small i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
    linarith only [sum, hmass a (by omega), hsize]
  | succ r ih =>
    let P := (K+1)^r
    have hP : 0 < P := by positivity
    have he : (K+1)^(r+1) = (K+1)*P := by dsimp only [P]; ring
    rw [he] at hend feas hact
    have long : 0 < (K+1)*P := by positivity
    obtain ⟨k, hk, i, hi, quiet⟩ := missing_block x u hx hu hs hg hB hθ hm hP hend A
      (feas a le_rfl (by omega)) hact (hmass a (by omega)) hcap hrest (hU.trans_lt hgrow)
    have inside : k*P+P ≤ (K+1)*P := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right P (Nat.succ_le_of_lt hk)
    apply ih (A.erase i) (a+k*P) (by rw [Finset.card_erase_of_mem hi]; omega)
      (by change a+k*P+P ≤ N; omega)
    · intro t h₁ h₂
      change t < a+k*P+P at h₂
      exact feas t (by omega) (by omega)
    · intro t h₁ h₂ v hv
      change t < a+k*P+P at h₂
      refine Finset.mem_erase.mpr ⟨?_, hact t (by omega) (by omega) hv⟩
      rintro rfl
      apply quiet (t-(a+k*P)) (by omega)
      rwa [show a+k*P+(t-(a+k*P)) = t by omega]

omit [DecidableEq ι] in
lemma feasible_interval (x : ι → E) {B : ℝ} (hB : 0 ≤ B) (J P : ℕ)
    (h : 2*total x B (J*P) < J) :
    ∃ j < J, ∀ t, j*P ≤ t → t < j*P+P → ∀ i, 0 ≤ ⟪point x B t, x i⟫ := by
  by_contra! bad
  have grow (j : ℕ) (hj : j ≤ J) : (j : ℝ)/2 ≤ total x B (j*P) := by
    induction j with
    | zero => simp [total, coeff]
    | succ j ih =>
      obtain ⟨t, h₁, h₂, i, hi⟩ := bad j (by omega)
      have half : 1/2 ≤ weight x B t i := by
        have hh := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB hi.le))
        simpa only [weight, Real.sigmoid_zero, one_div] using hh
      have single := Finset.single_le_sum (f := weight x B t) (fun _ _ => Real.sigmoid_nonneg _)
        (Finset.mem_univ i)
      have m₁ := total_mono x B h₁
      have m₂ := total_mono x B (show t+1 ≤ (j+1)*P by rw [Nat.succ_mul]; omega)
      rw [total_succ] at m₂
      push_cast
      linarith only [ih (by omega), half, single, m₁, m₂]
  linarith only [grow J le_rfl, h]

end Rows

variable {p : Params}

lemma lt_growth {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    a < b^(⌊Real.log a/Real.log b⌋₊+1) := by
  have h := Nat.lt_floor_add_one (Real.log a/Real.log b)
  rw [div_lt_iff₀ (Real.log_pos hb)] at h
  rw [← Real.log_lt_log_iff ha (by positivity), Real.log_pow]
  exact_mod_cast h

lemma few_rows (hε : 0 < p.ε) (hu : p.ε < 1) (fine : (p.n : ℝ) < 1/Real.sqrt p.ε) :
    (p.n : ℝ)*p.ε/2 ≤ 1/2 := by
  have root := Real.sqrt_pos.mpr hε
  have small : Real.sqrt p.ε ≤ 1 := Real.sqrt_le_one.mpr hu.le
  have h := (lt_div_iff₀ root).mp fine
  have sq : Real.sqrt p.ε^2 = p.ε := Real.sq_sqrt hε.le
  nlinarith only [h, small, sq, root, mul_le_mul_of_nonneg_right h.le root.le]

lemma weight_before (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1)
    (hm : (p.n : ℝ)*p.ε/2 ≤ 1/2) {h : ℝ} (hh : 4/p.ε ≤ h) (N : ℕ)
    (miss : ∀ t < N, p.ε < loss D.val ((step D.val (h/p.R^2))^[t] 0)) :
    (∀ t < N, (p.n : ℝ)*p.ε/2 ≤ ∑ i, weight (row D.val) (h/p.n) t i) ∧
      total (row D.val) (h/p.n) N ≤ 2*p.n*(p.R/p.γ)^2 := by
  have hR := radius_pos D hγ
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hp : 0 < h := (by positivity : 0 < 4/p.ε).trans_le hh
  let x := row D.val
  have hr (i) : signed D.val i = p.R • x i := by simp [x, row, smul_smul, hR.ne']
  have heta : h/p.n*(p.n : ℝ)/p.R^2 = h/p.R^2 := by field_simp
  have same (t : ℕ) : ∑ i, weight x (h/p.n) t i =
      (p.n : ℝ)*SeparableLogisticComparator.mass D.val ((step D.val (h/p.R^2))^[t] 0) := by
    rw [← heta, SeparableLogisticNormalization.path_scaled D.val x hR.ne' hr,
      SeparableLogisticComparator.mass]
    simp_rw [SeparableLogisticNormalization.score_scaled D.val x hR.ne' hr]
    unfold weight; field_simp
  constructor
  · intro t ht
    have h := mass_lower D.val _ (miss t ht)
    rw [min_eq_right hm] at h
    exact h.trans_eq (same t).symm
  · let l := Real.log (1/p.ε)
    have hl₀ : 0 ≤ l := Real.log_nonneg ((one_le_div hε).mpr hu.le)
    have hl : l/h ≤ 1/4 := by
      rw [div_le_iff₀ hp]
      have := Real.log_le_sub_one_of_pos (show 0 < 1/p.ε by positivity)
      rw [show 4/p.ε = 4*(1/p.ε) by ring] at hh
      linarith only [this, hh]
    have bound := weight_bound D hγ hp hl₀ N fun t ht => (term_log hε).trans (miss t ht).le
    have sum : total x (h/p.n) N =
        (p.n : ℝ)*∑ t ∈ Finset.range N,
          SeparableLogisticComparator.mass D.val ((step D.val (h/p.R^2))^[t] 0) := by
      rw [Finset.mul_sum]; simp_rw [← same]
      unfold total coeff; rw [Finset.sum_comm]
    rw [sum]
    have ratio : (1+l/h)^2 ≤ 2 := by nlinarith only [hl, div_nonneg hl₀ hp.le]
    calc
      _ ≤ (p.n : ℝ)*((p.R/p.γ)^2*(1+l/h)^2) := mul_le_mul_of_nonneg_left bound hn.le
      _ ≤ (p.n : ℝ)*((p.R/p.γ)^2*2) := by gcongr
      _ = _ := by ring

lemma row_separator (D : Instance p) (hγ : 0 < p.γ) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ/p.R ≤ ⟪u, row D.val i⟫ := by
  obtain ⟨u, hu, hs⟩ := max_separator D
  refine ⟨u, hu, fun i => ?_⟩
  rw [row, real_inner_smul_right, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hs i) (inv_nonneg.mpr (radius_pos D hγ).le)

lemma rank_hit (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1)
    (hm' : (p.n : ℝ)*p.ε/2 ≤ 1/2) (hκ : 1 ≤ (p.R/p.γ)^2) :
    0 < rankStep p ∧ ∃ j ≤ rankCount p, loss D.val ((step D.val (rankStep p))^[j] 0) ≤ p.ε := by
  have hR := radius_pos D hγ
  have hn : 1 ≤ (p.n : ℝ) := by exact_mod_cast p.n.pos
  let κ := (p.R/p.γ)^2
  have hk : 0 < κ := by positivity
  let N := rankCount p
  let m := (p.n : ℝ)*p.ε/2
  let h := 32*κ*N/p.ε^2
  let B := h/p.n
  let K := ⌊Real.log (4*κ/p.ε)/Real.log 2⌋₊+1
  let d := ⌊κ⌋₊+1
  let V := volume K d
  have hN : N = ⌈4*(p.n : ℝ)*κ⌉₊+V+1 := rfl
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm : 0 < m := by positivity
  have hp : 0 < h := by positivity
  have hB : 0 < B := by positivity
  refine ⟨by change 0 < h/p.R^2; positivity, ?_⟩
  by_contra! miss
  have big : 4/p.ε ≤ h := by
    dsimp only [h]
    rw [div_le_div_iff₀ hε (by positivity)]
    have hkN : 1 ≤ κ*N := one_le_mul_of_one_le_of_one_le hκ hN1
    nlinarith only [mul_le_mul_of_nonneg_right hkN hε.le, mul_le_mul_of_nonneg_left hu.le hε.le, hε]
  obtain ⟨hmass, htotal⟩ := weight_before D hγ hε hu hm' big N fun t ht => miss t ht.le
  obtain ⟨u, hu₁, hs⟩ := row_separator D hγ
  let x := row D.val
  have hx := row_norm D hR
  change total x B N ≤ 2*p.n*κ at htotal
  have count : 2*total x B N+(V : ℝ) < N := by
    have e : (N : ℝ) = ⌈4*(p.n : ℝ)*κ⌉₊+V+1 := by exact_mod_cast hN
    linarith only [htotal, e, Nat.le_ceil (4*(p.n : ℝ)*κ)]
  obtain ⟨σ, hσ, hend, feas⟩ := SeparableLogisticFeasibleTimes.selected x hB.le N V count
  have top : 2*(p.n : ℝ)*κ < 2^K*m := by
    have h := lt_growth (show 0 < 4*κ/p.ε by positivity) (by norm_num : (1:ℝ) < 2)
    have e : 2*(p.n : ℝ)*κ = 4*κ/p.ε*m := by dsimp only [m]; field_simp; ring
    rw [e]; exact mul_lt_mul_of_pos_right h hm
  have start : 0 ≤ total x B (σ 0) := Finset.sum_nonneg fun i _ => coeff_nonneg x B _ i
  have finish := (total_mono x B hend).trans htotal
  have hg2 : (p.γ/p.R)^2*κ = 1 := by dsimp only [κ]; field_simp
  let P : Moves x u B (p.γ/p.R) (1/(4*κ)) (σ 0) 0 (2^K*m) :=
    ⟨0, by simp, by simp, fun i => by simpa using feas 0 (Nat.zero_le _) i⟩
  have small := labels x u hB hx hs hu₁ (by positivity) hm (by positivity : 0 ≤ 1/(4*κ))
    (N := N) (F := V) (d := d) (by
      rw [Fintype.card_fin]; apply le_of_eq
      dsimp only [B, h, m]; field_simp; ring) (by
      have fl := Nat.lt_floor_add_one κ
      have q : 1/(4*κ) ≤ 1/4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; change 1 ≤ κ at hκ; linarith only [hκ]
      have hd : κ+1 < (d : ℝ)+1 := by dsimp only [d]; push_cast; linarith only [fl]
      have gp : 0 < (p.γ/p.R)^2 := by positivity
      have e : (p.γ/p.R)^2*(κ+1/4) = 1+1/(4*κ) := by
        have : (p.γ/p.R)^2 = 1/κ := (eq_div_iff hk.ne').mpr hg2
        rw [this]; field_simp
      rw [← e]
      exact mul_lt_mul_of_pos_left (by linarith only [hd]) gp)
    hmass σ hσ hend feas K d 0 0 V (2^K*m) P (by omega) le_rfl (by omega) (by
      rw [Nat.zero_add]
      linarith only [start, finish, top])
  change V+1 ≤ V at small
  omega

lemma sample_hit (D : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (hu : p.ε < 1)
    (hm' : (p.n : ℝ)*p.ε/2 ≤ 1/2) (hκ : 1 ≤ (p.R/p.γ)^2) :
    0 < sampleRate p ∧
      ∃ j ≤ sampleCount p, loss D.val ((step D.val (sampleRate p))^[j] 0) ≤ p.ε := by
  have hR := radius_pos D hγ
  have hn : 1 ≤ (p.n : ℝ) := by exact_mod_cast p.n.pos
  let κ := (p.R/p.γ)^2
  have hk : 0 < κ := by positivity
  let N := sampleCount p
  let m := (p.n : ℝ)*p.ε/2
  let h := 256*κ^3*N/p.ε^3
  let B := h/p.n
  let K := ⌊Real.log (4*κ/p.ε)/Real.log (1+1/(2*κ))⌋₊+1
  let J := ⌊4*(p.n : ℝ)*κ⌋₊+1
  let P := (K+1)^(p.n : ℕ)
  let θ := m^2/(8*κ^2*p.n^2*N)
  have hN : N = J*P := rfl
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hJ : 1 ≤ J := by omega
  have hN1 : (1:ℝ) ≤ N := by
    rw [hN]; exact_mod_cast Nat.mul_pos hJ hP
  have hm : 0 < m := by positivity
  have hp : 0 < h := by positivity
  have hB : 0 < B := by positivity
  have hθ : 0 < θ := by positivity
  refine ⟨by change 0 < h/p.R^2; positivity, ?_⟩
  by_contra! miss
  have hkN : 1 ≤ κ^3*N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) hN1
  have big : 4/p.ε ≤ h := by
    dsimp only [h]
    rw [div_le_div_iff₀ hε (by positivity)]
    have e2 : p.ε^2 ≤ 1 := pow_le_one₀ hε.le hu.le
    nlinarith only [mul_le_mul_of_nonneg_right hkN hε.le, mul_le_mul_of_nonneg_left e2 hε.le, hε]
  obtain ⟨hmass, htotal⟩ := weight_before D hγ hε hu hm' big N fun t ht => miss t ht.le
  obtain ⟨u, hu₁, hs⟩ := row_separator D hγ
  let x := row D.val
  have hx := row_norm D hR
  have hg : 0 < p.γ/p.R := by positivity
  have hg2 : (p.γ/p.R)^2 = 1/κ := by dsimp only [κ]; field_simp
  change total x B N ≤ 2*p.n*κ at htotal
  obtain ⟨j, hj, feas⟩ := feasible_interval x hB.le J P (by
    rw [← hN]
    have fl := Nat.lt_floor_add_one (4*(p.n : ℝ)*κ)
    dsimp only [J]; push_cast
    linarith only [htotal, fl])
  have inside : j*P+P ≤ N := by
    rw [hN]; simpa [Nat.succ_mul] using Nat.mul_le_mul_right P (Nat.succ_le_of_lt hj)
  apply active_rows x u hx hu₁ hs hg hB hθ hm (U := 2*p.n*κ) (K := K) (N := N) hmass
    (r := p.n) (A := Finset.univ) (a := j*P) _ _ _ htotal _ (by simp) inside feas
    (fun _ _ _ => Finset.subset_univ _)
  · rw [Fintype.card_fin]
    dsimp only [θ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hkk : 1 ≤ κ^2*N := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ) hN1
    have mn : m ≤ p.n := by
      change m ≤ _ at hm'; linarith only [hm', hn]
    have a : (p.n : ℝ)*m^2 ≤ m*(p.n : ℝ)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left mn (show 0 ≤ (p.n : ℝ)*m by positivity)]
    have b : 0 < m*(p.n : ℝ)^2 := by positivity
    nlinarith only [a, b, mul_le_mul_of_nonneg_left hkk b.le]
  · rw [hg2]; apply le_of_eq
    dsimp only [B, h, θ, m]; field_simp; ring
  · rw [Fintype.card_fin, hg2]
    calc
      _ ≤ 2*p.n*κ*((p.n : ℝ)*N*θ) := mul_le_mul_of_nonneg_right htotal (by positivity)
      _ = _ := by dsimp only [θ]; field_simp; ring
  · have h := lt_growth (show 0 < 4*κ/p.ε by positivity) (show 1 < 1+1/(2*κ) by
      linarith only [show 0 < 1/(2*κ) by positivity])
    have e : 2*(p.n : ℝ)*κ = 4*κ/p.ε*m := by dsimp only [m]; field_simp; ring
    rw [e, hg2, show 1/κ/2 = 1/(2*κ) by field_simp]
    exact mul_lt_mul_of_pos_right h hm

end LongTails.Proofs.LogisticNeighborMisses
