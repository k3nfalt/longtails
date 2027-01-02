import Mathlib.Data.Nat.Choose.Bounds
import LongTails.Proofs.SeparableLogisticFeasibleTimes
import LongTails.Proofs.SeparableLogisticBinomialCount
import LongTails.Proofs.SeparableLogisticCoverage

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticBinomialCount
open LongTails.Proofs.SeparableLogisticCoverage

namespace LongTails.Proofs.LogisticMissCounting

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def feasible (x : ι → E) (B : ℝ) (t : ℕ) := ∀ i, 0 ≤ ⟪point x B t, x i⟫

lemma split_count (x : ι → E) {B c m : ℝ} (hB : 0 < B) (hc : 0 < c) (hc' : c ≤ 1) (hm : 0 < m)
    {N K d : ℕ} (hmass : ∀ t < N, m ≤ ∑ i, weight x B t i)
    (top : total x B N < (1+c)^K*m)
    (P : ℕ → ℕ → ℕ → Prop)
    (start : ∀ a z, a ≤ z → z ≤ N → feasible x B a → P a z d)
    (left : ∀ a b z r, a ≤ b → b ≤ z → P a z r → P a b r)
    (right : ∀ a b z r, a < b → b ≤ z → z ≤ N → feasible x B a → feasible x B b →
      m ≤ total x B b - total x B a →
      total x B z - total x B b < c*(total x B b - total x B a) →
      P a z r → ∃ q, r = q+1 ∧ P b z q) :
    (N:ℝ) ≤ 2*total x B N + volume K d := by
  by_contra! large
  let F := volume K d
  obtain ⟨σ,hσ,hN,good⟩ := SeparableLogisticFeasibleTimes.selected x hB.le N F large
  let S := fun i => total x B (σ i)
  have mono : Monotone S := fun i j hij => total_mono x B (hσ.monotone hij)
  have gap {i j : ℕ} (h : i < j) (hj : j ≤ F) : m ≤ S j-S i := by
    have lt := hσ h
    have step := total_mono x B (Nat.succ_le_of_lt lt)
    rw [total_succ] at step
    dsimp only [S]
    linarith only [step, hmass _ (lt.trans_le ((hσ.monotone hj).trans hN))]
  have count (k r s l : ℕ) (hend : s+l ≤ F) (p : P (σ s) (σ (s+l)) r)
      (span : S (s+l)-S s < (1+c)^k*m) : l+1 ≤ volume k r := by
    induction k generalizing r s l with
    | zero =>
      rw [pow_zero,one_mul] at span
      have : l = 0 := by
        by_contra! nz
        exact span.not_ge (gap (by omega) hend)
      subst l
      exact positive 0 r
    | succ k ih =>
      let A := (1+c)^k*m
      have pos : 0 < A := by unfold A; positivity
      rw [pow_succ,mul_right_comm] at span
      change S (s+l)-S s < A*(1+c) at span
      by_cases cut : A ≤ S (s+l)-S s
      · obtain ⟨i,hi,lo,up⟩ := crossing S s l pos cut
        have hb : s+(i+1) ≤ s+l := by omega
        have small : S (s+l)-S (s+(i+1)) < c*(S (s+(i+1))-S s) := by
          linarith only [span,up,mul_le_mul_of_nonneg_left up hc.le]
        obtain ⟨q,rfl,next⟩ := right _ _ _ r (hσ (show s < s+(i+1) by omega))
          (hσ.monotone hb) ((hσ.monotone hend).trans hN) (good _ (by omega)) (good _ (by omega))
          (gap (by omega) (hb.trans hend)) small p
        have h₁ := ih (q+1) s i (by omega)
          (left _ _ _ _ (hσ.monotone (by omega)) (hσ.monotone (by omega)) p) lo
        have h₂ := ih q (s+(i+1)) (l-(i+1)) (by omega)
          (by rw [show s+(i+1)+(l-(i+1)) = s+l by omega]; exact next)
          (by rw [show s+(i+1)+(l-(i+1)) = s+l by omega]; change _ < A
              linarith only [span,up,mul_le_mul_of_nonneg_left hc' pos.le])
        rw [pascal]; omega
      · have h := ih r s l hend p (lt_of_not_ge cut)
        cases r with
        | zero => simpa [volume] using h
        | succ r => rw [pascal]; omega
  have nonneg : 0 ≤ S 0 := Finset.sum_nonneg fun i _ => coeff_nonneg x B _ i
  have last := (total_mono x B hN).trans_lt top
  have h := count K d 0 F (by omega)
    (start _ _ (hσ.monotone (by omega)) (by simpa using hN) (good 0 (Nat.zero_le _)))
    (by rw [zero_add]; change S F < _ at last; linarith)
  change F+1 ≤ F at h
  omega

lemma layer_count (x : ι → E) {B c m : ℝ} (hB : 0 < B) (hc : 0 < c) (hc' : c ≤ 1) (hm : 0 < m)
    {N K J d : ℕ} (hmass : ∀ t < N, m ≤ ∑ i, weight x B t i)
    (top : total x B N < (1+c)^K*m)
    (root : total x B N < (1+c)^J*∑ i, weight x B 0 i)
    (P : ℕ → ℕ → ℕ → Prop)
    (start : ∀ a z, a ≤ z → z ≤ N → feasible x B a → P a z d)
    (left : ∀ a b z r, a ≤ b → b ≤ z → P a z r → P a b r)
    (right : ∀ a b z r, a < b → b ≤ z → z ≤ N → feasible x B a → feasible x B b →
      m ≤ total x B b - total x B a →
      total x B z - total x B b < c*(total x B b - total x B a) →
      P a z r → ∃ q, r = q+1 ∧ P b z q)
    (term : ∀ a t z r, r ≤ 1 → a ≤ t → t+1 < z → z ≤ N → feasible x B t → P a z r → False) :
    (N:ℝ) ≤ 2*total x B N + (J*(2*volume K (d-2))+1 : ℕ) := by
  by_contra! large
  let V := 2*volume K (d-2)
  let F := J*V+1
  obtain ⟨σ,hσ,hN,good⟩ := SeparableLogisticFeasibleTimes.selected x hB.le N F large
  let S := fun i => total x B (σ i)
  have mono : Monotone S := fun i j hij => total_mono x B (hσ.monotone hij)
  have gap {i j : ℕ} (h : i < j) (hj : j ≤ F) : m ≤ S j-S i := by
    have lt := hσ h
    have step := total_mono x B (Nat.succ_le_of_lt lt)
    rw [total_succ] at step
    dsimp only [S]
    linarith only [step, hmass _ (lt.trans_le ((hσ.monotone hj).trans hN))]
  have count (k r s l : ℕ) (hend : s+l ≤ F) (p : P (σ s) (σ (s+l)) r)
      (span : S (s+l)-S s < (1+c)^k*m) : l+1 ≤ 2*volume k (r-1) := by
    induction k generalizing r s l with
    | zero =>
      rw [pow_zero,one_mul] at span
      have : l = 0 := by
        by_contra! nz
        exact span.not_ge (gap (by omega) hend)
      subst l
      have := positive 0 (r-1)
      omega
    | succ k ih =>
      by_cases low : r ≤ 1
      · have : l ≤ 1 := by
          by_contra! two
          exact term (σ s) (σ s) (σ (s+l)) r low le_rfl
            ((Nat.succ_le_of_lt (hσ (show s < s+1 by omega))).trans_lt (hσ (show s+1 < s+l by omega)))
            ((hσ.monotone hend).trans hN) (good s (by omega)) p
        have := positive (k+1) (r-1)
        omega
      let A := (1+c)^k*m
      have pos : 0 < A := by unfold A; positivity
      rw [pow_succ,mul_right_comm] at span
      change S (s+l)-S s < A*(1+c) at span
      obtain ⟨j, hj⟩ : ∃ j, r-1 = j+1 := ⟨r-2, by omega⟩
      by_cases cut : A ≤ S (s+l)-S s
      · obtain ⟨i,hi,lo,up⟩ := crossing S s l pos cut
        have hb : s+(i+1) ≤ s+l := by omega
        have small : S (s+l)-S (s+(i+1)) < c*(S (s+(i+1))-S s) := by
          linarith only [span,up,mul_le_mul_of_nonneg_left up hc.le]
        obtain ⟨q,rfl,next⟩ := right _ _ _ r (hσ (show s < s+(i+1) by omega))
          (hσ.monotone hb) ((hσ.monotone hend).trans hN) (good _ (by omega)) (good _ (by omega))
          (gap (by omega) (hb.trans hend)) small p
        have h₁ := ih (q+1) s i (by omega)
          (left _ _ _ _ (hσ.monotone (by omega)) (hσ.monotone (by omega)) p) lo
        have h₂ := ih q (s+(i+1)) (l-(i+1)) (by omega)
          (by rw [show s+(i+1)+(l-(i+1)) = s+l by omega]; exact next)
          (by rw [show s+(i+1)+(l-(i+1)) = s+l by omega]; change _ < A
              linarith only [span,up,mul_le_mul_of_nonneg_left hc' pos.le])
        rw [hj] at h₁ ⊢
        rw [show q-1 = j by omega] at h₂
        rw [pascal]; omega
      · have h := ih r s l hend p (lt_of_not_ge cut)
        rw [hj] at h ⊢
        rw [pascal]; omega
  have zero : total x B 0 = 0 := by simp [total, coeff]
  have feas : feasible x B 0 := fun i => by simp [point]
  have base (s : ℕ) (hs : 1 ≤ s) (hsF : s ≤ F) : ∑ i, weight x B 0 i ≤ S s := by
    have h := total_mono x B (show 1 ≤ σ s from (Nat.zero_le _).trans_lt (hσ (show 0 < s by omega)))
    rw [total_succ, zero, zero_add] at h
    exact h
  have mass0 (s : ℕ) (hs : 1 ≤ s) (hsF : s ≤ F) : m ≤ S s :=
    (hmass 0 ((Nat.zero_le _).trans_lt ((hσ (show 0 < s by omega)).trans_le
      ((hσ.monotone hsF).trans hN)))).trans (base s hs hsF)
  have last : S F < (1+c)^K*m := (total_mono x B hN).trans_lt top
  have piece (s l : ℕ) (hs : 1 ≤ s) (hend : s+l ≤ F) (small : S (s+l) - S s < c*S s) :
      l+1 ≤ V := by
    have hz := (hσ.monotone hend).trans hN
    obtain ⟨q, hq, pq⟩ := right 0 (σ s) (σ (s+l)) d ((Nat.zero_le _).trans_lt (hσ (show 0 < s by omega)))
      (hσ.monotone (by omega)) hz feas (good s (by omega))
      (by rw [zero, sub_zero]; exact mass0 s hs (by omega))
      (by rw [zero, sub_zero]; exact small) (start 0 _ (Nat.zero_le _) hz feas)
    have nn : 0 ≤ S s := (hm.le).trans (mass0 s hs (by omega))
    have h := count K q s l hend pq (by linarith only [last, mono (show s+l ≤ F from hend), nn])
    rw [show q-1 = d-2 by omega] at h
    exact h
  have layers (j s : ℕ) (hs : 1 ≤ s) (hsF : s ≤ F) (lim : S F < (1+c)^j*S s) :
      F - s + 1 ≤ j*V := by
    induction j generalizing s with
    | zero =>
      rw [pow_zero, one_mul] at lim
      exact absurd (mono hsF) (not_le.mpr lim)
    | succ j ih =>
      have pos : 0 < c*S s := mul_pos hc (hm.trans_le (mass0 s hs hsF))
      by_cases cut : c*S s ≤ S (s+(F-s)) - S s
      · obtain ⟨i,hi,lo,up⟩ := crossing S s (F-s) pos cut
        have h₁ := piece s i hs (by omega) lo
        have h₂ := ih (s+(i+1)) (by omega) (by omega) (by
          calc S F < (1+c)^(j+1)*S s := lim
            _ = (1+c)^j*((1+c)*S s) := by ring
            _ ≤ (1+c)^j*S (s+(i+1)) :=
              mul_le_mul_of_nonneg_left (by linarith only [up]) (by positivity))
        rw [Nat.succ_mul]; omega
      · have h := piece s (F-s) hs (by omega) (lt_of_not_ge cut)
        rw [Nat.succ_mul]; omega
  have h := layers J 1 le_rfl (by omega)
    (by linarith only [(total_mono x B hN).trans_lt root,
      mul_le_mul_of_nonneg_left (base 1 le_rfl (by omega)) (show (0:ℝ) ≤ (1+c)^J by positivity)])
  omega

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

omit [Fintype ι] in
private lemma lower_goal (x : ι → E) {y p : E} {R T c : ℝ}
    (good : ∀ i, 0 ≤ ⟪y,x i⟫) (ht : 0 < T) (le : T ≤ R)
    (rows : ∀ i, R ≤ ⟪p,x i⟫) (cost : ‖p-y‖^2 < c*R^2) :
    ∃ q : E, (∀ i, T ≤ ⟪q,x i⟫) ∧ ‖q-y‖^2 < c*T^2 := by
  have hr := ht.trans_le le
  let a := T/R
  have ha : 0 < a := div_pos ht hr
  have hb : a ≤ 1 := (div_le_one hr).mpr le
  have eq : a*R = T := div_mul_cancel₀ _ hr.ne'
  refine ⟨y+a • (p-y),fun i => ?_,?_⟩
  · rw [inner_add_left,real_inner_smul_left,inner_sub_left]
    linarith only [eq,mul_le_mul_of_nonneg_left (rows i) ha.le,
      mul_nonneg (sub_nonneg.mpr hb) (good i)]
  · rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le,mul_pow]
    apply (mul_lt_mul_of_pos_left cost (sq_pos_of_pos ha)).trans_eq
    rw [← eq]
    ring

lemma direction_count (x : ι → E) {B δ m : ℝ} (hB : 0 < B) (hm : 0 < m)
    (hδ : 0 ≤ δ) (hx : ∀ i, ‖x i‖ ≤ 1) {N K d : ℕ}
    (hmass : ∀ t < N, m ≤ ∑ i, weight x B t i) (top : total x B N < 2^K*m)
    (work : 2*(Fintype.card ι : ℝ)*N/B ≤ δ*m^2)
    (u : E) (hs : ∀ i, 1 ≤ ⟪u, x i⟫) (hu : ‖u‖^2 < (1-δ)*((d:ℝ)+1)) :
    (N:ℝ) ≤ 2*total x B N + volume K d := by
  let S := total x B
  let Y := point x B
  let P := fun (a z r : ℕ) => ∀ T : ℝ, 0 < T → T ≤ S z-S a →
    ∃ p : E, (∀ i, T ≤ ⟪p,x i⟫) ∧ ‖p-Y a‖^2 < (1-δ)*((r:ℝ)+1)*T^2
  apply split_count x hB zero_lt_one le_rfl hm hmass (by rwa [one_add_one_eq_two]) P
  · intro a z _ _ ha T ht _
    refine ⟨Y a + T • u, fun i => ?_, ?_⟩
    · rw [inner_add_left,real_inner_smul_left]
      have hi : 0 ≤ ⟪Y a,x i⟫ := ha i
      linarith only [hi,mul_le_mul_of_nonneg_left (hs i) ht.le]
    · rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,mul_pow,mul_comm]
      exact mul_lt_mul_of_pos_right hu (sq_pos_of_pos ht)
  · intro a b z r _ hb h T ht hT
    exact h T ht (hT.trans (sub_le_sub_right (total_mono x B hb) _))
  intro a b z r hab hb hz _ good low small h
  let W := S b - S a
  let c := fun i => coeff x B b i - coeff x B a i
  let D := ∑ i, c i • x i
  have hp : 0 < W := hm.trans_le low
  have eq : Y b = Y a+D := (point_interval x B a b).symm
  obtain ⟨p,rows,cost⟩ := h W hp (sub_le_sub_right (total_mono x B hb) _)
  have dot : W^2 ≤ ⟪p,D⟫ := by
    have sum : ∑ i, c i = W := Finset.sum_sub_distrib _ _
    calc
      W^2 = ∑ i, c i * W := by rw [← Finset.sum_mul,sum,sq]
      _ ≤ _ := by
        simp only [D,inner_sum,real_inner_smul_right]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (rows i)
          (sub_nonneg.mpr (coeff_mono x B i hab.le))
  have improve : ‖p-Y b‖^2 < (1-δ)*(r:ℝ)*W^2 := by
    have hen := interval_energy x hB hx hab.le
    change ‖Y b‖^2-‖Y a‖^2 ≤ W^2+_ at hen
    have hlen : 2*(Fintype.card ι : ℝ)*((b:ℝ)-a)/B ≤ δ*W^2 := by
      have len : (b:ℝ)-a ≤ N := (sub_le_self _ (Nat.cast_nonneg a)).trans
        (by exact_mod_cast hb.trans hz)
      calc
        _ ≤ 2*(Fintype.card ι : ℝ)*N/B := by gcongr
        _ ≤ δ*m^2 := work
        _ ≤ _ := by gcongr
    have diff : ⟪p,Y b⟫ = ⟪p,Y a⟫+⟪p,D⟫ := by rw [eq,inner_add_right]
    rw [norm_sub_sq_real] at cost ⊢
    linarith only [hen,hlen,diff,dot,cost]
  cases r with
  | zero =>
    rw [Nat.cast_zero,mul_zero,zero_mul] at improve
    exact absurd improve (not_lt.mpr (sq_nonneg _))
  | succ r =>
    rw [Nat.cast_succ] at improve
    rw [one_mul] at small
    exact ⟨r,rfl,fun T ht hT => lower_goal x good ht (hT.trans small.le) rows improve⟩

private lemma high_row (x : ι → E) {B θ g m : ℝ} (u : E)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hu : ‖u‖ = 1) (hs : ∀ i, g ≤ ⟪u, x i⟫)
    (hg : 0 < g) (hθ : 0 < θ) (hm : 0 < m) {a b N : ℕ}
    (rest : total x B N*((Fintype.card ι : ℝ)*N*θ) ≤ g^2*m^2/4)
    (hab : a < b) (hb : b ≤ N) (good : feasible x B a) (low : m ≤ total x B b - total x B a) :
    ∃ i t, a ≤ t ∧ t < b ∧ θ ≤ weight x B t i ∧
      3*g^2*(total x B b - total x B a)/4 < ⟪point x B b,x i⟫ := by
  let c := fun i => coeff x B b i - coeff x B a i
  let W := total x B b - total x B a
  let D := ∑ i, c i • x i
  let L := 3*g^2*W/4
  let U := total x B N
  have hp : 0 < W := hm.trans_le low
  have hU : 0 < U := by
    have ha := (norm_nonneg _).trans (norm_point_le x B hx a)
    exact (by linarith only [ha,hp] : 0 < total x B b).trans_le (total_mono x B hb)
  have sum : (∑ i, c i) = W := Finset.sum_sub_distrib _ _
  have hc (i : ι) : 0 ≤ c i := sub_nonneg.mpr (coeff_mono x B i hab.le)
  have dot : g^2*W^2 ≤ ⟪point x B b,D⟫ := by
    have len := SeparableLogisticMass.displacement_lower x c hu hc hs
    rw [sum] at len
    have start : 0 ≤ ⟪point x B a,D⟫ := by
      simp only [D,inner_sum,real_inner_smul_right]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (good i)
    rw [← mul_pow, ← point_interval x B a b]
    change _ ≤ ⟪point x B a + D,D⟫
    rw [inner_add_left,real_inner_self_eq_norm_sq]
    exact (pow_le_pow_left₀ (mul_nonneg hg.le hp.le) len 2).trans (le_add_of_nonneg_left start)
  have avg : ∑ _i : ι, ∑ _t ∈ Finset.Ico a b, θ*U ≤
      ∑ i, ∑ t ∈ Finset.Ico a b, weight x B t i * (⟪point x B b,x i⟫ - L) := by
    calc
      _ ≤ (Fintype.card ι : ℝ) * (N * (θ*U)) := by
        simp only [Finset.sum_const,Finset.card_univ,Nat.card_Ico,nsmul_eq_mul]
        gcongr; omega
      _ = U*((Fintype.card ι : ℝ)*N*θ) := by ring
      _ ≤ g^2*m^2/4 := rest
      _ ≤ g^2*W^2/4 := by gcongr
      _ ≤ ⟪point x B b,D⟫ - W*L := by unfold L; linarith only [dot]
      _ = _ := by
        simp only [← Finset.sum_mul,Finset.sum_Ico_eq_sub _ hab.le]
        rw [← sum,Finset.sum_mul]
        simp only [D,c,coeff,inner_sum,real_inner_smul_right,mul_sub,sub_mul,Finset.sum_sub_distrib]
        ring
  obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_of_sum_ne_zero (sum.trans_ne hp.ne')) avg
  obtain ⟨t,ht,big⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_Ico.mpr hab) hi
  obtain ⟨hat,htb⟩ := Finset.mem_Ico.mp ht
  have pos : 0 < weight x B t i := Real.sigmoid_pos _
  have high := pos_of_mul_pos_right ((mul_pos hθ hU).trans_le big) pos.le
  refine ⟨i,t,hat,htb,?_,sub_pos.mp high⟩
  have bound : ⟪point x B b,x i⟫ - L ≤ U := by
    have len := mul_le_of_le_one_right (norm_nonneg (point x B b)) (hx i)
    exact (sub_le_self _ (by unfold L; positivity)).trans (((real_inner_le_norm _ _).trans len).trans
      ((norm_point_le x B hx b).trans (total_mono x B hb)))
  exact (mul_le_mul_iff_left₀ hU).mp (big.trans (mul_le_mul_of_nonneg_left bound pos.le))

lemma no_single [DecidableEq ι] (x : ι → E) {B θ g m : ℝ} (u : E)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hu : ‖u‖ = 1) (hs : ∀ i, g ≤ ⟪u, x i⟫)
    (hg : 0 < g) (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m) {N : ℕ}
    (hmass : ∀ t < N, m ≤ ∑ i, weight x B t i)
    (cap : 1/(B*θ) ≤ g^2*m/4)
    (rest : total x B N*((Fintype.card ι : ℝ)*N*θ) ≤ g^2*m^2/4)
    {a t z : ℕ} (hat : a ≤ t) (htz : t+1 < z) (hz : z ≤ N) (good : feasible x B t)
    {A : Finset ι} (hA : A.card ≤ 1) (h : ∀ s, a ≤ s → s < z → touch x B θ s ⊆ A) :
    False := by
  let n := (Fintype.card ι : ℝ)
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have big : m ≤ total x B N := by
    have h1 := total_mono x B (show 1 ≤ N by omega)
    have z0 : total x B 0 = 0 := by simp [total, coeff]
    rw [total_succ, z0, zero_add] at h1
    exact (hmass 0 (by omega)).trans h1
  have tiny : n*θ ≤ g^2*m/4 := by
    have h1 : m*(n*θ) ≤ total x B N*(n*N*θ) :=
      mul_le_mul big (by nlinarith only [hN, show 0 ≤ n*θ by positivity]) (by positivity)
        (hm.le.trans big)
    have h2 := h1.trans rest
    rw [show g^2*m^2/4 = m*(g^2*m/4) by ring] at h2
    exact le_of_mul_le_mul_left h2 hm
  have flat (s : ℕ) (hs : ∀ k, weight x B s k < θ) : ∑ k, weight x B s k ≤ n*θ := by
    calc _ ≤ ∑ _k : ι, θ := Finset.sum_le_sum fun k _ => (hs k).le
      _ = n*θ := by simp [n]
  have g1 (k : ι) : g ≤ 1 := (hs k).trans ((real_inner_le_norm _ _).trans (by
    rw [hu, one_mul]; exact hx k))
  have ex : ∃ i, θ ≤ weight x B t i := by
    by_contra! none
    have f := flat t none
    have g1' : g^2 ≤ 1 := by
      obtain ⟨k⟩ : Nonempty ι := by
        by_contra! e
        have z : ∑ k, weight x B t k = 0 := by simp
        linarith only [hmass t (by omega), z, hm]
      have := g1 k; nlinarith only [this, hg]
    linarith only [hmass t (by omega), f, tiny, mul_le_mul_of_nonneg_right g1' hm.le, hm]
  obtain ⟨i, hi⟩ := ex
  have g1' : g^2 ≤ 1 := by have := g1 i; nlinarith only [this, hg]
  have iA : i ∈ A := h t hat (by omega) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have only (s : ℕ) (has : a ≤ s) (hsz : s < z) (k : ι) (hk : k ≠ i) : weight x B s k < θ := by
    by_contra! hk'
    have kA := h s has hsz (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk'⟩)
    exact hk (Finset.card_le_one.mp hA k kA i iA)
  have rest_t : ∑ k ∈ Finset.univ.erase i, weight x B t k ≤ n*θ :=
    calc _ ≤ ∑ _k ∈ Finset.univ.erase i, θ :=
          Finset.sum_le_sum fun k hk => (only t hat (by omega) k (Finset.ne_of_mem_erase hk)).le
      _ ≤ ∑ _k : ι, θ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ => hθ.le
      _ = n*θ := by simp [n]
  have split := Finset.add_sum_erase Finset.univ (fun k => weight x B t k) (Finset.mem_univ i)
  have wi : m - n*θ ≤ weight x B t i := by linarith only [hmass t (by omega), split, rest_t]
  have norm_i : g^2 ≤ ⟪x i, x i⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ hg.le ((hs i).trans ((real_inner_le_norm _ _).trans (by
      rw [hu, one_mul]))) 2
  have cross : -(∑ k ∈ Finset.univ.erase i, weight x B t k) ≤
      ∑ k ∈ Finset.univ.erase i, weight x B t k * ⟪x k, x i⟫ := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k _
    have lo : -1 ≤ ⟪x k, x i⟫ := by
      have := abs_real_inner_le_norm (x k) (x i)
      nlinarith only [abs_le.mp (this.trans ((mul_le_mul (hx k) (hx i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))),
        Real.sigmoid_nonneg (-(B * ⟪point x B t, x k⟫))]
    have wn : 0 ≤ weight x B t k := Real.sigmoid_nonneg _
    nlinarith only [lo, wn]
  have e : ⟪point x B (t+1), x i⟫ = ⟪point x B t, x i⟫ + ∑ k, weight x B t k * ⟪x k, x i⟫ := by
    change ⟪point x B t + ∑ k, weight x B t k • x k, x i⟫ = _
    rw [inner_add_left, sum_inner]
    simp only [real_inner_smul_left]
  have split' := Finset.add_sum_erase Finset.univ (fun k => weight x B t k * ⟪x k, x i⟫)
    (Finset.mem_univ i)
  have wn : 0 ≤ weight x B t i := Real.sigmoid_nonneg _
  have score : g^2*m/4 < ⟪point x B (t+1), x i⟫ := by
    have prod : (m - n*θ)*g^2 ≤ weight x B t i * ⟪x i, x i⟫ :=
      mul_le_mul wi norm_i (sq_nonneg g) wn
    have hnθ : 0 ≤ n*θ := by positivity
    have b1 : n*θ*g^2 ≤ n*θ := by nlinarith only [mul_le_mul_of_nonneg_left g1' hnθ]
    have b2 : 0 < g^2*m := by positivity
    linarith only [e, split', prod, cross, rest_t, good i, tiny, b1, b2]
  have off : weight x B (t+1) i < θ := by
    by_contra! on
    have := margin_touched x hB hθ (t+1) i on
    linarith only [this, cap, score]
  have f := flat (t+1) fun k => if hk : k = i then hk ▸ off else only (t+1) (by omega) htz k hk
  linarith only [hmass (t+1) (by omega), f, tiny, mul_le_mul_of_nonneg_right g1' hm.le, hm]

lemma row_count [DecidableEq ι] (x : ι → E) {B θ g m : ℝ} (u : E)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hu : ‖u‖ = 1) (hs : ∀ i, g ≤ ⟪u, x i⟫)
    (hg : 0 < g) (hg' : g^2/2 ≤ 1) (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m) {K J N : ℕ}
    (hmass : ∀ t < N, m ≤ ∑ i, weight x B t i)
    (cap : 1/(B*θ) ≤ g^2*m/4)
    (rest : total x B N*((Fintype.card ι : ℝ)*N*θ) ≤ g^2*m^2/4)
    (top : total x B N < (1+g^2/2)^K*m)
    (root : total x B N < (1+g^2/2)^J*∑ i, weight x B 0 i) :
    (N:ℝ) ≤ 2*total x B N + (J*(2*volume K (Fintype.card ι-2))+1 : ℕ) := by
  let P := fun (a z r : ℕ) => ∃ A : Finset ι, A.card ≤ r ∧
    ∀ t, a ≤ t → t < z → touch x B θ t ⊆ A
  apply layer_count x hB (by positivity) hg' hm hmass top root P
  · exact fun _ _ _ _ _ => ⟨Finset.univ,by simp,fun _ _ _ => Finset.subset_univ _⟩
  · rintro a b z r _ hb ⟨A,hA,h⟩
    exact ⟨A,hA,fun t ht ht' => h t ht (ht'.trans_le hb)⟩
  · rintro a b z r hab hb hz good _ low small ⟨A,hA,h⟩
    obtain ⟨i,t,hat,htb,ht,high⟩ := high_row x u hx hu hs hg hθ hm rest hab (hb.trans hz) good low
    have hi := h t hat (htb.trans_le hb) (Finset.mem_filter.mpr ⟨Finset.mem_univ i,ht⟩)
    have skip (s : ℕ) (hbs : b ≤ s) (hsz : s < z) (hs : i ∈ touch x B θ s) : False := by
      have score := margin_touched x hB hθ s i (Finset.mem_filter.mp hs).2
      have move := (abs_le.mp (margin_move x B hx hbs i)).1
      linarith only [high,small,move,score,cap,total_mono x B hsz.le,
        mul_le_mul_of_nonneg_left low (sq_nonneg g)]
    have pos := Finset.card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
    refine ⟨r-1,by omega,A.erase i,by rw [Finset.card_erase_of_mem hi]; omega,?_⟩
    intro t ht ht' j hj
    exact Finset.mem_erase.mpr ⟨fun eq => skip t ht ht' (eq ▸ hj),h t (hab.le.trans ht) ht' hj⟩
  rintro a t z r hr hat htz hz good ⟨A,hA,h⟩
  exact no_single x u hx hu hs hg hB hθ hm hmass cap rest hat htz hz good (hA.trans hr) h

lemma count_size {Q a : ℝ} {K d : ℕ} (ha : 0 ≤ a) (haQ : a+2 ≤ Q)
    (hK : (K:ℝ) ≤ Q) (hd : (d:ℝ)+1 ≤ Q) :
    ((⌈a⌉₊ + (∑ i ∈ Finset.range (d+1), K.choose i) + 1 : ℕ) : ℝ) ≤ Q^(d+2) := by
  have hQ : 2 ≤ Q := by linarith
  have h1 : 1 ≤ Q := by linarith
  have sum : ((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) ≤ Q*Q^d := by
    push_cast
    calc
      _ ≤ ∑ _i ∈ Finset.range (d+1), Q^d := by
        apply Finset.sum_le_sum
        intro i hi
        exact (show (K.choose i : ℝ) ≤ (K : ℝ)^i by exact_mod_cast Nat.choose_le_pow K i).trans
          ((pow_le_pow_left₀ (by positivity) hK i).trans (pow_le_pow_right₀ h1
            (by simpa using Finset.mem_range.mp hi)))
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        exact mul_le_mul_of_nonneg_right hd (by positivity)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,show Q^(d+2) = Q*(Q*Q^d) by ring]
  have bound : Q ≤ Q*Q^d := le_mul_of_one_le_right (by linarith) (one_le_pow₀ h1)
  linarith only [sum,bound,haQ,Nat.ceil_lt_add_one ha,
    mul_le_mul_of_nonneg_right hQ (show 0 ≤ Q*Q^d by positivity)]

lemma choose_sum (K d : ℕ) :
    (∑ i ∈ Finset.range (d+1), K.choose i) * d.factorial ≤ (K+d)^d := by
  rw [Finset.sum_mul, add_pow]
  apply Finset.sum_le_sum
  intro i hi
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have f : i.factorial * d.descFactorial (d-i) = d.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le d i)
    rwa [Nat.sub_sub_self hid] at h
  calc K.choose i * d.factorial = (i.factorial * K.choose i) * d.descFactorial (d-i) := by
        rw [← f]; ring
    _ = K.descFactorial i * d.descFactorial (d-i) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose K i]
    _ ≤ K^i * d^(d-i) := Nat.mul_le_mul (Nat.descFactorial_le_pow _ _) (Nat.descFactorial_le_pow _ _)
    _ ≤ K^i * d^(d-i) * d.choose i := Nat.le_mul_of_pos_right _ (Nat.choose_pos hid)

lemma count_add {a : ℝ} {K d : ℕ} (ha : 0 ≤ a) (hd : 1 ≤ d) :
    ((⌈a⌉₊ + (∑ i ∈ Finset.range (d+1), K.choose i) + 1 : ℕ) : ℝ) ≤
      a + 2 + (Real.exp 1*(K+d)/d)^d := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have fp : (0:ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have m : ((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) * d.factorial ≤ ((K:ℝ)+d)^d := by
    exact_mod_cast choose_sum K d
  have st : (d:ℝ)^d ≤ Real.exp d * d.factorial :=
    (div_le_iff₀ fp).mp (Real.pow_div_factorial_le_exp _ dp.le d)
  have e : Real.exp 1 ^ d = Real.exp d := by rw [← Real.exp_nat_mul, mul_one]
  have key : ((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) ≤ (Real.exp 1*(K+d)/d)^d := by
    rw [div_pow, mul_pow, e, le_div_iff₀ (by positivity)]
    calc _ ≤ ((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) * (Real.exp d * d.factorial) :=
          mul_le_mul_of_nonneg_left st (by positivity)
      _ = Real.exp d * (((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) * d.factorial) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left m (by positivity)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith only [Nat.ceil_lt_add_one ha, key]

lemma layer_add {a : ℝ} {K J d : ℕ} (ha : 0 ≤ a) (hd : 1 ≤ d) :
    ((⌈a⌉₊ + J*(2*∑ i ∈ Finset.range (d+1), K.choose i) + 2 : ℕ) : ℝ) ≤
      a + 3 + 2*J*(Real.exp 1*(K+d)/d)^d := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have fp : (0:ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have m : ((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) * d.factorial ≤ ((K:ℝ)+d)^d := by
    exact_mod_cast choose_sum K d
  have st : (d:ℝ)^d ≤ Real.exp d * d.factorial :=
    (div_le_iff₀ fp).mp (Real.pow_div_factorial_le_exp _ dp.le d)
  have e : Real.exp 1 ^ d = Real.exp d := by rw [← Real.exp_nat_mul, mul_one]
  have key : ((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) ≤ (Real.exp 1*(K+d)/d)^d := by
    rw [div_pow, mul_pow, e, le_div_iff₀ (by positivity)]
    calc _ ≤ ((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) * (Real.exp d * d.factorial) :=
          mul_le_mul_of_nonneg_left st (by positivity)
      _ = Real.exp d * (((∑ i ∈ Finset.range (d+1), K.choose i : ℕ) : ℝ) * d.factorial) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left m (by positivity)
  have two := mul_le_mul_of_nonneg_left key (show (0:ℝ) ≤ 2*J by positivity)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [Nat.ceil_lt_add_one ha, two]

end LongTails.Proofs.LogisticMissCounting
