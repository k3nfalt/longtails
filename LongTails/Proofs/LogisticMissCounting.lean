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

lemma direction_count (x : ι → E) {B δ m : ℝ} (hB : 0 < B) (hm : 0 < m)
    (hδ : 0 ≤ δ) (hx : ∀ i, ‖x i‖ ≤ 1) {N K d : ℕ}
    (hmass : ∀ t < N, m ≤ ∑ i, weight x B t i) (top : total x B N < 2^K*m)
    (work : 2*(Fintype.card ι : ℝ)*N/B ≤ δ*m^2)
    (u : E) (hs : ∀ i, 1 ≤ ⟪u, x i⟫) (hu : ‖u‖^2 < (1-δ)*((d:ℝ)+1)) :
    (N:ℝ) ≤ 2*total x B N + volume K d := by
  let S := total x B
  let Y := point x B
  let P := fun (a z r : ℕ) => ∃ w : E, ‖w‖^2 < (1-δ)*((r:ℝ)+1) ∧
    ∀ T : ℝ, 0 ≤ T → T ≤ S z-S a → ∀ i, T*(1-⟪w,x i⟫) ≤ ⟪Y a,x i⟫
  apply split_count x hB zero_lt_one le_rfl hm hmass (by rwa [one_add_one_eq_two]) P
  · intro a z _ _ ha
    exact ⟨u,hu,fun T ht _ i =>
      (mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (hs i))).trans (ha i)⟩
  · rintro a b z r _ hb ⟨w,hw,h⟩
    exact ⟨w,hw,fun T ht hT => h T ht (hT.trans (sub_le_sub_right (total_mono x B hb) _))⟩
  rintro a b z r hab hb hz _ good low small ⟨w,hw,h⟩
  let W := S b - S a
  let c := fun i => coeff x B b i - coeff x B a i
  let D := ∑ i, c i • x i
  have hp : 0 < W := hm.trans_le low
  have eq : Y b = Y a+D := (point_interval x B a b).symm
  have bound := h W hp.le (sub_le_sub_right (total_mono x B hb) _)
  have dot : W*(W-⟪w,D⟫) ≤ ⟪Y a,D⟫ := by
    have sum : W = ∑ i, c i := (Finset.sum_sub_distrib _ _).symm
    conv_lhs => arg 2; lhs; rw [sum]
    simp only [D, inner_sum, real_inner_smul_right, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_left (bound i) (show 0 ≤ c i from
        sub_nonneg.mpr (coeff_mono x B i hab.le))]
  have cost : ‖w - W⁻¹ • D‖^2 ≤ ‖w‖^2-(1-δ) := by
    have hen := interval_energy x hB hx hab.le
    change ‖Y b‖^2-‖Y a‖^2 ≤ W^2+_ at hen
    rw [eq,norm_add_sq_real] at hen
    have hlen : 2*(Fintype.card ι : ℝ)*((b:ℝ)-a)/B ≤ δ*W^2 := by
      have len : (b:ℝ)-a ≤ N := (sub_le_self _ (Nat.cast_nonneg a)).trans
        (by exact_mod_cast hb.trans hz)
      calc
        _ ≤ 2*(Fintype.card ι : ℝ)*N/B := by gcongr
        _ ≤ δ*m^2 := work
        _ ≤ _ := by gcongr
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),mul_pow]
    field_simp
    linarith only [dot,hen,hlen]
  cases r with
  | zero =>
    rw [Nat.cast_zero,zero_add,mul_one] at hw
    linarith only [sq_nonneg ‖w - W⁻¹ • D‖,cost,hw]
  | succ r =>
    refine ⟨r,rfl,w - W⁻¹ • D,?_,?_⟩
    · rw [Nat.cast_succ] at hw
      linarith only [hw,cost]
    intro T ht hT i
    have le : T ≤ W := hT.trans (by rw [one_mul] at small; exact small.le)
    by_cases hpos : 0 ≤ 1-⟪w - W⁻¹ • D,x i⟫
    · apply (mul_le_mul_of_nonneg_right le hpos).trans
      rw [inner_sub_left,real_inner_smul_left,eq,inner_add_left,sub_sub_eq_add_sub,
        mul_sub,mul_add,← mul_assoc W,mul_inv_cancel₀ hp.ne']
      linarith only [bound i]
    exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_ge hpos)).trans (good i)

lemma row_count [DecidableEq ι] (x : ι → E) {B θ g m : ℝ} (u : E)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hu : ‖u‖ = 1) (hs : ∀ i, g ≤ ⟪u, x i⟫)
    (hg : 0 < g) (hg' : g^2/2 ≤ 1) (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m) {K N : ℕ}
    (hmass : ∀ t < N, m ≤ ∑ i, weight x B t i)
    (cap : 1/(B*θ) ≤ g^2*m/4)
    (rest : total x B N*((Fintype.card ι : ℝ)*N*θ) ≤ g^2*m^2/4)
    (top : total x B N < (1+g^2/2)^K*m) :
    (N:ℝ) ≤ 2*total x B N + volume K (Fintype.card ι) := by
  let P := fun (a z r : ℕ) => ∃ A : Finset ι, A.card ≤ r ∧
    ∀ t, a ≤ t → t < z → touch x B θ t ⊆ A
  apply split_count x hB (by positivity) hg' hm hmass top P
  · exact fun _ _ _ _ _ => ⟨Finset.univ,by simp,fun _ _ _ => Finset.subset_univ _⟩
  · rintro a b z r _ hb ⟨A,hA,h⟩
    exact ⟨A,hA,fun t ht ht' => h t ht (ht'.trans_le hb)⟩
  rintro a b z r hab hb hz good _ low small ⟨A,hA,h⟩
  have missing : ∃ i ∈ A, ∀ t, b ≤ t → t < z → i ∉ touch x B θ t := by
    by_contra! full
    have bound := full_block x u hx hu hs hg hB hθ A hab.le hb hz good h full
    have mono := total_mono x B hb
    have big := fraction_of_mass hm (show m ≤ total x B z - total x B a by linarith only [low,mono])
      cap rest bound
    linarith only [small,big,mul_le_mul_of_nonneg_left mono (sq_nonneg g)]
  obtain ⟨i,hi,skip⟩ := missing
  have pos := Finset.card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
  refine ⟨r-1,by omega,A.erase i,by rw [Finset.card_erase_of_mem hi]; omega,?_⟩
  intro t ht ht' j hj
  exact Finset.mem_erase.mpr ⟨fun eq => skip t ht ht' (eq ▸ hj),h t (hab.le.trans ht) ht' hj⟩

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

end LongTails.Proofs.LogisticMissCounting
