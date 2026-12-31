import LongTails.Algorithms.PowerMarginSearch
import LongTails.Proofs.PowerMarginTrials
import LongTails.Proofs.PowerMarginCollisions

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginRank

namespace LongTails.Proofs.PowerMarginRankCost

open Trial PowerMarginTrials PowerMarginVotes PowerMarginConfidence DuelingBinaryTesting

variable {Q : Type} [MeasurableSpace Q] {p : Kernel Q} {u v : Trial Q ℝ}
variable {n : ℕ → ℕ} {t : ℕ → ℝ} {m δ h : ℝ} {j : ℕ}

structure Batch (p : Kernel Q) (u : Trial Q ℝ) (m : ℝ) (n : ℕ → ℕ) (t : ℕ → ℝ) (δ : ℝ)
    (j : ℕ) : Prop where
  cost : ∀ c a, bill p c (fun _ => a) u = c+a
  mgf : ∀ s, bill p 0 (fun x => Real.exp (s*(x-m))) u ≤ Real.exp (2*s^2)
  pos : 0 < t j
  size : 0 < n j
  tail : 2 * Real.exp (-(n j:ℝ)*(t j)^2/8) ≤ δ

noncomputable def energy (p : Kernel Q) (v : Trial Q ℝ) (k : ℕ) :=
  bill p (1/k) (fun x => x^2) v

lemma retry_energy (k : ℕ) :
    energy p (retry v) k = 2 * energy p v (4*k) := by
  have hh := PowerMarginTrials.smul p (1/(↑(4*k):ℝ)) (fun x : ℝ => x^2) v 4
  have he : (4:ℝ)*(1/↑(4*k)) = 1/k := by push_cast; ring
  rw [he] at hh
  simp only [energy,retry,bill,ite_true,Bool.false_eq_true,ite_false,map_bill,
    show ∀ x : ℝ, (2*x)^2 = 4*x^2 from fun x => by ring,hh,mix]
  ring

lemma energy_nonneg (k : ℕ) : 0 ≤ energy p v k :=
  positive p _ _ v (by positivity) (fun x => sq_nonneg _)

lemma resolve_bound (k : ℕ) (t z : ℝ) :
    energy p (resolve t v z) k ≤ 1 + energy p v k := by
  have he := energy_nonneg (p := p) (v := v) k
  unfold resolve
  split_ifs <;> simp only [energy,bill] at * <;> linarith

lemma batch_energy (H : Batch p u m n t δ j) (v : Trial Q ℝ) :
    energy p ((average u (n j)).bind (resolve (t j) v)) (n j) =
      1 + bill p 0 (fun x => energy p (resolve (t j) v x) (n j)) (average u (n j)) := by
  unfold energy
  rw [bind_bill, average_bill p u (H.cost _),mul_one_div_cancel (by exact_mod_cast H.size.ne')]

lemma coarse (H : Batch p u m n t δ j) (v : Trial Q ℝ) :
    energy p ((average u (n j)).bind (resolve (t j) v)) (n j) ≤ 2 + energy p v (n j) := by
  rw [batch_energy H]
  have hh := mono p 0 _ _ (average u (n j)) (resolve_bound (p := p) (v := v) (n j) (t j))
  rw [constant] at hh
  linarith only [hh]

lemma certain (H : Batch p u m n t δ j) (v : Trial Q ℝ) (hm : 2*t j < |m|)
    (hd : energy p v (n j) * δ ≤ 1) :
    energy p ((average u (n j)).bind (resolve (t j) v)) (n j) ≤ 3 := by
  rw [batch_energy H]
  have hgood (x : ℝ) (hx : |x-m| ≤ t j) : energy p (resolve (t j) v x) (n j) ≤ 1 := by
    unfold resolve
    split_ifs
    · simp [energy,bill]
    · simp [energy,bill]
    have := abs_le.mp hx
    rcases lt_abs.mp hm with h | h <;> linarith
  have hh := control p u H.mgf H.pos H.size (energy_nonneg (p := p) (v := v) (n j))
    H.tail _ hgood (resolve_bound (n j) (t j))
  linarith only [hh,hd]

noncomputable def charge (gap h : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 2*charge gap h j + if gap ≤ 2^(j+1)*h then 6 else 0

lemma charge_nonneg (gap h : ℝ) (j : ℕ) : 0 ≤ charge gap h j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [charge]; split <;> positivity

lemma charge_le (gap h : ℝ) (j : ℕ) : 3 + charge gap h j ≤ 6*2^j-3 := by
  induction j with
  | zero => norm_num [charge]
  | succ j ih => rw [charge,pow_succ]; split <;> linarith

lemma rank_energy (H : ∀ i ≤ j, Batch p u m n t δ i)
    (hn : ∀ i < j, n i = 4*n (i+1)) {gap : ℝ}
    (hm : ∀ i ≤ j, 2^i*h < gap → 2*t i < |m|)
    (hd : 6*2^j*δ ≤ 1) :
    energy p (rank u n t j) (n j) ≤ 3 + charge gap h j := by
  have hd₀ : 0 ≤ δ := (show 0 ≤ 2 * Real.exp (-(n j:ℝ)*(t j)^2/8) by positivity).trans
    (H j le_rfl).tail
  induction j with
  | zero =>
    rw [rank,charge]
    refine (coarse (H 0 le_rfl) _).trans ?_
    norm_num [energy,bill]
  | succ j ih =>
    rw [pow_succ] at hd
    have hprev := ih (fun i hi => H i (by omega)) (fun i hi => hn i (by omega))
      (fun i hi => hm i (by omega)) (by nlinarith only [hd,show 0 ≤ 2^j*δ by positivity])
    let v := retry (rank u n t j)
    have hv : energy p v (n (j+1)) ≤ 2*(3+charge gap h j) := by
      unfold v
      rw [retry_energy,← hn j (by omega)]
      exact mul_le_mul_of_nonneg_left hprev (by norm_num)
    rw [rank,charge]
    split
    · linarith only [hv,coarse (H (j+1) le_rfl) v]
    next hgap =>
      have hc := hv.trans (mul_le_mul_of_nonneg_left (charge_le gap h j) (by norm_num))
      have ht : energy p v (n (j+1))*δ ≤ 1 := by
        linarith only [hd,hd₀,mul_le_mul_of_nonneg_right hc hd₀]
      have hh := certain (H (j+1) le_rfl) v (hm _ le_rfl (lt_of_not_ge hgap)) ht
      exact hh.trans (le_add_of_nonneg_right (by have := charge_nonneg gap h j; positivity))

open Finset PowerMarginCollisions

lemma charge_average {α : Type*} [Fintype α] (w f : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) (j : ℕ) :
    (∑ a, ∑ b, w a * w b * charge |f b - f a| h j) ≤
      18*j*2^j*collision w f h := by
  induction j with
  | zero => simp [charge]
  | succ j ih =>
    let C := collision w f h
    have hd : 0 ≤ C := collision_nonneg w f hw _
    have he := collision_scale w f hw hh (2^(j+1))
    push_cast at he
    have hh' : (1:ℝ) ≤ 2^(j+1) := one_le_pow₀ (by norm_num)
    have H (a b) : w a * w b * charge |f b-f a| h (j+1) =
        2 * (w a * w b * charge |f b-f a| h j) +
        6 * (if |f b-f a| ≤ 2^(j+1)*h then w a * w b else 0) := by
      rw [charge]; split <;> ring
    simp only [H,sum_add_distrib,← mul_sum,Nat.cast_succ]
    unfold collision at *
    have hb := mul_le_mul_of_nonneg_right hh' hd
    unfold C PowerMarginCollisions.collision at hb
    simp only [pow_succ] at hb he ⊢
    linarith only [hb,he,ih]

end LongTails.Proofs.PowerMarginRankCost

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginRank

namespace LongTails.Proofs.PowerMarginRankMean

open Trial PowerMarginTrials PowerMarginConfidence PowerMarginRankCost DuelingBinaryTesting

variable {Q : Type} [MeasurableSpace Q] {p : Kernel Q} {u v : Trial Q ℝ}
variable {n : ℕ → ℕ} {t : ℕ → ℝ} {m δ h : ℝ} {j : ℕ}

lemma retry_mean : bill p 0 id (retry v) = bill p 0 id v := by
  have hh := PowerMarginTrials.smul p 0 id v 2
  simp only [mul_zero,id] at hh
  simp only [retry,bill,ite_true,Bool.false_eq_true,ite_false,map_bill,id,hh,mix]
  ring

lemma bound {a : ℝ} {F : ℝ → ℝ} (h : ∀ x, |F x| ≤ a) :
    |bill p 0 F u| ≤ a := by
  have h₁ := mono p 0 (fun _ => -a) F u (fun x => (abs_le.mp (h x)).1)
  have h₂ := mono p 0 F (fun _ => a) u (fun x => (abs_le.mp (h x)).2)
  rw [constant] at h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

lemma resolve_unit {s : ℝ} (hv : |bill p 0 id v| ≤ 1) (z : ℝ) :
    |bill p 0 id (resolve s v z)| ≤ 1 := by
  unfold resolve
  split_ifs <;> simp [bill,hv]

lemma rank_unit : |bill p 0 id (rank u n t j)| ≤ 1 := by
  induction j with
  | zero => rw [rank,bind_bill]; exact bound (resolve_unit (by simp [bill]))
  | succ j ih =>
    rw [rank,bind_bill]
    exact bound (resolve_unit (by rwa [retry_mean]))

lemma around (H : Batch p u m n t δ j) {B s : ℝ} {F : ℝ → ℝ}
    (hb : 0 ≤ B) (hs : |s| ≤ 1) (hf : ∀ x, |F x| ≤ 1)
    (h : ∀ x, |x-m| ≤ t j → |F x - s| ≤ B) :
    |bill p 0 F (average u (n j)) - s| ≤ B + 2*δ := by
  have he (z : ℝ) (hz : |z| ≤ 1) :
      z * (bill p 0 F (average u (n j)) - s) ≤ B + 2*δ := by
    have hh (x) : z * (F x - s) ≤ |F x - s| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hz
    have ht := control p u H.mgf H.pos H.size (by norm_num : (0:ℝ) ≤ 2) H.tail
      (fun x => z*(F x-s)) (B := B) (fun x hx => (hh x).trans (h x hx))
      (fun x => (hh x).trans ((abs_sub _ _).trans (by linarith [hf x])))
    have hr := affine p 0 F F (average u (n j)) z 0 (-(z*s)) 0
    simp only [zero_mul,mul_zero,add_zero,← sub_eq_add_neg,← mul_sub] at hr
    rwa [hr] at ht
  have h₁ := he 1 (by norm_num)
  have h₂ := he (-1) (by norm_num)
  exact abs_le.mpr (by constructor <;> linarith only [h₁,h₂])

lemma rank_mean (H : ∀ i ≤ j, Batch p u m n t δ i) {s : ℝ}
    (hs : (s = 1 ∧ 2*t 0 < m) ∨ (s = -1 ∧ m < -(2*t 0))) :
    |bill p 0 id (rank u n t j) - s| ≤ 2*(j+1:ℝ)*δ := by
  have ht := (H 0 (Nat.zero_le _)).pos
  have hd : 0 ≤ δ := (show 0 ≤ 2 * Real.exp (-(n 0:ℝ)*(t 0)^2/8) by positivity).trans
    (H 0 (Nat.zero_le _)).tail
  have hu : |s| ≤ 1 := by rcases hs with h|h <;> norm_num [h.1]
  induction j with
  | zero =>
    rw [rank,bind_bill,show 2*((0:ℕ)+1:ℝ)*δ = 0+2*δ by norm_num]
    refine around (H _ le_rfl) le_rfl hu (resolve_unit (by simp [bill])) ?_
    intro x hx
    have hh := abs_le.mp hx
    rcases hs with ⟨rfl,hh₁⟩ | ⟨rfl,hh₁⟩
    · simp [resolve,show t 0 < x by linarith,bill]
    · simp [resolve,show ¬t 0 < x by linarith,show x < -t 0 by linarith,bill]
  | succ j ih =>
    have hh := ih (fun i hi => H i (by omega))
    rw [rank,bind_bill,Nat.cast_succ,show 2*((j:ℝ)+1+1)*δ = 2*(j+1:ℝ)*δ+2*δ by ring]
    refine around (H _ le_rfl) (by positivity) hu (resolve_unit (by rw [retry_mean]; exact rank_unit)) ?_
    intro x hx
    have he := abs_le.mp hx
    unfold resolve
    split
    · have : s = 1 := hs.elim And.left (fun h => by linarith [h.2])
      rw [this,bill,id,sub_self,abs_zero]
      positivity
    split
    · have : s = -1 := hs.elim (fun h => by linarith [h.2]) And.left
      rw [this,bill,id,sub_self,abs_zero]
      positivity
    rwa [retry_mean]

end LongTails.Proofs.PowerMarginRankMean

end

section

open LongTails.Algorithms.PowerMarginStep
open LongTails.Setups.StronglyConvexDueling (Ball Point)
open Real

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginTrials PowerMarginVotes PowerMarginRankCost PowerMarginRankMean

variable {d N M i : ℕ} {s κ h β δ : ℝ} {p : Kernel (Pair d)}

noncomputable def bias (p : Kernel (Pair d)) (x y : Ball d) : ℝ :=
  p (fun _ => (x,y)) - (p (fun _ => (y,x)) : ℝ)

lemma flip (x y : Ball d) : bias p x y = -bias p y x := by simp [bias]

lemma recurrence (N : ℕ) (hi : i < M) :
    schedule N M i = 4*schedule N M (i+1) := by
  unfold schedule
  rw [show M-i = M-(i+1)+1 by omega,pow_succ]
  ring

structure Levels (s δ : ℝ) (N M : ℕ) : Prop where
  positive : 0 < s
  size : 0 < N
  accurate : 2*exp (-(N:ℝ)*s^2/8) ≤ δ
  tail : 6*2^M*δ ≤ 1

lemma batch (x y : Ball d) (H : Levels s δ N M) (i : ℕ) :
    Batch p (duel x y) (bias p x y) (schedule N M) (cutoff s M) δ i := by
  have hn := H.size
  have hs := H.positive
  constructor
  · intro c a
    unfold duel
    rw [vote_cost]
    unfold DuelingBinaryTesting.mix
    ring
  · exact vote_mgf p measurable_const measurable_const
  · unfold cutoff; positivity
  · unfold schedule; positivity
  · have he : -(schedule N M i:ℝ) * cutoff s M i ^ 2 / 8 = -(N:ℝ)*s^2/8 := by
      unfold schedule cutoff
      push_cast
      rw [div_pow,← pow_mul,mul_comm (M-i),pow_mul]
      norm_num
      field_simp
    rw [he]
    exact H.accurate

lemma margin_scale (hh : 0 < h) (_hb : 0 < β) (hk : 0 < κ)
    (hs : 4*s ≤ κ * min ((2^M*h)^β) (2^M*h^β)) (hi : i ≤ M) :
    4*cutoff s M i ≤ κ * (2^i*h)^β := by
  have he : (2:ℝ)^(M-i) * 2^i = 2^M := by rw [← pow_add,Nat.sub_add_cancel hi]
  unfold cutoff
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine hs.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  rcases le_total β 1 with ht|ht
  · apply le_trans (min_le_left _ _)
    rw [← he,mul_assoc, mul_rpow (by positivity) (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) ht)
      (by positivity)
  · apply le_trans (min_le_right _ _)
    rw [← he, mul_rpow (by positivity) (by positivity),mul_comm _ (2^i:ℝ),mul_assoc,mul_right_comm,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (self_le_rpow_of_one_le (one_le_pow₀ (by norm_num)) ht)
      (by positivity)

def Signal (p : Kernel (Pair d)) (x y : Ball d) (a b : ℝ) (s : ℝ) (M : ℕ) (h : ℝ) : Prop :=
  ∀ i ≤ M, 2^i*h < |b-a| →
    (b < a ∧ 2*cutoff s M i < bias p x y) ∨ (a < b ∧ bias p x y < -(2*cutoff s M i))

lemma signal (hh : 0 < h) (hb : 0 < β) (hk : 0 < κ)
    (hs : 4*s ≤ κ * min ((2^M*h)^β) (2^M*h^β))
    {x y : Ball d} {a b : ℝ}
    (h₁ : b < a → κ * (a-b)^β ≤ bias p x y)
    (h₂ : a < b → κ * (b-a)^β ≤ bias p y x) :
    Signal p x y a b s M h := by
  intro i hi ht
  have hm := margin_scale hh hb hk hs hi
  have hp : 0 < 2^i*h := by positivity
  have hv := mul_lt_mul_of_pos_left (rpow_lt_rpow hp.le ht hb) hk
  rcases lt_abs.mp ht with h' | h'
  · have ha : a < b := by linarith
    rw [abs_of_pos (by linarith : 0 < b-a)] at hv
    right
    exact ⟨ha, by rw [flip]; linarith [h₂ ha,show 0 < κ*(2^i*h)^β by positivity]⟩
  · have ha : b < a := by linarith
    rw [abs_of_neg (by linarith : b-a < 0), neg_sub] at hv
    left
    exact ⟨ha,by linarith [h₁ ha,show 0 < κ*(2^i*h)^β by positivity]⟩

open LongTails.Algorithms.PowerMarginRank PowerMarginCollisions

lemma pair_bounds (H : Levels s δ N M) {x y : Ball d} {a b : ℝ}
    (hs : Signal p x y a b s M h) :
    let R := LongTails.Algorithms.PowerMarginRank.rank (duel x y) (schedule N M) (cutoff s M) M
    energy p R N ≤ 3 + charge |b-a| h M ∧
    |bill p 0 id R - vote a b| ≤
      (if |b-a| ≤ h then 2 else 0) + 2*(M+1:ℝ)*δ := by
  have hh := fun i (_ : i ≤ M) => batch (p := p) x y H i
  have hd : 0 ≤ δ := (show 0 ≤ 2*exp (-(N:ℝ)*s^2/8) by positivity).trans H.accurate
  constructor
  · have he (i) (_ : i ≤ M) (hi : 2^i*h < |b-a|) :
        2 * cutoff s M i < |bias p x y| := by
      rcases hs i (by assumption) hi with h'|h'
      · exact h'.2.trans_le (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith only [h'.2] : 2*cutoff s M i < -bias p x y) (neg_le_abs _)
    simpa only [show schedule N M M = N by simp [schedule]] using
      rank_energy hh (fun i hi => recurrence N hi) he H.tail
  · split
    · have hv : |vote a b| ≤ 1 := by unfold vote; split_ifs <;> norm_num
      exact (abs_sub _ _).trans ((add_le_add rank_unit hv).trans (by
        rw [one_add_one_eq_two]
        exact le_add_of_nonneg_right (by positivity)))
    next ht =>
      rw [zero_add]
      apply rank_mean hh
      rcases hs 0 (Nat.zero_le _) (by simpa using (lt_of_not_ge ht)) with h'|h'
      · exact Or.inl ⟨by simp [vote,h'.1,not_lt.mpr h'.1.le],h'.2⟩
      · exact Or.inr ⟨by simp [vote,h'.1],h'.2⟩

end LongTails.Proofs.PowerMarginSchedule

end
