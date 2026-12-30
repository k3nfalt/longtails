import LongTails.Proofs.MeanLogisticCover
import LongTails.TemplateLowerBound
import Mathlib.MeasureTheory.Integral.Bochner.Set

open LongTails.Setups.SeparableLogisticLossGDExpectation MeasureTheory OracleTemplate

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {N T : ℕ}

abbrev Test (N : ℕ) := Pose × ((Bool × Fin (2*N)) ⊕ Fin (2*N))

lemma count (N : ℕ) : Fintype.card (Test N) = 768*N := by
  rw [Fintype.card_prod, poses]
  simp
  ring

namespace Plan

variable (P : Plan p) (hp : spec.valid p)

def sample (i : Test (size p)) : Instance p :=
  let f := frame hp.2 i.1
  let h := data_bounds hp
  match i.2 with
  | .inl (_, j) => ⟨(P.pair f false j).rows, (P.pair f false j).valid h.1 h.2.1⟩
  | .inr j => ⟨(P.pair f true j).rows, (P.pair f true j).valid h.1 h.2.1⟩

lemma many (ht : T < depth p) (s : Seed p) :
    ∃ F : Fin (size p) → Test (size p), Function.Injective F ∧
      ∀ i, charge p T (s.1.val*p.R^2) ≤ risk (P.sample hp (F i)).val T s := by
  classical
  obtain ⟨a,ha⟩ := orient hp.2 s.2
  let bad (i : Fin (size p)) :=
    charge p T (s.1.val*p.R^2) ≤ risk (P.pair (frame hp.2 a) false (leftIndex i)).rows T s
  rcases P.cover (frame hp.2 a) hp ha s.1.property ht with h|⟨k,hk,h⟩
  · let F := fun i => if bad i then Sum.inl (false,leftIndex i) else Sum.inr (leftIndex i)
    refine ⟨fun i => (a, F i), ?_, ?_⟩
    · intro i j hij
      have e : F i = F j := congrArg Prod.snd hij
      unfold F at e
      split_ifs at e <;> simp [leftIndex] at e <;> exact Fin.ext e
    · intro i
      change charge p T (s.1.val*p.R^2) ≤ risk (P.sample hp (a, F i)).val T s
      by_cases hb : bad i
      · rw [show F i = Sum.inl (false,leftIndex i) from ite_eq_left hb]
        exact hb
      · rw [show F i = Sum.inr (leftIndex i) from ite_eq_right hb]
        exact (h i).resolve_left hb
  let F := fun i => if bad i then (false,leftIndex i) else (true,rightIndex k hk i)
  refine ⟨fun i => (a, .inl (F i)), ?_, ?_⟩
  · intro i j hij
    have e : F i = F j := Sum.inl.inj (congrArg Prod.snd hij)
    unfold F at e
    split_ifs at e <;> simp [leftIndex,rightIndex] at e <;> exact Fin.ext e
  · intro i
    change charge p T (s.1.val*p.R^2) ≤ risk (P.sample hp (a, .inl (F i))).val T s
    by_cases hb : bad i
    · rw [show F i = (false,leftIndex i) from ite_eq_left hb]
      exact hb
    · rw [show F i = (true,rightIndex k hk i) from ite_eq_right hb]
      exact (h i).resolve_left hb

def batch (T : ℕ) (s : Seed p) :=
  ∑ a, risk (P.sample hp a).val T s

lemma total (ht : T < depth p) (s : Seed p) :
    (size p:ℝ) * charge p T (s.1.val*p.R^2) ≤ P.batch hp T s := by
  obtain ⟨F,inj,h⟩ := P.many hp ht s
  rw [show (size p:ℝ) * charge p T (s.1.val*p.R^2) =
    ∑ _i : Fin (size p), charge p T (s.1.val*p.R^2) by simp]
  apply Finset.sum_le_sum_of_injOn F
  · exact inj.injOn
  · exact Finset.subset_univ _
  · exact fun i _ => h i
  · exact fun _ _ _ => loss_nonneg _ _

def flip (f : Frame p) : Frame p :=
  ⟨f.e, fun i => -f.s i, by intro i; rw [neg_sq, f.unit]⟩

def base (f : Frame p) : Instance p := ⟨P.balanced f,P.balanced_valid f hp⟩

lemma sum_bound (f : Frame p) (T : ℕ) (s : Seed p) :
    2*Real.log 2 - T*(s.1.val*p.R^2)*(p.γ/p.R)^2 ≤
      risk (P.base hp f).val T s + risk (P.base hp (flip f)).val T s := by
  have ⟨gp,_,rp,_⟩ := data_bounds hp
  have h := P.pair_bound f s.2 s.1.val s.1.property gp T
  have h' := P.pair_bound (flip f) s.2 s.1.val s.1.property gp T
  rw [show (flip f).coord s.2 0 = -f.coord s.2 0 by simp [flip,Frame.coord]] at h'
  rw [show (T:ℝ)*(s.1.val*p.R^2)*(p.γ/p.R)^2 = T*s.1.val*p.γ^2 by field_simp]
  unfold base risk
  dsimp only
  linarith

include hp in
lemma compensation (ht : T < depth p) (coarse : 1/2^23 < p.ε) (s : Seed p) :
    let Δ := Real.log 2-p.ε
    (T:ℝ)*(s.1.val*p.R^2)*(p.γ/p.R)^2 ≤
      Δ/2 + Δ/2048 * charge p T (s.1.val*p.R^2) := by
  intro Δ
  have dp : 0 < Δ := sub_pos.mpr hp.1.2.2.2.1
  have ep := hp.1.2.2.1
  have bp : 0 < s.1.val*p.R^2 :=
    mul_pos s.1.property (sq_pos_of_pos (data_bounds hp).2.2.1)
  have time := short hp ht
  change (T:ℝ)*(p.γ/p.R)^2 < Δ*rate p / 2^100 at time
  have h : (T:ℝ)*(p.γ/p.R)^2 ≤ Δ/2^68 := by
    linarith only [time,mul_le_mul_of_nonneg_left ((price hp).2 coarse.le) dp.le,dp]
  rw [mul_right_comm, charge]
  split
  next hz => rw [hz]; norm_num; linarith
  split
  · linarith
  split
  · linarith only [mul_le_mul_of_nonneg_right h bp.le, dp, mul_pos dp bp]
  next small =>
    have hl : L p ≤ 12 := by
      unfold L
      rw [show target p = 1/2048 from min_eq_left (by linarith),
        show (2:ℝ)/(1/2048) = 2^12 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have ub : s.1.val*p.R^2 ≤ 2^44 := by linarith
    linarith only [mul_le_mul h ub bp.le (by positivity),dp]

end Plan

end

end LongTails.Proofs.MeanLogistic
