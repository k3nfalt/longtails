import LongTails.Proofs.PowerMarginDilation
import LongTails.Proofs.PowerMarginPrefix

open Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginWalk

open PowerMarginPrefix PowerMarginSpectral PowerMarginRankTrace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ}

noncomputable def beam (v : V) := (innerₛₗ ℝ v).smulRight v

omit [FiniteDimensional ℝ V] in
lemma run (v x : V) : beam v x = ⟪v,x⟫ • v := rfl

omit [FiniteDimensional ℝ V] in
lemma sym (v : V) : (beam v).IsSymmetric := by
  intro x y
  rw [run,run,real_inner_smul_left,real_inner_smul_right,real_inner_comm v x,mul_comm]

omit [FiniteDimensional ℝ V] in
lemma cubic (v x : V) : beam v (beam v (beam v x)) = (‖v‖^2)^2 • beam v x := by
  simp only [run,real_inner_smul_right,real_inner_self_eq_norm_sq,smul_smul]
  congr 1
  ring

omit [FiniteDimensional ℝ V] in
lemma dim (v : V) : finrank ℝ (LinearMap.range (beam v)) ≤ 1 := by
  have h : LinearMap.range (beam v) ≤ Submodule.span ℝ ({v} : Set V) := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  exact (Submodule.finrank_mono h).trans (by simpa using finrank_span_le_card (R:=ℝ) ({v} : Set V))

structure State (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  val : V →ₗ[ℝ] V
  legal : val.IsSymmetric

namespace State

noncomputable def start : State V := ⟨0,by intro x y; simp⟩

noncomputable def rise (p b : ℝ) (z : Bool) := ((if z then 1 else 0)-p)*b

noncomputable def update (A : State V) (v : V) (p b : ℝ) (z : Bool) : State V :=
  ⟨_,modify_symm A.legal (sym v) (rise p b z)⟩

noncomputable def capital (A : State V) :=
  1 + excess A.val A.legal + finrank ℝ (LinearMap.range A.val)

lemma init : (start (V:=V)).capital = 1 := by
  simp [capital,start,excess_zero]
  have he : LinearMap.range (0 : V →ₗ[ℝ] V) = ⊥ := LinearMap.range_zero
  exact (congrArg (fun U : Submodule ℝ V => finrank ℝ U) he).trans (by simp)

lemma low (A : State V) : 1 ≤ A.capital := by
  let a := A.legal.eigenvalues rfl
  have h (i) : (1:ℝ) ≤ exp (a i)+(if a i ≠ 0 then 1 else 0) := by
    split
    · linarith [exp_pos (a i)]
    next he => simp [not_ne_iff.mp he]
  have hh := sum_le_sum (s:=univ) fun i _ => h i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum_add_distrib,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  have hr : (#{i | a i ≠ 0} : ℝ) ≤ finrank ℝ (LinearMap.range A.val) :=
    Nat.cast_le.mpr (support A.legal)
  unfold capital excess mass
  unfold a at hh hr
  linarith only [hh,hr]

lemma play (A : State V) (v : V) (b : ℝ) {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) :
    p*(A.update v p b true).capital + (1-p)*(A.update v p b false).capital ≤
    A.capital + 1 := by
  have hh := binary A.legal (sym v) (sq_nonneg _) (cubic v) hp b
  have hr (z : Bool) :
      (finrank ℝ (LinearMap.range (A.update v p b z).val) : ℝ) ≤
      finrank ℝ (LinearMap.range A.val) + 1 := by
    exact_mod_cast (dim_modify A.val (beam v) (rise p b z)).trans
      (Nat.add_le_add_left (dim v) _)
  have hx := mul_le_mul_of_nonneg_left (hr true) (by linarith [hp.1] : 0 ≤ p)
  have hy := mul_le_mul_of_nonneg_left (hr false) (by linarith [hp.2] : 0 ≤ 1-p)
  unfold capital excess
  simp only [update,rise,ite_true,Bool.false_eq_true,ite_false,zero_sub] at hx hy ⊢
  dsimp only at hh
  linarith only [hh,hx,hy]

end State

structure Path (T : Trial n) (V : Type) where
  v : Fin n → Tape n → V
  b : Fin n → Tape n → ℝ
  hv : ∀ i : Fin n, Past i (v i)
  hb : ∀ i : Fin n, Past i (b i)
  hp : ∀ i t, T.p i t true ∈ Set.Icc (1/4:ℝ) (3/4)

namespace Path

variable {T : Trial n} (P : Path T V)

noncomputable def walk (t : Tape n) : ℕ → State V
  | 0 => State.start
  | k+1 => if h : k < n then
      (walk t k).update (P.v ⟨k,h⟩ t) (T.p ⟨k,h⟩ t true) (P.b ⟨k,h⟩ t) (t ⟨k,h⟩)
    else walk t k

omit [FiniteDimensional ℝ V] in
lemma next (i : Fin n) (t : Tape n) :
    P.walk t (i.val+1) =
      (P.walk t i).update (P.v i t) (T.p i t true) (P.b i t) (t i) := by
  rw [walk,dite_eq_left i.isLt]

omit [FiniteDimensional ℝ V] in
lemma visible (k : ℕ) (hk : k ≤ n) : Past k (fun t => P.walk t k) := by
  induction k with
  | zero => intro t u _; simp [walk]
  | succ k ih =>
    intro t u h
    let i : Fin n := ⟨k,hk⟩
    have he := h.mono (Nat.le_succ k)
    have hh : P.walk t i = P.walk u i := ih (by omega) _ _ he
    change P.walk t (i.val+1) = P.walk u (i.val+1)
    rw [next,next,hh,P.hv _ _ _ he,P.hb _ _ _ he,T.known _ _ _ he,h i (by simp [i])]

lemma wealth (k : ℕ) (hk : k ≤ n) :
    ∑ t, T.mass k t * (P.walk t k).capital ≤ 1+k := by
  induction k with
  | zero => simp [walk,State.init,T.total _ (Nat.zero_le _)]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    let q := fun t z => ((P.walk t i).update (P.v i t) (T.p i t true) (P.b i t) z).capital
    have hq : Past i q := by
      intro t u h
      have hh : P.walk t i = P.walk u i := P.visible i i.isLt.le _ _ h
      unfold q
      rw [hh,P.hv _ _ _ h,P.hb _ _ _ h,T.known _ _ _ h]
    change ∑ t, T.mass (i.val+1) t * (P.walk t (i.val+1)).capital ≤ 1+↑(k+1)
    simp_rw [next]
    rw [T.mean i q hq]
    have hu := add_le_add (ih (by omega)) (T.total k (by omega)).le
    rw [← sum_add_distrib] at hu
    refine le_trans ?_ (hu.trans_eq (by push_cast; ring))
    apply sum_le_sum
    intro t _
    have he : T.p i t false = 1-T.p i t true := by linarith [T.sum i t]
    rw [he]
    simpa only [mul_one,mul_add] using mul_le_mul_of_nonneg_left
      (State.play (P.walk t i) (P.v i t) (P.b i t) (P.hp i t)) (T.pos i t)

end Path
end LongTails.Proofs.PowerMarginWalk

namespace LongTails.Proofs.PowerMarginWalk.Path

open PowerMarginPrefix PowerMarginSpectral PowerMarginRankTrace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} {T : Trial n} (P : Path T V)

noncomputable def sign (i : Fin n) (t : Tape n) :=
  State.rise (T.p i t true) (P.b i t) (t i)

noncomputable def score (i : Fin n) (t : Tape n) (x : V) :=
  P.sign i t * ⟪P.v i t,x⟫^2 - 64 * (P.sign i t)^2 * ‖P.v i t‖^2 * ⟪P.v i t,x⟫^2

omit [FiniteDimensional ℝ V] in
lemma count (k : ℕ) (hk : k ≤ n) (t : Tape n) (x : V) :
    ⟪x,(P.walk t k).val x⟫ = ∑ i : Fin n, if i.val < k then P.score i t x else 0 := by
  induction k with
  | zero => simp [walk,State.start]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have he (j : Fin n) : (if j.val < k+1 then P.score j t x else 0) =
        (if j.val < k then P.score j t x else 0) + (if i = j then P.score i t x else 0) := by
      by_cases h : i = j
      · subst j; simp [i]
      have hi : i.val = k := rfl
      split_ifs <;> first | omega | simp
    simp_rw [he,sum_add_distrib,← ih (by omega)]
    rw [show k+1 = i.val+1 from rfl,next]
    simp only [State.update,PowerMarginSpectral.modify,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.comp_apply,run,inner_sub_right,inner_add_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,sum_ite_eq,mem_univ,ite_true,score,sign]
    rw [real_inner_comm (P.v i t) x]
    have hh : i.val = k := rfl
    rw [hh]
    ring

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma size (i : Fin n) (t : Tape n) : |P.sign i t| ≤ |P.b i t| := by
  rw [sign,State.rise,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [abs_le]
  split <;> constructor <;> linarith [(P.hp i t).1,(P.hp i t).2]

lemma bound {L R : ℝ} (t : Tape n) (hc : (P.walk t n).capital ≤ exp L)
    (hv : ∀ i, ‖P.v i t‖ ≤ 1)
    (hf : ∀ x, (∑ i, (P.b i t)^2*⟪P.v i t,x⟫^2) ≤ R*‖x‖^2)
    (x : V) : ∑ i, P.sign i t * ⟪P.v i t,x⟫^2 ≤ (L+64*R)*‖x‖^2 := by
  have h := PowerMarginDilation.guard (P.walk t n).legal hc x
  rw [count P _ le_rfl] at h
  simp only [Fin.isLt,ite_true,score,sum_sub_distrib] at h
  have he : ∑ i, 64 * (P.sign i t)^2 * ‖P.v i t‖^2 * ⟪P.v i t,x⟫^2 ≤ 64*(R*‖x‖^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf x) (by norm_num : (0:ℝ) ≤ 64))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hv i))).trans
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (P.size i t)) (by norm_num)
  linarith only [h,he]

noncomputable def flip : Path T V :=
  { P with b := fun i t => -P.b i t, hb := fun i t u h => congrArg Neg.neg (P.hb i t u h) }

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma negative (i : Fin n) (t : Tape n) : P.flip.sign i t = -P.sign i t := by
  simp [flip,sign,State.rise]

noncomputable def risk (t : Tape n) :=
  (P.walk t n).capital + (P.flip.walk t n).capital

lemma positive (t : Tape n) : 0 ≤ P.risk t :=
  add_nonneg (zero_le_one.trans (State.low _)) (zero_le_one.trans (State.low _))

lemma total : ∑ t, T.mass n t * P.risk t ≤ 2*(1+n) := by
  rw [two_mul]
  simp only [risk,mul_add,sum_add_distrib]
  exact add_le_add (P.wealth _ le_rfl) (P.flip.wealth _ le_rfl)

lemma both {L R : ℝ} (t : Tape n) (hc : P.risk t ≤ exp L)
    (hv : ∀ i, ‖P.v i t‖ ≤ 1)
    (hf : ∀ x, (∑ i, (P.b i t)^2*⟪P.v i t,x⟫^2) ≤ R*‖x‖^2)
    (x : V) : |∑ i, P.sign i t * ⟪P.v i t,x⟫^2| ≤ (L+64*R)*‖x‖^2 := by
  have h₁ := (le_add_of_nonneg_right (zero_le_one.trans (State.low _))).trans hc
  have h₂ := (le_add_of_nonneg_left (zero_le_one.trans (State.low _))).trans hc
  refine abs_le.mpr ⟨neg_le.mp ?_,P.bound t h₁ hv hf x⟩
  have hh := P.flip.bound t h₂ hv (by simpa only [flip,neg_sq] using hf) x
  simp only [negative,neg_mul,sum_neg_distrib] at hh
  exact hh

end LongTails.Proofs.PowerMarginWalk.Path
