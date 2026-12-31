import LongTails.Proofs.PowerMarginReserve
import LongTails.Proofs.PowerMarginFrame

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginReserve.Shelf

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginFrame

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} (S : Shelf F V)

lemma control {k : ℕ} (hk : k ≤ n) (t : Tape n) {v : V} (hv : v ∈ S.space t k) :
    S.rate k t v ≤ weight F k t * ‖v‖^2 := by
  cases k with
  | zero =>
    have := alive F 0 hk t
    simp only [rate,field,row,token,Nat.not_lt_zero,ite_false,sum_const_zero,
      smul_zero,inner_zero_right,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      integral_zero,add_zero]
    positivity
  | succ k => exact (S.transition ⟨k,hk⟩ t).2.2.1 v hv

lemma calm {k : ℕ} (hk : k ≤ n) (t : Tape n) {v : V} (hv : v ∈ S.space t k)
    (hn : ‖v‖ = 1) : (F.post k hk t).Calm (S.J v) := by
  refine ⟨(S.J.norm_map v).trans hn,fun x => ⟪v,S.row k t x⟫,?_,
    (S.nice k t).const_inner v,?_⟩
  · intro x
    dsimp only
    rw [real_inner_comm,S.compress]
    rfl
  have h := S.control hk t hv
  rw [hn,one_pow,mul_one,rate] at h
  apply le_trans _ ((le_add_of_nonneg_right (sum_nonneg (fun i _ => sq_nonneg _))).trans h)
  apply le_of_eq
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [field,real_inner_smul_right,mul_pow,sq_sqrt (present F _ hk _ _).le,mul_comm]
  rfl

noncomputable def cool (i : Fin n) (t : Tape n) := proj (S.space t) i (S.a i t)

omit [BorelSpace E] in
lemma cool_known (i : Fin n) : Past i (S.cool i) := by
  intro t u h
  unfold cool proj
  have he : S.space t i = S.space u i := S.online _ _ _ h
  rw [S.now _ _ _ h]
  exact congrArg (fun U : Submodule ℝ V => U.starProjection (S.a i u)) he

lemma slope (i : Fin n) (t : Tape n) (h : 0 < ‖S.cool i t‖) :
    ∃ u, (F.post i i.isLt.le t).Calm u ∧ ‖S.cool i t‖ ≤ ⟪F.v i t,u⟫ := by
  let v := ‖S.cool i t‖⁻¹ • S.cool i t
  have hv : v ∈ S.space t i := Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
  have hn : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
      inv_mul_cancel₀ h.ne']
  refine ⟨S.J v,S.calm _ t hv hn,?_⟩
  rw [← S.ha,← show proj (S.space t) i v = v from Submodule.starProjection_eq_self_iff.mpr hv,
    ← PowerMarginDrops.symm]
  change ‖S.cool i t‖ ≤ ⟪S.cool i t,‖S.cool i t‖⁻¹ • S.cool i t⟫
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ h.ne',one_mul]

lemma safe (t : Tape n) (hw : ∀ i, ‖S.w i t‖ ≤ 1) :
    Safe (S.space t) (fun i : Fin n => proj (S.space t) i (S.w i t)) := by
  refine ⟨fun i => PowerMarginDrops.nested (S.nested t) le_rfl _,fun i =>
    (small _ _ _).trans (hw i),?_⟩
  intro k hk x hx
  have hm : x ∈ S.space t k := Submodule.starProjection_eq_self_iff.mp hx
  have h := S.control hk t hm
  rw [rate] at h
  apply le_of_mul_le_mul_left _ (alive F k hk t)
  refine le_trans ?_ ((le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))).trans h)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  unfold token
  split
  · next hi =>
    have he : proj (S.space t) i x = x :=
      Submodule.starProjection_eq_self_iff.mpr (S.nested t hi.le hm)
    rw [PowerMarginDrops.symm,he,real_inner_smul_right,mul_pow,sq_sqrt (alive F _ hk _).le,
      real_inner_comm x]
  rw [mul_zero,inner_zero_right]; positivity


lemma variance_bound (i : Fin n) {C : ℝ} (hc : 0 ≤ C) (hc' : C ≤ 4)
    (ha : ∀ t, ‖S.a i t‖ ≤ C) {l : ℕ} (hl : (1/2:ℝ)^l * 4 ≤ F.m.γ) :
    ‖pack F (shock F i (S.cool i))‖^2 ≤ 72*C*(F.m.δ^2*(5+32*l)) := by
  apply variance F i (S.cool_known i)
  intro t
  have h : ‖S.cool i t‖ ≤ C := (small _ _ _).trans (ha t)
  rcases (norm_nonneg (S.cool i t)).eq_or_lt with hz|hp
  · have hγ := F.m.hγ
    apply charge F i t (r:=min 1 F.m.γ) (by positivity)
      ((min_le_left _ _).trans (by norm_num)) hc _ hl (Or.inl (min_le_right _ _))
    rw [← hz,zero_pow (by decide : 2 ≠ 0)]; positivity
  exact charge F i t hp (h.trans hc') hc (by nlinarith) hl (Or.inr (S.slope i t hp))

noncomputable def view (k : ℕ) (U : Tape n → Submodule ℝ V) (t : Tape n) (x : E) :=
  (U t).starProjection (S.row k t x)

lemma view_nice (k : ℕ) (U : Tape n → Submodule ℝ V) :
    Nice (S.view k U) := fun t => linear _ (S.nice k t)

omit [BorelSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] in
lemma view_past {k : ℕ} {U : Tape n → Submodule ℝ V} (h : Past k U) :
    Past k (S.view k U) := by
  intro t u he
  funext x
  unfold view
  rw [S.seen_row _ _ _ he]
  exact congrArg (fun W : Submodule ℝ V => W.starProjection (S.row k u x)) (h _ _ he)

noncomputable def spare (k : ℕ) (t : Tape n) (U : Submodule ℝ V) :=
  (finrank ℝ Uᗮ : ℝ) + ∑ i : Fin n, if i.val < k then ‖U.starProjection (S.w i t)‖^2 else 0

noncomputable def account (k : ℕ) (U : Tape n → Submodule ℝ V) :=
  ‖pack F (S.view k U)‖^2 + ∑ t, weight F n t * S.spare k t (U t)

lemma cost {k : ℕ} (hk : k ≤ n) {U : Tape n → Submodule ℝ V} (h : Past k U) :
    S.account k U =
      ∑ t, (S.bill k t (U t) + weight F k t * finrank ℝ (U t)ᗮ) := by
  have hp : Past k (fun t => fun _ : E => S.spare k t (U t)) := by
    intro t u he
    dsimp only
    rw [h _ _ he]
    unfold spare
    funext x
    congr 1
    apply sum_congr rfl
    intro i _
    split
    · next hi => rw [S.seen i _ _ (he.mono hi.le)]
    rfl
  have he := early F hk (fun t => integrable_const _) hp
  simp only [integral_mul_const] at he
  unfold account weight
  rw [he,← real_inner_self_eq_norm_sq,inner_at F hk (S.view_nice k U)
    (S.view_nice k U) (S.view_past h) (S.view_past h),← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  simp only [real_inner_self_eq_norm_sq,view,bill,field,map_smul,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,sq_sqrt (present F k hk t _).le,spare,mul_add,mul_sum]
  rw [add_comm (_ * (finrank _ _ : ℝ)),← add_assoc]
  congr 1
  congr 1
  apply sum_congr rfl
  intro i _
  unfold token
  split
  · rw [map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (alive F k hk t).le]
    rfl
  simp

end LongTails.Proofs.PowerMarginReserve.Shelf

namespace LongTails.Proofs.PowerMarginReserve.Shelf

open PowerMarginForest PowerMarginPrefix PowerMarginImpulse PowerMarginFibre
  PowerMarginDrift PowerMarginDrops PowerMarginFrame

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F : Forest n E} (S : Shelf F V)

noncomputable def due (k : ℕ) := S.account k (fun t => S.space t k)

lemma step (i : Fin n) : S.due (i.val+1) ≤ S.account (i.val+1) (fun t => S.space t i) := by
  rw [due,S.cost i.isLt (S.online _),S.cost i.isLt ((S.online i).mono (Nat.le_succ _))]
  apply sum_le_sum
  intro t _
  have he (U : Submodule ℝ V) : (finrank ℝ U : ℝ) + finrank ℝ Uᗮ = finrank ℝ V := by
    exact_mod_cast U.finrank_add_finrank_orthogonal
  linarith only [(S.transition i t).2.2.2,
    congrArg (fun x => weight F (i.val+1) t * x) ((he (S.space t i)).trans
      (he (S.space t (i.val+1))).symm)]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ V] in
lemma row_next (i : Fin n) (t : Tape n) (x : E) :
    S.row (i.val+1) t x = F.mark i t x • S.a i t + S.row i t x := by
  rw [row,row]
  have he (j : Fin n) : (if j.val < i.val+1 then F.mark j t x • S.a j t else 0) =
      (if i = j then F.mark i t x • S.a i t else 0) +
      (if j.val < i.val then F.mark j t x • S.a j t else 0) := by
    by_cases h : i = j
    · subst j; simp
    split_ifs <;> first | omega | simp
  simp_rw [he,sum_add_distrib]
  simp

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
lemma spare_next (i : Fin n) (t : Tape n) (U : Submodule ℝ V) :
    S.spare (i.val+1) t U = S.spare i t U + ‖U.starProjection (S.w i t)‖^2 := by
  let f (j : Fin n) := ‖U.starProjection (S.w j t)‖^2
  have he (j : Fin n) : (if j.val < i.val+1 then f j else 0) =
      (if j.val < i.val then f j else 0) + (if i = j then f i else 0) := by
    by_cases h : i = j
    · subst j; simp
    split_ifs <;> first | omega | simp
  unfold spare
  rw [add_assoc]
  congr 1
  simp only [f] at he
  simp_rw [he,sum_add_distrib]
  simp

lemma increment (i : Fin n) {r : ℝ} (hw : ∀ t, ‖S.w i t‖^2 ≤ r) :
    S.due (i.val+1) ≤ S.due i + (‖pack F (shock F i (S.cool i))‖^2+r) := by
  apply (S.step i).trans
  let U := fun t => S.space t i
  have hv : S.view (i.val+1) U = shock F i (S.cool i) + S.view i U := by
    funext t x
    simp only [view,S.row_next,map_add,map_smul,Pi.add_apply,shock]
    rfl
  have hs : (∑ t, weight F n t * S.spare (i.val+1) t (U t)) ≤
      (∑ t, weight F n t * S.spare i t (U t)) + r := by
    have he : r = ∑ t, weight F n t * r := by rw [← sum_mul,mass_one F n le_rfl,one_mul]
    rw [he,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    rw [spare_next,mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      (Submodule.norm_starProjection_apply_le _ _) 2).trans (hw t)) (alive F n le_rfl t).le)
  change S.account _ U ≤ S.account _ U + _
  rw [account,account,hv,plus F (shock_nice F i _) (S.view_nice _ _),norm_add_sq_real,
    uncorrelated F i (S.cool_known i) (S.view_nice i U) (S.view_past (S.online _))]
  linarith only [hs]

lemma empty : S.due 0 = 0 := by
  rw [due,S.cost (Nat.zero_le _) (S.online _)]
  have he : finrank ℝ (⊤ : Submodule ℝ V)ᗮ = 0 := by
    rw [Submodule.top_orthogonal_eq_bot]; simp
  simp [bill,space,field,row,token]
  apply sum_eq_zero
  intro t _
  exact mul_eq_zero_of_right _ (Nat.cast_eq_zero.mpr he)

lemma total {r B : ℝ} (hw : ∀ i t, ‖S.w i t‖^2 ≤ r)
    (hb : ∀ i, ‖pack F (shock F i (S.cool i))‖^2 ≤ B) {k : ℕ} (hk : k ≤ n) :
    S.due k ≤ k * (B+r) := by
  induction k with
  | zero => simp [S.empty]
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    refine (S.increment i (hw i)).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (by omega)) (add_le_add (hb i) le_rfl)

lemma removed {r B : ℝ} (hw : ∀ i t, ‖S.w i t‖^2 ≤ r)
    (hb : ∀ i, ‖pack F (shock F i (S.cool i))‖^2 ≤ B) :
    (∑ t, weight F n t * finrank ℝ (S.space t n)ᗮ) ≤ n * (B+r) := by
  refine le_trans ?_ (S.total hw hb le_rfl)
  rw [due,S.cost le_rfl (S.online n)]
  apply sum_le_sum
  intro t _
  exact le_add_of_nonneg_left (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)))

end LongTails.Proofs.PowerMarginReserve.Shelf
