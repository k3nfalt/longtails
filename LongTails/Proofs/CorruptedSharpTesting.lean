import LongTails.Proofs.CorruptedSharpMask

open MeasureTheory OracleTemplate LongTails.Setups.CorruptedSharpConvex
open LongTails.Proofs.CorruptedSharpFacets LongTails.Proofs.CorruptedSharpMask
open LongTails.Proofs.CorruptedSharpTranscript (Hist)

namespace LongTails.Proofs.CorruptedSharpTesting

noncomputable section

lemma finite_risk {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (cost : ι → Ω → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hpoint : ∀ ω, 5*ε*Fintype.card ι ≤ 4*∑ i, cost i ω) :
    ∃ i, ¬∃ g : Ω → ℝ, Integrable g (P : Measure _) ∧
      (∀ᵐ ω ∂(P : Measure _), cost i ω ≤ g ω) ∧ (∫ ω, g ω ∂(P : Measure _)) ≤ ε := by
  classical
  by_contra! hall
  choose g hg hdom hint using hall
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hg i)
  have hle : ∀ᵐ ω ∂(P : Measure _), 5*ε*Fintype.card ι ≤ 4*∑ i, g i ω := by
    filter_upwards [ae_all_iff.mpr hdom] with ω hω
    exact (hpoint ω).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hω i)) (by norm_num))
  have hi := integral_mono_ae (integrable_const _) (hsum.const_mul 4) hle
  simp only [integral_const, probReal_univ, one_smul] at hi
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hg i)] at hi
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hint i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
  have hcard : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  nlinarith only [hi,hb,mul_pos hε hcard]

variable (p : Params) {m : ℕ} (π : Fin m ↪ Fin p.d)
variable (A : Algorithm (Space p.d) (Space p.d) (Space p.d))

def step (reply : Hist p.d → Space p.d → Space p.d) (s : A.State × Hist p.d) :=
  let q := (A.query s.1).2
  let v := reply s.2 q
  (A.update s.1 v, s.2 ++ [((0,q),v)])

def common (n : ℕ) (s : A.Seed) :=
  (step p A (fun _ x => baseline p π x))^[n] (A.initial s, [])

lemma common_length (n : ℕ) (s : A.Seed) : (common p π A n s).2.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [common,Function.iterate_succ_apply',step] using ih

lemma sum_visits (h : Hist p.d) : ∑ i, visits p π i h ≤ h.length := by
  induction h using List.reverseRecOn with
  | nil => simp [visits]
  | append_singleton h a ih =>
    rcases a with ⟨⟨j,x⟩,v⟩
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simp only [visits_append, Finset.sum_add_distrib,List.length_append,List.length_singleton]
    apply add_le_add ih
    rcases he : label p π x with _ | (_ | i) <;> simp

lemma common_agree (i : Fin m) (n : ℕ) (s : A.Seed)
    (h : visits p π i (common p π A n s).2 ≤ p.k) :
    (step p A (fun h x => (oracle p π i).answer h (0,x) ()))^[n] (A.initial s,[]) = common p π A n s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let st := common p π A n s
    let x := (A.query st.1).2
    have hh : visits p π i st.2 + (if label p π x = some (some i) then 1 else 0) ≤ p.k := by
      simpa only [common, Function.iterate_succ_apply', step, visits_append, st, x] using h
    have hprev := ih (show visits p π i st.2 ≤ p.k by omega)
    rw [Function.iterate_succ_apply',hprev]
    conv_rhs => unfold common; rw [Function.iterate_succ_apply']
    change step p A _ st = step p A _ st
    have hn : ¬(label p π x = some (some i) ∧ p.k ≤ visits p π i st.2) := by
      rintro ⟨he,hk⟩; rw [ite_eq_left he] at hh; omega
    simp only [step,oracle,show ¬(label p π (A.query st.1).2 = _ ∧ _) from hn,ite_false]

lemma execute_agree (i : Fin m) (n : ℕ) (s : A.Seed) (ξ : ℕ → Unit)
    (h : visits p π i (common p π A n s).2 ≤ p.k) :
    execute (oracle p π i) A (fun _ => n) s ξ = A.output (common p π A n s).1 := by
  erw [execute_indexed (oracle p π i) A n s ξ]
  have hq (st : A.State) : A.query st = (0,(A.query st).2) := by
    ext <;> simp [Subsingleton.elim (A.query st).1 0]
  have he : (fun sc : A.State × Hist p.d =>
      let q := A.query sc.1
      let v := (oracle p π i).answer sc.2 q (ξ sc.2.length)
      (A.update sc.1 v, sc.2 ++ [(q,v)])) =
      step p A (fun h x => (oracle p π i).answer h (0,x) ()) := by
    funext sc
    conv_lhs => rw [hq sc.1]
    rfl
  rw [he,common_agree p π A i n s h]

lemma except_one (hm : 0 < m) (hG : 0 < p.L) (hsep : 4*m*p.ε < p.L*p.D) (x : Space p.d) :
    ∃ j : Fin m, ∀ i ≠ j, 2*p.ε ≤ loss p π i x := by
  classical
  by_cases h : ∃ j, loss p π j x < 2*p.ε
  · obtain ⟨j,hj⟩ := h
    refine ⟨j,fun i hi => ?_⟩
    by_contra! hb
    have hh := mul_le_mul_of_nonneg_left (two_values π hm p.D hi (x-p.x0)) hG.le
    change p.L*value π p.D _ _ < _ at hj hb
    rcases le_total (value π p.D (some i) (x-p.x0)) (value π p.D (some j) (x-p.x0)) with h | h
    · rw [max_eq_right h] at hh
      nlinarith [mul_lt_mul_of_pos_left hj (show 0 < (2:ℝ)*m by positivity)]
    · rw [max_eq_left h] at hh
      nlinarith [mul_lt_mul_of_pos_left hb (show 0 < (2:ℝ)*m by positivity)]
  · push Not at h
    exact ⟨⟨0,hm⟩,fun i _ => h i⟩

lemma total_loss (hm : 8 ≤ m) (hG : 0 < p.L) (hε : 0 < p.ε) (hsep : 4*m*p.ε < p.L*p.D)
    (n : ℕ) (hn : 4*n ≤ m*(p.k+1)) (s : A.Seed) (ξ : ℕ → Unit) :
    5*p.ε*m ≤ 4*∑ i, loss p π i (execute (oracle p π i) A (fun _ => n) s ξ) := by
  classical
  let st := common p π A n s
  let cost := fun i => loss p π i (execute (oracle p π i) A (fun _ => n) s ξ)
  let count := fun i => visits p π i st.2
  obtain ⟨j,hj⟩ := except_one p π (by omega) hG hsep (A.output st.1)
  let k := (p.k:ℝ)+1
  have hk : 0 < k := by dsimp [k]; positivity
  have one (i : Fin m) : 2*p.ε*k ≤ k*cost i + 2*p.ε*count i + (if i=j then 2*p.ε*k else 0) := by
    have hnn := loss_nonneg p π hG.le i (execute (oracle p π i) A (fun _ => n) s ξ)
    change 0 ≤ cost i at hnn
    by_cases he : i=j
    · rw [ite_eq_left he]; nlinarith [mul_nonneg hk.le hnn, mul_nonneg hε.le (Nat.cast_nonneg (count i))]
    rw [ite_eq_right he,add_zero]
    by_cases ht : count i ≤ p.k
    · have hval : 2*p.ε ≤ cost i := by
        dsimp only [cost]
        rw [execute_agree p π A i n s ξ ht]
        exact hj i he
      nlinarith [mul_le_mul_of_nonneg_left hval hk.le, mul_nonneg hε.le (Nat.cast_nonneg (count i))]
    · have hc : k ≤ (count i:ℝ) := by
        dsimp [k]; exact_mod_cast (show p.k+1 ≤ count i by omega)
      nlinarith [mul_nonneg hk.le hnn,mul_le_mul_of_nonneg_left hc hε.le]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
  have hc : ∑ i, (count i:ℝ) ≤ n := by
    exact_mod_cast ((sum_visits p π st.2).trans_eq (common_length p π A n s))
  have hn' : 4*(n:ℝ) ≤ (m:ℝ)*k := by dsimp [k]; exact_mod_cast hn
  have hm' : (8:ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left (a := k) _ hk
  change _ ≤ k*(4*∑ i, cost i)
  nlinarith only [ht,mul_le_mul_of_nonneg_left hc hε.le,mul_le_mul_of_nonneg_left hn' hε.le,
    mul_le_mul_of_nonneg_right hm' (mul_nonneg hε.le hk.le)]

end

end LongTails.Proofs.CorruptedSharpTesting
