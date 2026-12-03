import LongTails.Proofs.SeparableLogisticGramTrace

open LongTails.Proofs.SeparableLogisticGramTrace

namespace LongTails.Proofs.SeparableLogisticPairSchedule

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rounds (i : ι) (sub : List (ι × Bool)) : ℕ → Bool → List (ι × Bool)
  | 0, _ => []
  | m+1, b => (i,b)::(sub ++ rounds i sub m (!b))

def nested (J : ℕ) : List ι → List (ι × Bool)
  | [] => []
  | i::l => rounds i (nested J l) J false

omit [Fintype ι] [DecidableEq ι] in
lemma rounds_length (i : ι) (sub : List (ι × Bool)) (m : ℕ) (b : Bool) :
    (rounds i sub m b).length = m*(sub.length+1) := by
  induction m generalizing b with
  | zero => simp [rounds]
  | succ m ih => simp [rounds,ih,Nat.succ_mul]; omega

omit [Fintype ι] [DecidableEq ι] in
lemma size_le_length (J : ℕ) (l : List ι) (hl : l ≠ []) : J^l.length ≤ (nested J l).length := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [nested,rounds_length,List.length_cons,pow_succ]
    cases l with
    | nil => simp [nested]
    | cons j t =>
      have hh := ih (by simp)
      nlinarith [Nat.mul_le_mul_left J hh]

omit [Fintype ι] [DecidableEq ι] in
lemma rounds_mem {i j : ι} {b b' : Bool} {sub : List (ι × Bool)} {m : ℕ}
    (h : (j,b') ∈ rounds i sub m b) : j=i ∨ (j,b') ∈ sub := by
  induction m generalizing b with
  | zero => simp [rounds] at h
  | succ m ih =>
    simp only [rounds,List.mem_cons,List.mem_append] at h
    obtain h|h|h := h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr h
    · exact ih h

omit [Fintype ι] [DecidableEq ι] in
lemma nested_mem {J : ℕ} {l : List ι} {i : ι} {b : Bool} (h : (i,b) ∈ nested J l) : i ∈ l := by
  induction l with
  | nil => simp [nested] at h
  | cons j l ih =>
    obtain h|h := rounds_mem h
    · simp [h]
    · exact List.mem_cons_of_mem _ (ih h)

variable {K : (ι × Bool) → (ι × Bool) → ℝ} {s a B d D E b : ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma other_false (i : ι) (x : Bool) : (i,!x) ≠ (i,x) := by cases x <;> simp

lemma make_rounds (h : Kernel K s a B d D E) (i : ι) (sub : List (ι × Bool))
    (k : ℕ) (A U : ℝ) (hA : 0 < A) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hpair : ∀ x : Bool, b ≤ K (i,!x) (i,x)) (hkeep : ∀ x, (i,x) ∉ sub)
    (hd : d ≤ A/4) (hpow : 3/4 ≤ b^k) (hU : E+((sub.length : ℝ)+1)*D ≤ U)
    (hk : (k : ℝ)*U ≤ A/4) (hU₀ : 0 ≤ U) (hE : 0 ≤ E)
    (hsub : ∀ z : (ι × Bool) → ℝ, Feasible z → (∀ j ≠ i, ∀ x, a*(A/2-E)-D ≤ z (j,x)) →
      ∃ w, Walk K B d D E sub z w ∧ Feasible w)
    {v : (ι × Bool) → ℝ} (hv : Feasible v) (hinit : A ≤ v (i,false)) :
    ∃ w, Walk K B d D E (rounds i sub k false) v w ∧ Feasible w := by
  have build (m t : ℕ) (ht : t+m=k) (x : Bool) (v : (ι × Bool) → ℝ) (hv : Feasible v)
      (hinit : b^t*A-(t : ℝ)*U ≤ v (i,x)) :
      ∃ w, Walk K B d D E (rounds i sub m x) v w ∧ Feasible w := by
    induction m generalizing t x v with
    | zero => exact ⟨v,.nil _,hv⟩
    | succ m ih =>
      have ht' : t ≤ k := by omega
      have h1 : 3/4 ≤ b^t := hpow.trans (pow_le_pow_of_le_one hb hb' ht')
      have h2 := (mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ k by exact_mod_cast ht') hU₀).trans hk
      have hfire : A/2 ≤ v (i,x) := by linarith [mul_le_mul_of_nonneg_right h1 hA.le]
      obtain ⟨z,ez⟩ := edge_exists h hv (i,x) (by linarith)
      have hz := ez.2.2.2.2
      have hmarg : 0 ≤ v (i,x)-E := by linarith [h.shift_le]
      obtain ⟨w,ew,hw⟩ := hsub z hz (by
        intro j hj y
        have hne : (j,y) ≠ (i,x) := fun he => hj (congrArg Prod.fst he)
        have hh := edge_gain h ez hne
        have hscale := mul_le_mul (h.minor _ _ hne) (sub_le_sub_right hfire E) (by linarith [h.shift_le])
          (h.nonneg _ _)
        linarith [hv.1 (j,y)])
      have hne := other_false i x
      have hstep := edge_gain h ez hne
      have hminor := mul_le_mul_of_nonneg_right (hpair x) hmarg
      have hshadow := untouched h ew (i,!x) (hkeep _)
      have hind := mul_le_mul_of_nonneg_left hinit hb
      have htU : 0 ≤ (t : ℝ)*U := by positivity
      have hbE := mul_le_mul_of_nonneg_right hb' hE
      have hbU := mul_le_mul_of_nonneg_right hb' htU
      have hnew : b^(t+1)*A-((t+1 : ℕ) : ℝ)*U ≤ w (i,!x) := by
        rw [pow_succ,Nat.cast_succ]
        nlinarith only [hstep,hminor,hshadow,hind,htU,hbE,hbU,hU,hv.1 (i,!x)]
      obtain ⟨w',e',hw'⟩ := ih (t+1) (by omega) (!x) w hw hnew
      exact ⟨w',.cons ez (append ew e'),hw'⟩
  apply build k 0 (by omega) false v hv
  simpa using hinit

end LongTails.Proofs.SeparableLogisticPairSchedule
