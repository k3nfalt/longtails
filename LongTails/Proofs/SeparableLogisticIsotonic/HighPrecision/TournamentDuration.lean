import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentClock

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Proofs.SeparableLogisticObtuse

namespace TournamentFirings

def rows (t d : ℕ) : ℕ := (t+d).choose d

lemma cellsStep (t d : ℕ) : rows (t+1) (d+1) = rows (t+1) d + rows t (d+1) := by
  simp only [rows,show t+1+(d+1)=(t+1+d)+1 by omega,Nat.choose_succ_succ]
  rw [show t+1+d=t+(d+1) by omega]

lemma cells_mono (t d : ℕ) : rows t d ≤ rows (t+1) d :=
  Nat.choose_le_choose d (by omega)

lemma cellStripe (t d w : ℕ) : rows (t+w) (d+1) ≤ w*rows (t+w) d+rows t (d+1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [show t+(w+1)=t+w+1 by omega,cellsStep,Nat.add_mul,Nat.one_mul]
    have inc := Nat.mul_le_mul_left w (cells_mono (t+w) d)
    omega

lemma cellBase (t d : ℕ) : rows t (d+1) ≤ (t+1)*rows t d := by
  have seed := cellStripe 0 d t
  simp only [Nat.zero_add,rows,Nat.choose_self] at seed
  change (t+(d+1)).choose (d+1)≤(t+1)*(t+d).choose d
  rw [Nat.add_mul,Nat.one_mul]
  have positive := Nat.choose_pos (show d≤t+d by omega)
  omega

lemma weightedCount (t : ℕ) (cs : List ℕ) :
    rows t cs.length ≤ (cs.map (·+1)).prod * volume t cs := by
  induction tcs : t+cs.length using Nat.strong_induction_on generalizing t cs with
  | h N ih =>
    cases cs with
    | nil => simp [rows,volume]
    | cons k ls =>
      let w := k+1
      have tail := ih (t+ls.length) (by simp at tcs; omega) t ls rfl
      have pay := Nat.mul_le_mul_left w tail
      rw [volume,List.map_cons,List.prod_cons,List.length_cons]
      by_cases fit : w≤t
      · rw [ite_eq_left fit,Nat.mul_add]
        have down := ih (t-w+(k::ls).length) (by dsimp [w];simp at tcs ⊢;omega) (t-w) (k::ls) rfl
        have strip := cellStripe (t-w) ls.length w
        rw [Nat.sub_add_cancel fit] at strip
        simp only [List.length_cons,List.map_cons,List.prod_cons] at down
        exact strip.trans (Nat.add_le_add (by simpa [Nat.mul_assoc,w] using pay) down)
      · rw [ite_eq_right fit,Nat.add_zero]
        have top : t+1≤w := by omega
        exact (cellBase t ls.length).trans ((Nat.mul_le_mul_right _ top).trans (by simpa [w,Nat.mul_assoc] using pay))

end TournamentFirings

namespace TournamentFirings

variable {ι : Type} [DecidableEq ι]

def balanced (tag : ℕ → ι) (K lo n : ℕ) : Tree ι :=
  if h : n≤1 then .leaf (tag lo)
  else .join (K+2*Nat.log 2 n+1)
    (balanced tag K lo (n/2)) (balanced tag K (lo+n/2) (n-n/2))
termination_by n
decreasing_by all_goals omega

def excess (K : ℕ) (cs : List ℕ) := (cs.map (fun u=>u+1-K)).sum

omit [DecidableEq ι] in
lemma treeBill (tag : ℕ→ι) (K lo n : ℕ) (pos : 0<n) :
    let cs := (balanced tag K lo n).costs
    cs.length+1=n ∧ excess K cs+2*Nat.log 2 n+6≤6*n ∧ ∀ u∈cs,K≤u+1 := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases hn : n≤1
    · have eq : n=1:=by omega
      subst n;simp [balanced,Tree.costs,excess]
    · have left := ih (n/2) (by omega) lo (by omega)
      have right := ih (n-n/2) (by omega) (lo+n/2) (by omega)
      dsimp only at left right ⊢
      rw [balanced,dite_eq_right hn]
      simp only [Tree.costs,List.length_append,List.length_cons,List.length_nil]
      have log := Nat.log_of_one_lt_of_le (b:=2) (n:=n) (by decide) (by omega)
      have order := Nat.log_mono_right (b:=2) (show n/2≤n-n/2 by omega)
      refine ⟨by omega,?_,?_⟩
      · simp only [excess,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil] at left right ⊢
        omega
      · intro u hu
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with (h|h)|h
        · exact left.2.2 u h
        · exact right.2.2 u h
        · omega

lemma treeNodes (tag : ℕ→ι) (K lo n : ℕ) (pos : 0<n) :
    ∀ i∈(balanced tag K lo n).labels, ∃j,lo≤j ∧ j<lo+n ∧ i=tag j := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    rw [balanced];split
    · intro i h;exact ⟨lo,by omega,by omega,by simpa [Tree.labels] using h⟩
    · rename_i hn
      intro i h
      rcases Finset.mem_union.mp h with hit|hit
      · obtain ⟨j,jl,jr,eq⟩:=ih (n/2) (by omega) lo (by omega) i hit
        exact ⟨j,jl,by omega,eq⟩
      · obtain ⟨j,jl,jr,eq⟩:=ih (n-n/2) (by omega) (lo+n/2) (by omega) i hit
        exact ⟨j,by omega,by omega,eq⟩

lemma treeBound (tag : ℕ→ι) (K lo n r : ℕ) (pos : 0<n) (fits : lo+n≤r)
    (G : ι→ι→ℝ) (q : ℝ) (inj : ∀i<r,∀j<r,tag i=tag j→i=j)
    (edge : ∀ i j len : ℕ, i<j → j<r → j-i<len →
      G (tag i) (tag j) ≤ -(q^(K+2*Nat.log 2 len+2))) :
    (balanced tag K lo n).lawful G q := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    rw [balanced];split
    · trivial
    · rename_i hn
      refine ⟨ih (n/2) (by omega) lo (by omega) (by omega),
        ih (n-n/2) (by omega) (lo+n/2) (by omega) (by omega),?_,?_⟩
      · apply Finset.disjoint_left.mpr
        intro i li ri
        obtain ⟨j,jl,jr,eq⟩:=treeNodes _ _ _ _ (by omega : 0<n/2) i li
        obtain ⟨k,kl,kr,e2⟩:=treeNodes _ _ _ _ (by omega : 0<n-n/2) i ri
        have := inj j (by omega) k (by omega) (eq.symm.trans e2)
        omega
      · intro a ha b hb
        obtain ⟨j,jl,jr,eq⟩:=treeNodes _ _ _ _ (by omega : 0<n/2) a ha
        obtain ⟨k,kl,kr,e2⟩:=treeNodes _ _ _ _ (by omega : 0<n-n/2) b hb
        rw [eq,e2]
        exact edge j k n (by omega) (by omega) (by omega)

end TournamentFirings

namespace TournamentFirings

lemma sharpProduct (w : List ℕ) (K : ℕ) (kp : 0<K) :
    (w.prod : ℝ)≤(K:ℝ)^w.length*Real.exp (((w.sum:ℝ)-w.length*K)/K) := by
  have hp : 0<(K:ℝ) := by exact_mod_cast kp
  induction w with
  | nil => simp
  | cons a l ih =>
    have cell : (a:ℝ)≤(K:ℝ)*Real.exp (((a:ℝ)-K)/K) := by
      have e := Real.add_one_le_exp (((a:ℝ)-K)/K)
      have id : (a:ℝ)/K=((a:ℝ)-K)/K+1 := by field_simp; ring
      rw [mul_comm,←div_le_iff₀ hp,id];exact e
    have both := mul_le_mul cell ih (Nat.cast_nonneg l.prod) (by positivity)
    simp only [List.prod_cons,List.length_cons,List.sum_cons,Nat.cast_mul,Nat.cast_succ,Nat.cast_add]
    rw [show ((a:ℝ)+l.sum-(l.length+1)*K)/K =
      ((a:ℝ)-K)/K+((l.sum:ℝ)-l.length*K)/K by ring,Real.exp_add,pow_succ]
    convert both using 1; ring

lemma budgetProd (w : List ℕ) {K : ℕ} (kp : 0<K) (limit : w.sum≤w.length*K) :
    w.prod ≤ K^w.length := by
  have p : 0<(K:ℝ) := by exact_mod_cast kp
  have sum : (w.sum:ℝ)≤w.length*(K:ℝ) := by exact_mod_cast limit
  have e : Real.exp (((w.sum:ℝ)-w.length*K)/K) ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr sum) p.le)
  have bound := (sharpProduct w K kp).trans (mul_le_mul_of_nonneg_left e (pow_nonneg p.le _))
  rw [mul_one] at bound
  exact_mod_cast bound

lemma sumClock (K : ℕ) (l : List ℕ) (floor : ∀ i ∈ l, K ≤ i + 1) :
    (l.map (·+1)).sum = K*l.length+excess K l := by
  induction l with
  | nil => simp [excess]
  | cons a t ih =>
    have tail:=ih (fun i hi=>floor i (List.mem_cons_of_mem a hi))
    have first:=floor a (List.mem_cons_self)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,excess] at tail ⊢
    omega

lemma meanBill {ι : Type} (tag : ℕ→ι) (K lo n : ℕ) (n3 : 3≤n) :
    let cs := (balanced tag K lo n).costs.dropLast
    cs.length=n-2 ∧ (cs.map (·+1)).prod≤(K+12)^(n-2) := by
  classical
  dsimp only
  let l:=(balanced tag K lo n).costs
  obtain ⟨len,ex,hfloor⟩:=treeBill tag K lo n (by omega)
  change l.length+1=n at len
  change excess K l+2*Nat.log 2 n+6≤6*n at ex
  change ∀ i ∈ l, K ≤ i + 1 at hfloor
  have size : l.dropLast.length=n-2 := by rw [List.length_dropLast];omega
  refine ⟨size,?_⟩
  rw [←size,←List.length_map (f:=(·+1:ℕ→ℕ)) (as:=l.dropLast)]
  apply budgetProd _ (by omega)
  have nonempty : l≠[] := by intro h; rw [h] at len;simp at len;omega
  have extr : excess K l.dropLast ≤ excess K l := by
    conv_rhs => rw [← List.dropLast_append_getLast nonempty]
    simp [excess]
  rw [sumClock _ _ (fun i hi=>hfloor i ((List.dropLast_sublist (l:=l)).subset hi)),List.length_map]
  change K*l.dropLast.length+excess K l.dropLast≤l.dropLast.length*(K+12)
  rw [Nat.mul_add,Nat.mul_comm _ K]
  omega

end TournamentFirings

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
