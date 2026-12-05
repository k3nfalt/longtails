import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentDuration

namespace LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
open LongTails.Proofs.SeparableLogisticObtuse

namespace TournamentFirings

noncomputable def weight (i:ℕ) : ℝ := 1/((i:ℝ)+1) - 1/((i:ℝ)+2)

lemma weightEq (i:ℕ) : weight i=1/(((i:ℝ)+1)*((i:ℝ)+2)) := by
  unfold weight;field_simp;ring

lemma weights (n : ℕ) : (∑ i:Fin n,weight i)=1-1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, weight i.val)+weight n=_
    rw [ih];simp only [weight,Nat.cast_succ];ring

variable {r : ℕ} [NeZero r]

def shift (i : Fin (r-1)) : Fin r := ⟨i.val+1,by have:=i.isLt;omega⟩
noncomputable def forward (i j : Fin r) : ℝ :=
  ∑ d : Fin (r-1), if j=i+shift d then weight d else 0
noncomputable def spread (i j : Fin r) : ℝ := forward i j+forward j i
noncomputable def points (f a : ℝ) (i j : Fin r) : ℝ :=
  (if i=j then 1+f else 0)-f-a*spread i j
omit [NeZero r] in
lemma forwardPos (i j : Fin r) : 0≤forward i j := by
  apply Finset.sum_nonneg
  intro k _
  split_ifs <;> simp [weightEq]; positivity
lemma sumSpread (i : Fin r) : ∑ j,spread i j=2*(1-1/(r:ℝ)) := by
  simp only [spread,forward,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun j (d:Fin (r-1))=>if j=i+shift d then weight d else 0),
      Finset.sum_comm (f:=fun j (d:Fin (r-1))=>if i=j+shift d then weight d else 0)]
  have turn (j:Fin r) (d:Fin (r-1)) : i=j+shift d ↔ j=i-shift d := by
    constructor
    · intro eq;rw [eq];simp
    · intro eq;rw [eq];simp
  simp_rw [turn]
  have nz : 1≤r := Nat.pos_of_ne_zero (NeZero.ne r)
  simp [weights,Nat.cast_sub nz];ring
lemma diagSpread (i : Fin r) : spread i i=0 := by
  suffices z : forward i i=0 by simp [spread,z]
  apply Finset.sum_eq_zero;intro d _
  apply ite_eq_right;intro eq
  have n : shift d=0 := add_left_cancel (a:=i) (by simpa using eq.symm)
  have := congrArg Fin.val n
  simp [shift] at this

noncomputable def load (r:ℕ) (f a:ℝ) := ((r:ℝ)-1)*f+2*(1-1/(r:ℝ))*a

lemma system (r2:2≤r) {f a:ℝ} (fp:0≤f) (ap:0≤a) (cap:load r f a≤1):
    Network (points (r:=r) f a) f (1-load r f a) := by
  have diag (i:Fin r):points f a i i=1:=by simp [points,diagSpread]
  have pos (i j:Fin r):0≤spread i j:=add_nonneg (forwardPos _ _) (forwardPos _ _)
  refine ⟨fun i j=>?_,diag,?_,fun j i ne=>?_,fun j i=>?_,sub_nonneg.mpr cap,fp⟩
  · unfold points spread;rw [add_comm (forward i j)];by_cases h:i=j <;> simp [h,Ne.symm]
  · intro j
    simp only [points,Finset.sum_sub_distrib,←Finset.mul_sum,sumSpread]
    simp [load];ring
  · simp [points,ne.symm];linarith only [mul_nonneg ap (pos j i)]
  · by_cases ne:i=j
    · subst j;rw [diag];norm_num
    · simp only [points,ite_eq_right (Ne.symm ne),zero_sub]
      rw [abs_of_nonpos (by linarith only [fp,mul_nonneg ap (pos j i)])]
      have top := (Finset.single_le_sum (s:=Finset.univ) (fun i _=>pos j i) (Finset.mem_univ i)).trans_eq (sumSpread j)
      have rr:2≤(r:ℝ):=by exact_mod_cast r2
      dsimp only [load] at cap
      nlinarith only [mul_le_mul_of_nonneg_left top ap,mul_nonneg (sub_nonneg.mpr rr) fp,cap]


omit [NeZero r] in
lemma locality (i j : Fin r) (ord:i.val<j.val) (w:ℕ) (len:j.val-i.val<w) :
    1/(w:ℝ)^2 ≤ spread i j := by
  let d : Fin (r-1) := ⟨j.val-i.val-1,by have:=j.isLt;omega⟩
  have fits : i.val+(shift d).val=j.val := by dsimp [shift,d];omega
  have equal : j=i+shift d := Fin.ext (by rw [Fin.val_add_eq_of_add_lt (fits.trans_lt j.isLt)];exact fits.symm)
  have one := Finset.single_le_sum (s:=Finset.univ)
    (f:=fun k:Fin (r-1)=>if j=i+shift k then weight k else 0)
    (fun k _=>by split_ifs <;> simp [weightEq]; positivity) (Finset.mem_univ d)
  have inside : weight d ≤ forward i j := by simpa only [forward,ite_eq_left equal] using one
  apply le_trans _ (inside.trans (le_add_of_nonneg_right (forwardPos j i)))
  rw [weightEq]
  have wb : (d.val:ℝ)+2≤w := by exact_mod_cast (show d.val+2≤w by dsimp [d];omega)
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_two]
  gcongr
  linarith

end TournamentFirings

namespace TournamentFirings

lemma logCost {q a : ℝ} (qp : 0≤q) (qh : q≤1/2) (K n : ℕ) (base : q^K≤a)
    (np : 0<n) : q^(K+2*Nat.log 2 n+2) ≤ a/(n:ℝ)^2 := by
  let d:=Nat.log 2 n+1
  have nn : (0:ℝ)<n:=by exact_mod_cast np
  have width : (n:ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) n).le
  have factor : q^d ≤ 1/(n:ℝ) := by
    apply (pow_le_pow_left₀ qp qh d).trans
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le nn width
  rw [show K+2*Nat.log 2 n+2=K+d+d by dsimp [d];omega,pow_add,pow_add]
  have a0 := (pow_nonneg qp K).trans base
  nlinarith only [mul_le_mul (mul_le_mul base factor (pow_nonneg qp _) a0) factor
    (pow_nonneg qp _) (mul_nonneg a0 (by positivity : 0≤1/(n:ℝ))),
    show a*(1/(n:ℝ))*(1/(n:ℝ))=a/(n:ℝ)^2 by ring]

lemma history {r K : ℕ} [NeZero r] (r3 : 3≤r) {f a q : ℝ} (fp : 0≤f) (ap : 0≤a)
    (qp : 0≤q) (qh : q≤1/2) (f1 : f≤1) (power : q^K≤a) (cap : load r f a≤1) :
    ∃ i : Fin r, ∀ t : ℕ, ∀v:Fin r→ℝ, (∀j,0≤v j) →
      ∃ l, (rows t (r-2))≤(K+12)^(r-2)*l.length ∧
        pivots (points f a) (q^t*f^(r-2)*v i) l v := by
  let tag (j:ℕ) : Fin r := Fin.ofNat r j
  have natval (j:ℕ) (fit:j<r) : (tag j).val=j := Nat.mod_eq_of_lt fit
  have laws := system (r:=r) (by omega) fp ap cap
  let tree:=balanced tag K 0 r
  have law : tree.lawful (points f a) q := by
    apply treeBound tag K 0 r r (by omega) (by omega)
    · intro i hi j hj eq
      simpa only [natval _ hi,natval _ hj] using congrArg Fin.val eq
    · intro i j n lt jr dist
      have ir:=lt.trans jr
      have ineq : tag i≠tag j := fun h=>lt.ne (by simpa only [natval _ ir,natval _ jr] using congrArg Fin.val h)
      have paid:=locality (tag i) (tag j) (by simpa only [natval _ ir,natval _ jr] using lt)
        n (by simpa only [natval _ ir,natval _ jr] using dist)
      have log:=logCost qp qh K n power (by omega)
      simp only [points,ite_eq_right ineq,zero_sub]
      have frac : a*(1/(n:ℝ)^2)=a/(n:ℝ)^2:=by ring
      linarith only [mul_le_mul_of_nonneg_left paid ap,log,frac,fp]
  let x : Book (points f a) q := ⟨tree,law,false⟩
  let P := fromTree (q:=q) laws
  refine ⟨P.head x,fun t v hv=>?_⟩
  have q1:q≤1:=by linarith
  obtain ⟨l,lb,_,emp⟩ := realization P laws qp q1 fp f1 x t v hv
  obtain ⟨len,bill⟩ := meanBill tag K 0 r r3
  let cs:=tree.costs.dropLast
  change cs.length=r-2 at len
  change (cs.map (·+1)).prod≤(K+12)^(r-2) at bill
  change volume t cs ≤ l.length at lb
  change pivots _ (q^t*f^cs.length*v (P.head x)) l v at emp
  rw [len] at emp
  have cnt:=weightedCount t cs
  rw [len] at cnt
  exact ⟨l,cnt.trans (Nat.mul_le_mul bill lb),emp⟩

end TournamentFirings

end LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision
