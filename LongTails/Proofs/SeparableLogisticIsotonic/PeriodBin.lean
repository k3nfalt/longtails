import LongTails.Proofs.SeparableLogisticIsotonic.PeriodDiscard
namespace LogisticRenewal.Motif.Segments.Division
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal
structure Bins (x:ℝ) (J:ℕ) where
  level: Fin (J+2)
  low : level=0 → x<1
  lo : level≠0 → (2:ℝ)^(level.val-1)≤x
  hi : level≠0 → x<2*(2:ℝ)^(level.val-1)
lemma bins (x:ℝ) (J:ℕ) (bound:x<(2:ℝ)^(J+1)):Nonempty (Bins x J):=by
  by_cases h:1≤x
  · obtain ⟨k,kk,l,u⟩:=Ladder.choose (Q:=2) (A:=x) (by norm_num) h le_rfl bound
    refine ⟨⟨⟨k+1,by omega⟩,fun eq=>False.elim (by have z:=congrArg Fin.val eq;change k+1=0 at z;omega),fun _=>?_,fun _=>?_⟩⟩
    · simpa using l
    · simpa [pow_succ,mul_comm] using u
  · refine ⟨⟨0,fun _=>lt_of_not_ge h,fun c=>False.elim (c rfl),fun c=>False.elim (c rfl)⟩⟩
lemma same_size {x y:ℝ} {J:ℕ} (u:Bins x J) (v:Bins y J) (good:1≤x) (eq:u.level=v.level): x≤2*y:=by
  have st:u.level≠0:=fun z=>not_lt_of_ge good (u.low z)
  have r:=v.lo (eq ▸ st);have l:=u.hi st;rw [←eq] at r;linarith
variable {a:ℕ→ℝ} {b:ℝ} {T:ℕ} (D:Division a b T)
def kept (W:ℝ) (j:Fin D.J):ℕ:=if W*D.main j≤(D.F j)^2 then D.k j else 0
lemma prototype (W c:ℝ) (J:ℕ) (many:0<∑j,D.kept W j) (b1:1≤b) (_wn:1≤W)
    (ap:∀i<T,1≤a i) (small:∀j:Fin D.J,D.F j<(2:ℝ)^(J+1)) (large:∀j:Fin D.J,D.main j<(2:ℝ)^(J+1))
    (price:∀j:Fin D.J,0≤past a (D.u j) (1/b) ∧ past a (D.u j) (1/b)≤c) (_cn:0≤c) :
    ∃ref:Fin D.J,∃selected:Finset (Fin D.J),ref∈selected ∧
      (∑j,D.kept W j)≤2*(⌈c⌉₊+1)*(J+2)^2*selected.card*D.k ref ∧
      ∀j∈selected,0<D.k j ∧ W*D.main j≤(D.F j)^2 ∧ D.F ref≤2*D.F j ∧ D.main ref≤2*D.main j ∧
        D.main j≤2*D.main ref ∧ D.F j≤2*D.F ref ∧
        |past a (D.u j) (1/b)-past a (D.u ref) (1/b)|≤1:=by
  classical
  have ex:∃j,D.kept W j≠0:=by by_contra! e;simp [e] at many
  let _:Nonempty (Fin D.J):=⟨ex.choose⟩
  let F (j:Fin D.J):=Classical.choice (bins (D.F j) J (small j))
  let R (j:Fin D.J):=Classical.choice (bins (D.main j) J (large j))
  let P (j:Fin D.J):Fin (⌈c⌉₊+1):=⟨⌊past a (D.u j) (1/b)⌋₊,by
    have eq:=Nat.floor_le (price j).1;have ub:=Nat.le_ceil c
    exact Nat.lt_succ_of_le (by exact_mod_cast (eq.trans ((price j).2.trans ub)))⟩
  let label (j:Fin D.J):Bool×Fin (⌈c⌉₊+1)×Fin (J+2)×Fin (J+2):=(decide (0<D.kept W j),P j,(F j).level,(R j).level)
  obtain ⟨ref,sp,top⟩:=select label (D.kept W)
  let S:=bin label (label ref)
  have refpos:0<D.kept W ref:=by
    by_contra! h
    have zz:D.kept W ref=0:=by omega
    rw [zz,mul_zero] at sp;omega
  have norm (j:Fin D.J) (p:0<D.kept W j):D.kept W j=D.k j ∧ W*D.main j≤(D.F j)^2:=by unfold kept at p ⊢;split <;> simp_all
  have positive (j:Fin D.J) (p:0<D.k j):1≤D.F j:=by
    have le:=Finset.sum_le_sum (s:=Finset.range (D.k j)) (fun i hi=>ap (D.u j+i) (by have last:=D.index j.isLt;have mem:=Finset.mem_range.mp hi;omega))
    have k1:(1:ℝ)≤D.k j:=by exact_mod_cast p
    exact k1.trans (by simpa [Division.F,total] using le)
  refine ⟨ref,S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,?_,?_⟩
  · rw [(norm _ refpos).1] at sp
    simpa [S,Fintype.card_prod,pow_two,Nat.mul_assoc] using sp
  · intro j hj
    have eq:label j=label ref:=(Finset.mem_filter.mp hj).2
    have status:decide (0<D.kept W j)=decide (0<D.kept W ref):=congrArg Prod.fst eq
    have pos:0<D.kept W j:=by simpa [refpos] using status
    have equalF:(F j).level=(F ref).level:=congrArg (fun z=>z.2.2.1) eq
    have equalR:(R j).level=(R ref).level:=congrArg (fun z=>z.2.2.2) eq
    have equalP:(P j).val=(P ref).val:=congrArg (fun z=>z.2.1.val) eq
    have jk:0<D.k j:=(norm j pos).1 ▸ pos
    have rk:0<D.k ref:=(norm ref refpos).1 ▸ refpos
    refine ⟨jk,(norm j pos).2,same_size (F ref) (F j) (positive ref rk) equalF.symm,
      same_size (R ref) (R j) (b1.trans (D.large _ ref.isLt)) equalR.symm,
      same_size (R j) (R ref) (b1.trans (D.large _ j.isLt)) equalR,
      same_size (F j) (F ref) (positive j jk) equalF,?_⟩
    apply abs_le.mpr
    change ⌊past a (D.u j) (1/b)⌋₊=⌊past a (D.u ref) (1/b)⌋₊ at equalP
    have e:=congrArg (fun x:ℕ=>(x:ℝ)) equalP
    constructor <;> linarith only [Nat.floor_le (price j).1,Nat.floor_le (price ref).1,Nat.lt_floor_add_one (past a (D.u j) (1/b)),Nat.lt_floor_add_one (past a (D.u ref) (1/b)),e]
end
end LogisticRenewal.Motif.Segments.Division
