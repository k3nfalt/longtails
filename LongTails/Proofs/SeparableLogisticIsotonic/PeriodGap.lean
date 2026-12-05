import LongTails.Proofs.SeparableLogisticIsotonic.PeriodBin
namespace LogisticRenewal.Motif.Segments
noncomputable section
open LogisticRenewal.Thermal
def repeats (A S:ℝ):ℕ:=max 1 ⌊S/A⌋₊
lemma repeat_bounds {A b S V:ℝ} (bp:0<b) (ba:b≤A) (bs:b≤S) (vs:V≤S^2) (va:V≤A*S):
  let m:=repeats A S
  1≤m ∧ (m:ℝ)≤1+S/A ∧ b≤S/m ∧ S/m≤2*A ∧ (m:ℝ)*V≤S^2:=by
  have ap:=bp.trans_le ba;have sp:=bp.trans_le bs
  have pos:0≤S/A:=div_nonneg sp.le ap.le
  have ub:=Nat.floor_le pos;have lb:=Nat.lt_floor_add_one (S/A)
  dsimp only
  unfold repeats;by_cases top:1≤⌊S/A⌋₊
  · rw [max_eq_right top]
    have one:(1:ℝ)≤⌊S/A⌋₊:=by exact_mod_cast top
    have mp:(0:ℝ)<⌊S/A⌋₊:=zero_lt_one.trans_le one
    have lower:= (le_div_iff₀ ap).mp ub
    refine ⟨top,by linarith, (le_div_iff₀ mp).mpr ?_,(div_le_iff₀ mp).mpr ?_,?_⟩
    · nlinarith only [lower,mul_le_mul_of_nonneg_right ba mp.le]
    · have hi:=(div_lt_iff₀ ap).mp lb
      nlinarith only [hi,mul_le_mul_of_nonneg_right one ap.le]
    · nlinarith only [mul_le_mul_of_nonneg_left va mp.le,mul_le_mul_of_nonneg_right lower sp.le]
  · rw [max_eq_left (Nat.le_of_not_ge top)]
    have z:⌊S/A⌋₊=0:=by omega
    rw [z] at lb;norm_num at lb
    norm_num;exact ⟨pos,bs,by linarith only [(div_lt_one ap).mp lb,ap],vs⟩

def jump (sel:ℕ→Prop) [DecidablePred sel] (stop j:ℕ):ℕ:=by
 classical
 exact if sel j then j+1 else if h : ∃ i : ℕ, j < i ∧ i < stop ∧ sel i then Nat.find h else j+1
lemma jump_gt (sel:ℕ→Prop) [DecidablePred sel] (stop j:ℕ):j<jump sel stop j:=by
  unfold jump;split
  · omega
  · split
    · rename_i ex;exact (Nat.find_spec ex).1
    · omega
lemma jump_le (sel:ℕ→Prop) [DecidablePred sel] {stop j x:ℕ} (lt:j<x) (xl:x<stop) (yes:sel x):
    jump sel stop j≤x:=by
  classical
  have hit:∃ i : ℕ, j < i ∧ i < stop ∧ sel i:=⟨x,lt,xl,yes⟩
  by_cases sj:sel j
  · simp only [jump,ite_eq_left sj];omega
  · simp only [jump,ite_eq_right sj,dite_eq_left hit]
    exact Nat.find_min' hit (show j < x ∧ x < stop ∧ sel x from ⟨lt,xl,yes⟩)
lemma jump_good (sel:ℕ→Prop) [DecidablePred sel] {stop j x:ℕ} (skip:¬sel j) (lt:j<x) (xl:x<stop) (yes:sel x):
    sel (jump sel stop j):=by
  classical
  have hit:∃ i : ℕ, j < i ∧ i < stop ∧ sel i:=⟨x,lt,xl,yes⟩
  simp only [jump,ite_eq_right skip,dite_eq_left hit]
  exact (Nat.find_spec hit).2.2
structure Cuts (sel:ℕ→Prop) (stop:ℕ) where
  t : ℕ→ℕ
  N : ℕ
  zero : t 0=0
  mono : StrictMono t
  end_ : t N=stop
  keep : ∀j<N,sel (t j) → t (j+1)=t j+1
  empty_ : ∀j<N,¬sel (t j) → j+1<N ∧ sel (t (j+1))
  onto : ∀x<stop, sel x → ∃j<N,t j=x
def partition (sel:ℕ→Prop) [DecidablePred sel] (last:ℕ) (hl:sel last):Cuts sel (last+1):=by
  classical
  let t:=Nat.rec (motive:=fun _=>ℕ) 0 (fun _ j=>jump sel (last+1) j)
  have step j:t (j+1)=jump sel (last+1) (t j):=rfl
  have mono:StrictMono t:=strictMono_nat_of_lt_succ (fun j=>jump_gt sel _ _)
  have s0:t 0=0:=rfl
  let j:=owner t last
  have st:t j≤last ∧ last<t (j+1):=owner_slot t s0 mono last
  have reached:t j=last:=by
    by_contra! ne;have lt:t j<last:=by omega
    have fin:t (j+1)≤last:=jump_le sel lt (Nat.lt_succ_self _) hl
    omega
  have final:t (j+1)=last+1:=by rw [step,reached,jump,ite_eq_left hl]
  refine ⟨t,j+1,s0,mono,final,fun i _ yes=>by rw [step,jump,ite_eq_left yes],?_,?_⟩
  · intro i il nsel
    have early:i<j:=by
      by_contra! no
      have e:i=j:=by omega
      apply nsel;rw [e,reached];exact hl
    have lt:t i<last:=reached ▸ mono early
    have ex:∃r,t i<r ∧ r<last+1 ∧ sel r:=⟨last,lt,Nat.lt_succ_self _,hl⟩
    exact ⟨by omega,jump_good sel nsel lt (Nat.lt_succ_self _) hl⟩
  · intro x xl yes
    let k:=owner t x;have hit:t k≤x ∧ x<t (k+1):=owner_slot t s0 mono x
    have kj:k<j+1:=by by_contra! bad;have use:=mono.monotone bad;omega
    refine ⟨k,kj,?_⟩
    rcases lt_or_eq_of_le hit.1 with lt|eq
    swap;exact eq
    have ex:∃r,t k<r ∧ r<last+1 ∧ sel r:=⟨x,lt,xl,yes⟩
    have bound:t (k+1)≤x:=jump_le sel lt xl yes
    omega
end
end LogisticRenewal.Motif.Segments
