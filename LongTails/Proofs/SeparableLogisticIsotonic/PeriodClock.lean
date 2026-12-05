import LongTails.Proofs.SeparableLogisticIsotonic.PeriodAdvance
import LongTails.Proofs.SeparableLogisticIsotonic.ThermalPartition
namespace LogisticRenewal.Period.Clock
noncomputable section
open LogisticRenewal.Thermal
variable {n m:ℕ}

def width (n:ℕ) (sel:Fin m→Bool) (j:ℕ):ℕ:=if h:j<m then if sel ⟨j,h⟩ then n else 0 else 0
def ends (n:ℕ) (sel:Fin m→Bool):ℕ→ℕ
 | 0=>0
 | j+1=>ends n sel j+width n sel j+1
lemma inc (n:ℕ) (sel:Fin m→Bool):StrictMono (ends n sel):=strictMono_nat_of_lt_succ (fun j=>by simp only [ends];omega)
def block (n:ℕ) (sel:Fin m→Bool) (t:Fin (ends n sel m)):Fin m:=⟨owner (ends n sel) t,by
  have st:=owner_slot _ rfl (inc n sel) t
  by_contra! bad;have le:= (inc n sel).monotone bad;omega⟩
def off (n:ℕ) (sel:Fin m→Bool) (t:Fin (ends n sel m)):ℕ:=t.val-ends n sel (block n sel t)
lemma locate (n:ℕ) (sel:Fin m→Bool) (t:Fin (ends n sel m)):
    ends n sel (block n sel t)+(off n sel t)=t.val ∧ off n sel t≤width n sel (block n sel t):=by
  have st:=owner_slot (ends n sel) rfl (inc n sel) t
  change ends n sel (owner _ t)+(_-ends n sel (owner _ t))=_ ∧ _-ends n sel (owner _ t)≤width n sel (owner _ t)
  simp only [ends] at st;omega
def tick (n:ℕ) (sel:Fin m→Bool) (j:Fin m) (k:ℕ) (hk:k≤width n sel j):Fin (ends n sel m):=
  ⟨ends n sel j+k, by have lim:ends n sel j+width n sel j+1≤ends n sel m:=(inc n sel).monotone j.isLt; omega⟩
lemma inverse (n:ℕ) (sel:Fin m→Bool) (j:Fin m) (k:ℕ) (hk:k≤width n sel j):
    block n sel (tick n sel j k hk)=j ∧ off n sel (tick n sel j k hk)=k:=by
  have eq:block n sel (tick n sel j k hk)=j:=by apply Fin.ext;apply owner_at _ rfl (inc n sel);exact Nat.le_add_right ..;change _<ends n sel j+width n sel j+1;change ends n sel j+k<_;omega
  exact ⟨eq,by rw [off,eq];simp [tick]⟩
lemma tick_off (n:ℕ) (sel:Fin m→Bool) (t:Fin (ends n sel m)):
    tick n sel (block n sel t) (off n sel t) (locate n sel t).2=t:=Fin.ext (locate n sel t).1

def phase (n:ℕ) (sel:Fin m→Bool) (t:Fin (ends n sel m)):Option (Fin n):=
  if h:off n sel t<width n sel (block n sel t) then some ⟨off n sel t,by
    have s:width n sel (block n sel t)≤n:=by unfold width;split <;> simp_all;split <;> omega
    omega⟩ else none
lemma width_eq (n:ℕ) (sel:Fin m→Bool) (j:Fin m):width n sel j=if sel j then n else 0:=by simp [width,j.isLt]
lemma fine_tick (sel:Fin m→Bool) (t:Fin (ends n sel m)) (i:Fin n) (h:phase n sel t=some i):
    sel (block n sel t)=true ∧ (off n sel t)=i.val:=by
  unfold phase at h;split at h
  · rename_i q;have eq:=Option.some.inj h;have st:sel (block n sel t)=true:=by
      cases bad:sel (block n sel t) with
      | false=>simp [width_eq,bad] at q
      | true=>rfl
    exact ⟨st,congrArg Fin.val eq⟩
  · contradiction
lemma outer_tick (n:ℕ) (sel:Fin m→Bool) (t:Fin (ends n sel m)) (h:phase n sel t=none):
   off n sel t=width n sel (block n sel t):=by
  unfold phase at h;split at h
  · contradiction
  · have q:=(locate n sel t).2;omega
lemma decode_fine (sel:Fin m→Bool) (j:Fin m) (s:sel j=true) (i:Fin n):
    phase n sel (tick n sel j i (by rw [width_eq,s];exact i.isLt.le))=some i:=by
  unfold phase;have inv:=inverse n sel j i (by rw [width_eq,s];exact i.isLt.le)
  split
  · congr 1;exact Fin.ext inv.2
  · rename_i bad;rw [inv.1,inv.2,width_eq,s] at bad;exact False.elim (bad i.isLt)
lemma decode_outer (n:ℕ) (sel:Fin m→Bool) (j:Fin m):
    phase n sel (tick n sel j (width n sel j) le_rfl)=none:=by
  unfold phase;have inv:=inverse n sel j (width n sel j) le_rfl
  split
  · rename_i bad;rw [inv.1,inv.2] at bad;omega
  · rfl
lemma outer_before_fine (sel:Fin m→Bool) (t:Fin (ends n sel m)) (j:Fin m) (_h:phase n sel t≠none):
    tick n sel j (width n sel j) le_rfl<t ↔ j<block n sel t:=by
  have a:=locate n sel t
  by_cases lt:j<block n sel t
  · have le:= (inc n sel).monotone (show j.val+1≤(block n sel t).val from lt)
    change ends n sel j+width n sel j+1≤_ at le
    exact iff_of_true (show _ by change ends n sel j+width n sel j<t.val;omega) lt
  · have le:= (inc n sel).monotone (show (block n sel t).val≤j.val from Nat.le_of_not_gt lt)
    have bound:t.val≤ends n sel j+width n sel j:=by
      by_cases same:j=block n sel t
      · subst j;omega
      · have inc2:=(inc n sel).monotone (show (block n sel t).val+1≤j.val by exact lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm same))
        change ends n sel _+width n sel _+1≤_ at inc2;omega
    exact iff_of_false (show ¬_ by change ¬ends n sel j+width n sel j<t.val;omega) lt
end
end LogisticRenewal.Period.Clock
