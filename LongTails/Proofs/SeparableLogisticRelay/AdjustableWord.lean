import LongTails.Proofs.SeparableLogisticRelay.AdjustableGuard
namespace LogisticUniformCollision.Adjustable
open Real Set
noncomputable def phase : Fin 12→ℝ :=
  ![-3/8,5/8,-9/8,-1/8,7/8,-7/8,1/8,-13/8,-5/8,3/8,-11/8,-3/8]
def sites : Fin 12→ℕ:=![0,0,1,1,1,2,2,3,3,3,4,4]
def side (j:Fin 11):ℕ:=![0,1,0,0,1,0,1,0,0,1,0] j
noncomputable def total (J:ℕ):ℝ:=4*(J:ℝ)+5/2
noncomputable def count (J:ℕ) (i:Fin 12):ℝ:=4*(J:ℝ)+sites i+1/2
noncomputable def point (f:Frame) (J:ℕ) (i:Fin 12):State:=location f (count J i) (phase i)
lemma scheduled (f:Frame) (θ:f.θ=3/4) (J:ℕ) (i:Fin 11):
    point f J i.succ=(point f J i.castSucc).add f (1-side i) (side i) (side i):=by
  fin_cases i <;> norm_num [point,location,count,sites,phase,side,State.add,θ] <;> ring <;> simp
lemma rollover (f:Frame) (J:ℕ):point f J 11=point f (J+1) 0:=by
  norm_num [point,count,sites,phase,Nat.cast_succ,location];ring; simp
lemma first (f:Frame) (θ:f.θ=3/4):point f 0 0=State.start f:=by
  norm_num [point,count,sites,phase,location,State.start,θ];ring; simp
lemma final (f:Frame) (J:ℕ):point f J 6=location f (total J) (1/8):=by
  norm_num [point,count,sites,phase,total];congr 1; ring
lemma word_bound {f:Frame} {J k:ℕ} (i:Fin 11) (before:k<J ∨ k=J ∧ (i:ℕ)<6)
    (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10)) (dp:0≤f.δ) (du:f.δ≤1/1000) (sp:0≤f.s)
    (touch:|total J*drift f-f.b/8|≤f.δ):
    let w:=point f k i.castSucc
    (side i=0 ∧ w.first≤ -(1/20) ∧ 1/20≤w.second f ∧ 1/20≤w.third f) ∨
      (side i=1 ∧ 1/20≤w.first ∧ w.second f≤ -(1/20) ∧ w.third f≤ -f.δ):=by
  intro w
  have signs:∀l:Fin 11, (side l=0 ∧ phase l.castSucc≤ -1/8) ∨
      (side l=1 ∧ 3/8≤phase l.castSucc) ∨ (side l=1 ∧ l=6 ∧ phase l.castSucc=1/8):=by
    intro l;fin_cases l <;> norm_num [phase,side]
  have comp:(k:ℝ)≤J:=by exact_mod_cast (by omega : k≤J)
  have diff {a:ℕ} (lt:a<J):(a:ℝ)+1≤J:=by exact_mod_cast (show a+1≤J by omega)
  have slot:sites i.castSucc≤4:=by fin_cases i <;> decide
  have slot':(sites i.castSucc:ℝ)≤4:=by exact_mod_cast slot
  have early:(i:ℕ)<6 → sites i.castSucc≤2:=by intro h;fin_cases i <;> norm_num [sites] at *
  have ord:count k i.castSucc≤total J:=by
    rcases before with lt|⟨eq,lim⟩
    · dsimp only [count,total];linarith only [diff lt,slot']
    · have lo:(sites i.castSucc:ℝ)≤2:=by exact_mod_cast early lim
      dsimp only [count,total];rw [eq];linarith only [lo]
  have zp:0≤count k i.castSucc:=by dsimp only [count];positivity
  obtain neg|pos|⟨one,six,p⟩:=signs i
  · rcases reserves θ kr dp du sp zp ord rfl touch (Or.inl neg.2) with live|none
    · exact Or.inl ⟨neg.1,live.2⟩
    · linarith only [none.1,neg.2]
  · rcases reserves θ kr dp du sp zp ord rfl touch (Or.inr (Or.inl pos.2)) with none|live
    · linarith only [none.1,pos.2]
    · exact Or.inr ⟨pos.1,live.2⟩
  · have kt:k<J:=by rcases before with h|⟨_,h⟩;exact h;rw [six] at h;norm_num at h
    have slack:count k i.castSucc+4≤total J:=by rw [six];norm_num [count,sites,total];linarith only [diff kt]
    rcases reserves θ kr dp du sp zp ord rfl touch (Or.inr (Or.inr ⟨p,slack⟩)) with none|live
    · linarith only [none.1,p]
    · exact Or.inr ⟨one,live.2⟩
end LogisticUniformCollision.Adjustable
