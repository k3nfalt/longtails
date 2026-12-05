import LongTails.Proofs.SeparableLogisticRelay.CollisionCalendar
import Mathlib.Tactic
namespace LogisticUniformCollision.IntegerSeed
open Real Set
structure Counts where
  first:ℕ
  second:ℕ
  third:ℕ
deriving Inhabited,DecidableEq
noncomputable def height (m:ℕ):ℝ:=4*(m:ℝ)+3/2
noncomputable def level (n:Counts):ℝ:=(n.third:ℝ)+1/2
def cap (m:ℕ):ℕ:=4*m+1
noncomputable def pitch (m:ℕ):ℝ:=3/4-1/(8*height m)
noncomputable def frame (m:ℕ) (δ s:ℝ):Frame:=⟨δ,pitch m,1+4*pitch m,s⟩
noncomputable def state (n:Counts) (f:Frame):State:=
  ⟨(n.first:ℝ)-n.second-f.θ*level n,f.δ*((n.second:ℝ)+1/2-f.k*level n),f.s*level n⟩
def residue (n:Counts):ℤ:=8*((n.first:ℤ)-n.second)-6*(n.third:ℤ)-3
def slow (n:Counts):ℤ:=(n.second:ℤ)-n.third+4*((n.second:ℤ)-n.first)
lemma normal (m:ℕ) (n:Counts) (δ s:ℝ):
    let V:=height m;let f:=frame m δ s;let w:=state n f
    0<V ∧ 0<level n ∧
    w.lam=(residue n:ℝ)/8+level n/(8*V) ∧ w.E=δ*((slow n:ℝ)+4*w.lam) ∧ f.θ*V=3*m+1:=by
  intro V f w
  have vp:0<V:=by dsimp only [V,height];positivity
  have lp:0<level n:=by dsimp only [level];positivity
  refine ⟨vp,lp,?_,?_,?_⟩
  · dsimp only [w,state,f,frame,pitch,V,residue,level];push_cast;ring
  · dsimp only [w,state,f,frame,slow,level];push_cast;ring
  · dsimp only [f,frame,pitch];change (3/4-1/(8*V))*V=3*(m:ℝ)+1
    field_simp;dsimp only [V,height];ring
lemma phase (m:ℕ) (n:Counts) (δ s:ℝ) (lt:n.third≤cap m):
    let V:=height m;let f:=frame m δ s;let w:=state n f
    (0<w.lam →1/8+level n/(8*V)≤w.lam) ∧ (w.lam=0→n.third=cap m):=by
  intro V f w
  obtain ⟨vp,lp,e,_,_⟩:=normal m n δ s
  change w.lam=(residue n:ℝ)/8+level n/(8*V) at e
  have ord:level n≤V:=by
    have zz:(n.third:ℝ)≤(cap m:ℝ):=by exact_mod_cast lt
    dsimp only [level,V,height,cap] at *;push_cast at zz;linarith only [zz]
  have q:level n/(8*V)≤1/8:=by rw [div_le_iff₀ (by positivity)];linarith only [ord]
  have odd:(residue n:ℤ)≤ -1 ∨ 1≤residue n:=by dsimp only [residue];omega
  have pos:0<level n/(8*V):=by positivity
  constructor
  · intro h
    rcases odd with neg|yes
    · have z:(residue n:ℝ)≤ -1:=by exact_mod_cast neg
      linarith only [z,q,e,h]
    · have z:(1:ℝ)≤(residue n:ℝ):=by exact_mod_cast yes
      linarith only [z,e]
  · intro z
    by_contra! ne
    have strict:n.third<cap m:=Nat.lt_of_le_of_ne lt ne
    have st:(n.third:ℝ)<(cap m:ℝ):=by exact_mod_cast strict
    have l:level n<V:=by dsimp only [level,V,height,cap] at st ⊢;push_cast at st;linarith only [st]
    have frac:level n/(8*V)<1/8:=by rw [div_lt_iff₀ (by positivity)];linarith only [l]
    rcases odd with n0|n1
    · have v:(residue n:ℝ)≤ -1:=by exact_mod_cast n0
      linarith only [v,e,frac,z]
    · have v:(1:ℝ)≤(residue n:ℝ):=by exact_mod_cast n1
      linarith only [v,e,pos,z]
end LogisticUniformCollision.IntegerSeed
