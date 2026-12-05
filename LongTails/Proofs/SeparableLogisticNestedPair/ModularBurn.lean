import LongTails.Proofs.SeparableLogisticNestedPair.Startup

namespace LongTails.Proofs.SeparableLogisticNestedPair.ModularBurn

open SeparableLogisticMixedBurn (State Good terminal)
open SeparableLogisticShiftedBurn (advance index)
open Startup (integerState tight)

def period (N : ℤ) := 95*N-8
def phase (x : State) := 17*x.v-16*x.u-8*x.t
def residue (N m e : ℤ) (x : State) := e*period N+m*phase x
def next (N m e : ℤ) (x : State) :=
  e+(if residue N m e x<0 then 1 else 0)-(if x.t=1 then 1 else 0)
def counter (N m : ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => next N m (counter N m i) (integerState N i)
def tracked (D m r t : ℤ) : Prop :=
  if t= -3 then -D+2*m≤r ∧ r≤34*m else -32*m≤r ∧ r<D

lemma step {N m e : ℤ} {x:State} (ok:Good N x) (mp:0<m) (room:100*m<period N)
    (h:tracked (period N) m (residue N m e x) x.t) :
    tracked (period N) m (residue N m (next N m e x) (advance N x)) (advance N x).t := by
  rcases ok.1 with t|t|t <;> by_cases sg:residue N m e x<0 <;> by_cases i:index N x<0 <;>
    simp only [tracked,t,ite_true,ite_false,show ¬(-1:ℤ)= -3 by decide,show ¬(1:ℤ)= -3 by decide] at h <;>
    simp only [next,sg,ite_true,ite_false] <;>
    simp only [advance,t,i,ite_true,ite_false,show ¬(-1:ℤ)= -3 by decide,show ¬(-3:ℤ)=1 by decide,
      show ¬(-1:ℤ)=1 by decide,tracked,residue,phase] <;>
    dsimp only [residue,phase] at h sg <;> rw [t] at h sg <;>
    (try simp only [not_lt] at sg) <;> constructor <;> nlinarith only [h.1,h.2,sg,mp,room]

lemma horizon {N m:ℤ} (mp:0<m) (room:100*m<period N) {b:ℕ}
    (good:∀i<b,Good N (integerState N i)) :
    ∀i≤b,tracked (period N) m (residue N m (counter N m i) (integerState N i)) (integerState N i).t := by
  intro i
  induction i with
  | zero =>
    intro _
    change -32*m≤0*period N+m*(17*1-16*1-8*(-1)) ∧ 0*period N+m*(17*1-16*1-8*(-1))<period N
    constructor <;> linarith
  | succ i ih =>
    intro cap
    rw [counter,Startup.integer_succ]
    exact step (good i (by omega)) mp room (ih (by omega))

lemma attained {N m e : ℤ} {x:State} (mp:0<m) (room:100*m<period N)
    (stop:terminal N x) (h:tracked (period N) m (residue N m e x) x.t) : e=m := by
  obtain ⟨t,u,v⟩:=stop
  have a:phase x= -(period N):=by dsimp only [phase,period];rw [t,u,v];ring
  simp only [tracked,t,show ¬(-1:ℤ)= -3 by decide,ite_false,residue,a] at h
  by_contra ne
  have pos:0<period N:=by omega
  rcases lt_or_gt_of_ne ne with l|l
  · have q:=mul_le_mul_of_nonneg_right (show e≤m-1 by omega) pos.le
    nlinarith only [q,h.1,room,mp]
  · have q:=mul_le_mul_of_nonneg_right (show m+1≤e by omega) pos.le
    nlinarith only [q,h.2]

lemma no_early_zero {N m e : ℤ} {x:State} (large:100≤N) (odd:Odd N) (cop:IsCoprime (period N) m)
    (good:Good N x) (close:tight N x) (live:¬terminal N x) : residue N m e x≠0 := by
  intro eq
  have d:period N∣m*phase x:=⟨-e,by dsimp only [residue] at eq;nlinarith only [eq]⟩
  obtain ⟨k,hk⟩:=cop.dvd_of_dvd_mul_left d
  have p0:0<period N:=by dsimp [period];omega
  have lim: -(2*period N)<phase x ∧ phase x<2*period N:=by
    rcases good with ⟨t,l,u,v,v',_⟩
    dsimp only [period,phase]
    rcases t with t|t|t <;> omega
  have k0:-1≤k ∧ k≤1:=by
    constructor
    · by_contra! z
      have b:=mul_le_mul_of_nonneg_left (show k≤ -2 by omega) p0.le
      nlinarith only [b,hk,lim.1]
    · by_contra! z
      have b:=mul_le_mul_of_nonneg_left (show 2≤k by omega) p0.le
      nlinarith only [b,hk,lim.2]
  have nz:Startup.value N (-k) x≠0:=(Startup.sign large good close odd (by omega) live).1
  apply nz
  change -k*period N+17*x.v-16*x.u-8*x.t=0
  dsimp only [phase] at hk
  nlinarith only [hk]

end LongTails.Proofs.SeparableLogisticNestedPair.ModularBurn
