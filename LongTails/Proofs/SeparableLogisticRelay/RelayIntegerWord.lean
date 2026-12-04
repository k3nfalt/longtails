import LongTails.Proofs.SeparableLogisticRelay.RelayIntegerSigns
namespace LogisticUniformCollision.IntegerSeed
open Real Set
noncomputable def origin : Counts:=⟨0,0,0⟩
def weight (n:Counts):ℕ:=n.first+n.second+n.third
noncomputable def walk (f:Frame) (t:ℕ):Counts:=(update f)^[t] origin
lemma walk_succ (f:Frame) (t:ℕ):walk f (t+1)=update f (walk f t):=Function.iterate_succ_apply' ..
lemma constants {m:ℕ} {δ s:ℝ} (size:100≤height m) (dp:0≤δ) (du:δ≤1/1000):
    let f:=frame m δ s
    f.θ∈Icc (1/2:ℝ) 1 ∧ f.k∈Icc (1:ℝ) 5 ∧ 0≤f.b ∧ 0≤f.K ∧ 0<f.a:=by
  intro f
  have vp:0<height m:=(normal m origin δ s).1
  have gap:1/(8*height m)≤1/100:=(div_le_iff₀ (by positivity)).mpr (by linarith only [size])
  have θ:f.θ∈Icc (1/2:ℝ) 1:=by
    change 3/4-1/(8*height m)∈Icc _ _
    exact ⟨by linarith only [gap],by linarith only [one_div_nonneg.mpr (show 0≤8*height m by positivity)]⟩
  have k:f.k∈Icc (1:ℝ) 5:=by change 1+4*f.θ∈Icc _ _;exact ⟨by linarith only [θ.1],by linarith only [θ.2]⟩
  refine ⟨θ,k,?_,?_,?_⟩
  · change 0≤f.θ+f.k*δ;linarith only [θ.1,mul_nonneg (show 0≤f.k by linarith only [k.1]) dp]
  · change 0≤f.θ+2*f.k;linarith only [θ.1,k.1]
  · change 0<1-δ;linarith only [du]
lemma cap_integer {m:ℕ} {δ s:ℝ} {n:Counts} (atcap:n.third=cap m):
    ∃ j:ℤ,(state n (frame m δ s)).lam=(j:ℝ):=by
  let j:ℤ:=(n.first:ℤ)-(n.second:ℤ)-(3*(m:ℤ)+1)
  refine ⟨j,?_⟩
  have eq:level n=height m:=by simp only [level,height,atcap,cap];push_cast;ring
  have k:=(normal m n δ s).2.2.2.2
  change (n.first:ℝ)-n.second-(frame m δ s).θ*level n=_
  rw [eq,k];dsimp only [j];push_cast;ring
def safe (m:ℕ) (f:Frame) (n:Counts):Prop:=
  n.third≤cap m ∧ (state n f).E≤0 ∧ (state n f).lam≤1 ∧ (n.third=cap m→(state n f).lam≤0)
lemma preserved {m:ℕ} {δ s:ℝ} {n:Counts} (size:100≤height m) (dp:0<δ)
    (du:δ≤1/1000) (sp:0≤s) (ht:s*height m≤17/100) (old:safe m (frame m δ s) n):
    safe m (frame m δ s) (update (frame m δ s) n):=by
  let f:=frame m δ s;let w:=state n f;let t:=update f n
  obtain ⟨cnt,en,bu,atcap⟩:=old
  change w.E≤0 at en;change w.lam≤1 at bu;change n.third=cap m→w.lam≤0 at atcap
  obtain ⟨θ,_,bb,kk,ap⟩:=constants (δ:=δ) (s:=s) size dp.le du
  change f.θ∈Icc _ _ at θ
  change 0≤f.b at bb;change 0≤f.K at kk;change 0<f.a at ap
  have hh:0≤w.h:=mul_nonneg sp (normal m n δ s).2.1.le
  have z0 (non:w.lam≤0):bit (w.third f)=0:=by
    have v:0≤w.third f:=by change 0≤w.h-f.b*w.lam-f.K*w.E;linarith only [hh,mul_nonpos_of_nonneg_of_nonpos bb non,mul_nonpos_of_nonneg_of_nonpos kk en]
    simp [bit,not_lt.mpr v]
  have qhi (pp:0<w.lam):bit (w.second f)=1:=by
    have v:w.second f<0:=by change -f.a*w.lam+w.E<0;linarith only [en,mul_pos ap pp]
    simp [bit,v]
  have corr (pos:w.third f<0):bit w.first=0:=by
    have pp:0<w.lam:=by by_contra! nn;have z:=z0 nn;simp [bit,pos] at z
    have bk:0≤f.K-f.b:=by
      change 0≤f.θ+2*f.k-(f.θ+f.k*δ)
      have k:= (constants (δ:=δ) (s:=s) size dp.le du).2.1.1
      nlinarith only [mul_nonneg (show 0≤f.k by linarith only [k]) (show 0≤2-δ by linarith only [du])]
    have okay:0≤w.first:=by
      by_contra! bad
      change w.lam+w.E<0 at bad
      change w.h-f.b*w.lam-f.K*w.E<0 at pos
      nlinarith only [hh,pos,mul_nonneg bk pp.le,mul_nonpos_of_nonneg_of_nonpos kk bad.le]
    simp [bit,not_lt.mpr okay]
  have cnt':t.third≤cap m:=by
    change n.third+bit (w.third f)≤cap m
    by_cases z:n.third=cap m
    · rw [z0 (atcap z),Nat.add_zero,z]
    · have u:bit (w.third f)≤1:=by unfold bit;split <;> decide
      omega
  have ll:=(displacement f n).1
  change (state t f).lam=w.lam+(bit w.first:ℝ)-(bit (w.second f):ℝ)-f.θ*(bit (w.third f):ℝ) at ll
  have q1:=bit_range w.first;have q2:=bit_range (w.second f);have q3:=bit_range (w.third f)
  have thetaq:=mul_nonneg (show 0≤f.θ by linarith only [θ.1]) q3.1
  have bnd:(state t f).lam≤1:=by
    by_cases pp:0<w.lam
    · rw [qhi pp,Nat.cast_one] at ll;linarith only [ll,bu,q1.2,thetaq]
    · linarith only [ll,not_lt.mp pp,q1.2,q2.1,thetaq]
  refine ⟨cnt',negative_energy size cnt dp du sp ht en,bnd,?_⟩
  intro eq
  by_cases same:n.third=cap m
  · obtain ⟨j,jj⟩:=cap_integer (δ:=δ) (s:=s) same
    change w.lam=(j:ℝ) at jj
    have nn:=atcap same
    rw [z0 nn,Nat.cast_zero,mul_zero,sub_zero] at ll
    by_cases gz:j=0
    · rw [gz,Int.cast_zero] at jj
      have ff:w.first=w.second f:=by dsimp only [State.first,State.second];rw [jj];ring
      rw [ff] at ll;linarith only [ll,jj]
    · have js:j≤-1:=by
        have z:(j:ℝ)≤0:=jj ▸ nn
        have zj:j≤0:=by exact_mod_cast z
        omega
      have rr:(j:ℝ)≤-1:=by exact_mod_cast js
      linarith only [rr,jj,ll,q1.2,q2.1]
  · have zz:w.third f<0:=by
      by_contra! z
      change n.third+bit (w.third f)=cap m at eq
      simp only [bit,ite_eq_right (not_lt.mpr z),Nat.add_zero] at eq
      exact same eq
    have pp:0<w.lam:=by by_contra! nn;have z:=z0 nn;simp [bit,zz] at z
    rw [corr zz,qhi pp,Nat.cast_zero,Nat.cast_one] at ll
    linarith only [ll,bu,thetaq]
end LogisticUniformCollision.IntegerSeed
