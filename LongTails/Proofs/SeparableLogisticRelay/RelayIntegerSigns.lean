import LongTails.Proofs.SeparableLogisticRelay.RelayIntegerGeometry
namespace LogisticUniformCollision.IntegerSeed
open Real Set
noncomputable def bit (x:ℝ):ℕ:=if x<0 then 1 else 0
noncomputable def update (f:Frame) (n:Counts):Counts:=
  let w:=state n f
  ⟨n.first+bit w.first,n.second+bit (w.second f),n.third+bit (w.third f)⟩
lemma bit_range (x:ℝ):(bit x:ℝ)∈Icc (0:ℝ) 1:=by by_cases h:x<0 <;> simp [bit,h]
lemma displacement (f:Frame) (n:Counts):
    let w:=state n f;let t:=state (update f n) f
    let u:ℝ:=bit w.first;let v:ℝ:=bit (w.second f);let z:ℝ:=bit (w.third f)
    t.lam=w.lam+u-v-f.θ*z ∧ t.E=w.E+f.δ*(v-f.k*z) ∧ t.h=w.h+f.s*z:=by
  intro w t u v z
  dsimp only [t,u,v,z,w,update,state,level]
  push_cast;refine ⟨?_,?_,?_⟩ <;> ring
lemma hot_large {m:ℕ} {n:Counts} {δ s:ℝ} (size:100≤height m) (count:n.third≤cap m)
    (dp:0<δ) (du:δ≤1/1000) (_sp:0≤s) (ht:s*height m≤17/100)
    (pos:0<(state n (frame m δ s)).lam) (energy: -δ≤(state n (frame m δ s)).E):
    (state n (frame m δ s)).third (frame m δ s) < -(1/1000:ℝ):=by
  let f:=frame m δ s;let w:=state n f;let V:=height m;let l:=level n
  obtain ⟨vp,lp,_,_,_⟩:=normal m n δ s
  have ord:l≤V:=by
    have c:(n.third:ℝ)≤(cap m:ℝ):=by exact_mod_cast count
    dsimp only [l,V,cap,height,level] at *;push_cast at c;linarith only [c]
  have phase:1/8+l/(8*V)≤w.lam:=(IntegerSeed.phase m n δ s count).1 pos
  have θ:f.θ∈Icc (74/100:ℝ) (3/4):=by
    have gap:1/(8*V)≤1/100:=(div_le_iff₀ (show 0<8*V by positivity)).mpr (by linarith only [size])
    dsimp only [f,frame,pitch];exact ⟨by linarith only [gap],by linarith only [one_div_nonneg.mpr (show 0≤8*V by positivity)]⟩
  have K:f.K∈Icc (0:ℝ) 9:=by dsimp only [Frame.K,f,frame];change pitch m∈Icc _ _ at θ;exact ⟨by linarith only [θ.1],by linarith only [θ.2]⟩
  have b:74/100≤f.b:=by
    have k:0≤f.k:=by change 0≤1+4*f.θ;linarith only [θ.1]
    change 74/100≤f.θ+f.k*δ;linarith only [θ.1,mul_nonneg k dp.le]
  have ce:w.h=s*l:=rfl
  have bf:74/100*(1/8+l/(8*V))≤f.b*w.lam:=mul_le_mul b phase (by positivity) (by linarith only [b])
  have ee:-(9/1000:ℝ)≤f.K*w.E:=by nlinarith only [mul_le_mul_of_nonneg_left energy K.1,mul_le_mul_of_nonneg_right K.2 dp.le,du]
  have sh:s*l≤(17/100)*(l/V):=by
    apply (mul_le_mul_iff_left₀ vp).mp
    calc s*l*V=(s*V)*l:=by ring
         _≤(17/100)*l:=mul_le_mul_of_nonneg_right ht lp.le
         _=(17/100)*(l/V)*V:=by field_simp [show V≠0 from vp.ne']
  have v:l/V≤1:=(div_le_one vp).mpr ord
  have e:l/(8*V)=(l/V)/8:=by ring
  change w.h-f.b*w.lam-f.K*w.E< -(1/1000)
  rw [ce];rw [e] at bf;linarith only [bf,ee,sh,v]
lemma negative_energy {m:ℕ} {n:Counts} {δ s:ℝ} (size:100≤height m) (count:n.third≤cap m)
    (dp:0<δ) (du:δ≤1/1000) (sp:0≤s) (ht:s*height m≤17/100) (start:(state n (frame m δ s)).E≤0):
    (state (update (frame m δ s) n) (frame m δ s)).E≤0:=by
  let f:=frame m δ s;let w:=state n f
  have E:= (displacement f n).2.1
  rw [E];change w.E+δ*((bit (w.second f):ℝ)-f.k*(bit (w.third f):ℝ))≤0
  have vp:0<height m:=(normal m n δ s).1
  have gap:1/(8*height m)≤1/100:=(div_le_iff₀ (by positivity)).mpr (by linarith only [size])
  have k:1≤f.k:=by change 1≤1+4*(3/4-1/(8*height m));linarith only [gap]
  have a:1/2≤f.a:=by change 1/2≤1-δ;linarith only [du]
  have v:=bit_range (w.second f)
  have z:=bit_range (w.third f)
  by_contra! failed
  have el: -δ<w.E:=by nlinarith only [failed,mul_le_mul_of_nonneg_left v.2 dp.le,mul_nonneg dp.le (mul_nonneg (show 0≤f.k by linarith only [k]) z.1)]
  have hq:w.second f<0:=by by_contra! h;rw [bit,ite_eq_right (not_lt.mpr h)] at failed;push_cast at failed;nlinarith only [failed,start,mul_nonneg (mul_nonneg dp.le (show 0≤f.k by linarith only [k])) z.1]
  have cold:0≤w.third f:=by
    by_contra! h;rw [show bit (w.third f)=1 by simp [bit,h]] at failed
    push_cast at failed;nlinarith only [failed,start,mul_le_mul_of_nonneg_left (v.2.trans k) dp.le]
  have non:w.lam≤0:=by by_contra! pp;have bad:=hot_large size count dp du sp ht pp el.le;linarith only [cold,bad]
  have lo: -2*δ<w.lam:=by
    by_contra! hh
    have al:=mul_le_mul_of_nonneg_right a dp.le
    have du:=mul_le_mul_of_nonneg_left hh (show 0≤f.a by linarith only [a])
    change -f.a*w.lam+w.E<0 at hq
    nlinarith only [du,al,hq,el]
  have lattice:w.E=δ*((slow n:ℝ)+4*w.lam):=(normal m n δ s).2.2.2.1
  have i:slow n=0:=by
    rcases lt_trichotomy (slow n) 0 with neg|zero|pos
    · have t:(slow n:ℝ)≤ -1:=by exact_mod_cast (show slow n≤ -1 by omega)
      nlinarith only [lattice,mul_le_mul_of_nonneg_left t dp.le,mul_nonpos_of_nonneg_of_nonpos dp.le non,el]
    · exact zero
    · have t:(1:ℝ)≤slow n:=by exact_mod_cast (show 1≤slow n by omega)
      have rr: -(1/4:ℝ)<w.lam:=by linarith only [lo,du]
      have pos:0<δ*((slow n:ℝ)+4*w.lam):=mul_pos dp (by linarith only [t,rr])
      linarith only [lattice,start,pos]
  rw [i,Int.cast_zero,zero_add] at lattice
  change -f.a*w.lam+w.E<0 at hq
  have p:=mul_nonneg_of_nonpos_of_nonpos (show 4*δ-f.a≤0 by linarith only [du,a]) non
  nlinarith only [hq,lattice,p]
end LogisticUniformCollision.IntegerSeed
