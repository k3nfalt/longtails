import LongTails.Proofs.SeparableLogisticNestedPair.ModularBurn
import LongTails.Proofs.SeparableLogisticShiftedScores

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkBurn

open SeparableLogisticMixedBurn (State Good terminal)
open SeparableLogisticShiftedBurn (advance index)
open Startup (integerState tight)

def period (N : ℤ) := 47*N-8
def phase (x : State) := 9*x.v-8*x.u-8*x.t
def residue (N m e : ℤ) (x : State) := e*period N+m*phase x
def next (N m e : ℤ) (x : State) :=
  e+(if residue N m e x<0 then 1 else 0)-(if x.t=1 then 1 else 0)
def counter (N m : ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => next N m (counter N m i) (integerState N i)
def tracked (D m r t : ℤ) : Prop :=
  if t= -3 then -D+2*m≤r ∧ r≤34*m else -16*m≤r ∧ r<D

lemma step {N m e:ℤ} {x:State} (ok:Good N x) (mp:0<m) (room:100*m<period N)
    (h:tracked (period N) m (residue N m e x) x.t) :
    tracked (period N) m (residue N m (next N m e x) (advance N x)) (advance N x).t := by
  rcases ok.1 with t|t|t <;> by_cases sg:residue N m e x<0 <;> by_cases i:index N x<0 <;>
    simp only [tracked,t,ite_true,ite_false,show ¬(-1:ℤ)= -3 by decide,
      show ¬(1:ℤ)= -3 by decide] at h <;>
    simp only [next,sg,ite_true,ite_false,show ¬(-3:ℤ)=1 by decide,show ¬(-1:ℤ)=1 by decide,
      advance,t,i,show ¬(-1:ℤ)= -3 by decide,show ¬(1:ℤ)= -3 by decide,tracked] <;>
    simp only [residue,phase] <;>
    dsimp only [residue,phase] at h sg <;> rw [t] at h sg <;>
    (try simp only [not_lt] at sg) <;> constructor <;> nlinarith only [h.1,h.2,sg,mp,room]

lemma horizon {N m:ℤ} (mp:0<m) (room:100*m<period N) {b:ℕ}
    (good:∀i<b,Good N (integerState N i)) :
    ∀i≤b,tracked (period N) m (residue N m (counter N m i) (integerState N i)) (integerState N i).t := by
  intro i
  induction i with
  | zero =>
    intro _
    change -16*m≤0*period N+m*(9*1-8*1-8*(-1)) ∧ 0*period N+m*(9*1-8*1-8*(-1))<period N
    constructor <;> linarith
  | succ i ih =>
    intro cap
    rw [counter,Startup.integer_succ]
    exact step (good i (by omega)) mp room (ih (by omega))

lemma attained {N m e:ℤ} {x:State} (mp:0<m) (room:100*m<period N)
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

lemma no_early_zero {N m e:ℤ} {x:State} (large:100≤N) (odd:Odd N) (cop:IsCoprime (period N) m)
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
      have q:=mul_le_mul_of_nonneg_left (show k≤ -2 by omega) p0.le
      nlinarith only [q,hk,lim.1]
    · by_contra! z
      have q:=mul_le_mul_of_nonneg_left (show 2≤k by omega) p0.le
      nlinarith only [q,hk,lim.2]
  obtain ⟨tr,vp,vn,uv,cap,⟨a,ha⟩,⟨b,hb⟩,endv⟩:=good
  obtain ⟨o,ho⟩:=odd
  dsimp only [terminal] at live
  dsimp only [tight] at close
  dsimp only [period,phase] at hk
  have cases:k= -1 ∨ k=0 ∨ k=1:=by omega
  rcases cases with rfl|rfl|rfl <;> norm_num at hk <;> omega

noncomputable def Y (N m e:ℤ) (b r s:ℝ) (x:State) :=
  b/(16*(m:ℝ))*(residue N m e x:ℝ)+((e:ℝ)/(m:ℝ))*(r+s)/2

lemma mean_eq {N m e:ℤ} {K h r s:ℝ} (mp:0<m) (x:State)
    (ratio:h*(47*(N:ℝ)-8)+8*(r+s)=32*K*(m:ℝ)):
    let W:=FiveGram.burnWeights x e
    (-h)*W 0+(-2*K+17*h/8)*W 2+K*(W 3+W 4)=Y N m e h r s x := by
  have mn: (m:ℝ)≠0:=ne_of_gt (by exact_mod_cast mp)
  dsimp only [Y,FiveGram.burnWeights,residue,period,phase]
  simp [Fin.isValue,Matrix.cons_val_zero]
  field_simp [mn]
  nlinarith only [congrArg (fun z:ℝ=>z*(e:ℝ)) ratio]

lemma corridor {N m e:ℤ} {x:State} {K b r s:ℝ}
    (mp:0<m) (bn:0≤b) (rn:0≤r) (sn:0≤s) (thin:r+s≤b/32)
    (ratio:b*(47*(N:ℝ)-8)+8*(r+s)=32*K*(m:ℝ))
    (count:|e|≤3*m) (small:|residue N m e x|≤period N)
    (tr:tracked (period N) m (residue N m e x) x.t) :
    |Y N m e b r s x|≤2*K+b ∧ (x.t= -1→ -2*b≤Y N m e b r s x) := by
  have mr:0<(m:ℝ):=by exact_mod_cast mp
  have er:|(e:ℝ)/(m:ℝ)|≤3:=by rw [abs_div,abs_of_pos mr,div_le_iff₀ mr];exact_mod_cast count
  have off:|((e:ℝ)/(m:ℝ))*(r+s)/2|≤b:=by
    rw [abs_div,abs_mul,abs_of_nonneg (add_nonneg rn sn),abs_of_pos (by norm_num:0<(2:ℝ)),div_le_iff₀ (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right er (add_nonneg rn sn),thin,bn]
  have sr:|(residue N m e x:ℝ)|≤47*(N:ℝ)-8:=by exact_mod_cast small
  have co:0≤b/(16*(m:ℝ)):=by positivity
  have a:|b/(16*(m:ℝ))*(residue N m e x:ℝ)|≤2*K:=by
    rw [abs_mul,abs_of_nonneg co]
    apply (mul_le_mul_of_nonneg_left sr co).trans
    field_simp
    nlinarith only [ratio,rn,sn]
  constructor
  · exact (abs_add_le ..).trans (add_le_add a off)
  intro one
  simp only [tracked,one,show ¬(-1:ℤ)= -3 by decide,ite_false] at tr
  have low:-(16*(m:ℝ))≤(residue N m e x:ℝ):=by exact_mod_cast (show -(16*m)≤residue N m e x by linarith only [tr.1])
  have neg:b/(16*(m:ℝ))*(-(16*(m:ℝ)))= -b:=by field_simp
  dsimp only [Y]
  linarith only [mul_le_mul_of_nonneg_left low co,neg,(abs_le.mp off).1]

lemma first_coarse {f : SeparableLogisticMixedEpoch.Frame} {N:ℤ} {δ ρ:ℝ}
    (C:SeparableLogisticShiftedScores.Cert f N δ ρ) {x:State} (h:Good N x) :
    let q:=SeparableLogisticMixedBurnScores.pos f x
    (x.t= -3→q.x≤ -1/4) ∧ (x.t=1→1/4≤q.x) := by
  intro q
  have co:=(SeparableLogisticShiftedScores.identities f x).1
  have term:=(SeparableLogisticShiftedScores.identities f ⟨-1,7*N,N⟩).1
  change 2*q.x=_ at co
  simp only [C.angle,sub_sub_cancel,Int.cast_neg,Int.cast_one,Int.cast_mul,Int.cast_ofNat] at co term
  have nr:(100000:ℝ)≤N:=by exact_mod_cast C.large
  have np:0<(N:ℝ):=by linarith only [nr]
  have hv:0≤(x.v:ℝ)/N:=by positivity [show 0≤(x.v:ℝ) by exact_mod_cast (show 0≤x.v by have := h.2.1;omega)]
  have vmax:(x.v:ℝ)/N≤1:=by rw [div_le_one np];exact_mod_cast h.2.2.1
  have ur:0≤(x.u:ℝ):=by exact_mod_cast (show 0≤x.u by have := h.2.1;have := h.2.2.2.1;omega)
  have ucap:(x.u:ℝ)≤7*(N:ℝ):=by exact_mod_cast (show x.u≤7*N by have := h.2.2.2.2.1;have := h.2.2.1;omega)
  have tail0:0≤δ*ρ:=mul_nonneg C.positive.le C.tailPos.le
  have tail:δ*ρ≤δ:=mul_le_of_le_one_right C.positive.le (by linarith only [C.tailSmall])
  have pitch:=C.pitch
  have bound0:0≤(1-f.b)*(N:ℝ):=by nlinarith only [term,(abs_le.mp C.first).1,pitch,tail,C.small]
  have bound:(1-f.b)*(N:ℝ)≤2:=by nlinarith only [term,(abs_le.mp C.first).2,pitch,tail,C.small]
  have eq: (1-f.b)*(N:ℝ)*((x.v:ℝ)/N)=(1-f.b)*(x.v:ℝ):=by field_simp
  have z:=mul_nonneg bound0 hv
  have high:=mul_le_mul bound vmax hv (by norm_num : (0:ℝ)≤2)
  constructor
  · intro tr
    rw [tr] at co
    norm_num at co
    nlinarith only [co,eq,high,mul_le_mul_of_nonneg_left ucap C.positive.le,pitch,C.positive]
  · intro tr
    rw [tr] at co
    norm_num at co
    nlinarith only [co,eq,z,mul_nonneg C.positive.le ur]


lemma old_signs {f:SeparableLogisticMixedEpoch.Frame} {N:ℤ} {δ ρ:ℝ}
    (C:SeparableLogisticShiftedScores.Cert f N δ ρ) {x:State} (h:Good N x) (live:¬terminal N x)
    {L V Y₀ K b θ G F:ℝ} (lp:0<L) (vp:0≤V)
    (limit:|Y₀|≤2*K+b) (one:x.t= -1→ -2*b≤Y₀)
    (coarse:V*(2*K+b)+θ≤L/4) (thin:2*V*b+θ≤L*(δ*ρ/12))
    (corr:|G*Y₀+F|+θ≤L/50) (room:θ≤L*(δ*ρ/12)) :
    let q:=SeparableLogisticMixedBurnScores.pos f x
    (if x.t=1 then θ≤L*q.x-V*Y₀ else L*q.x-V*Y₀≤ -θ) ∧
    (if x.t=1 ∨ x.t= -1 ∧ index N x<0 then L*f.score₂ q≤ -θ else θ≤L*f.score₂ q) ∧
    (if x.t=1 then L*f.score₃ q+G*Y₀+F≤ -θ else θ≤L*f.score₃ q+G*Y₀+F) := by
  intro q
  have g:=SeparableLogisticShiftedScores.signs C h live
  have a:=first_coarse C h
  have z:=FiveGram.helperBurn C h
  change (if x.t=1 then _≤q.x else q.x≤_) ∧ _ at g
  change (x.t= -3→q.x≤ -1/4) ∧ (x.t=1→1/4≤q.x) at a
  refine ⟨?_,?_,?_⟩
  · rcases h.1 with t|t|t
    · simp only [t,show ¬(-3:ℤ)=1 by decide,ite_false]
      nlinarith only [mul_le_mul_of_nonneg_left (a.1 t) lp.le,coarse,
        mul_le_mul_of_nonneg_left (abs_le.mp limit).1 vp]
    · have gg:=g.1
      simp only [t,show ¬(-1:ℤ)=1 by decide,ite_false] at gg ⊢
      nlinarith only [mul_le_mul_of_nonneg_left gg lp.le,thin,mul_le_mul_of_nonneg_left (one t) vp]
    · simp only [t,ite_true]
      nlinarith only [mul_le_mul_of_nonneg_left (a.2 t) lp.le,coarse,
        mul_le_mul_of_nonneg_left (abs_le.mp limit).2 vp]
  · have gg:=g.2.1
    change (if x.t=1 ∨ x.t= -1 ∧ index N x<0 then f.score₂ q≤_ else _≤f.score₂ q) at gg
    split at gg <;> rename_i hs <;> simp only [hs,ite_true,ite_false] <;>
      nlinarith only [mul_le_mul_of_nonneg_left gg lp.le,room]
  · by_cases t:x.t=1
    · simp only [t,ite_true]
      nlinarith only [mul_le_mul_of_nonneg_left (z.1 t) lp.le,corr,le_abs_self (G*Y₀+F)]
    · simp only [t,ite_false]
      have neg:x.t≤ -1:=by have := h.1;omega
      nlinarith only [mul_le_mul_of_nonneg_left (z.2 neg) lp.le,corr,neg_abs_le (G*Y₀+F),lp]

noncomputable def read (N m e:ℤ) (b r s:ℝ) (x:State) :=
  Y N m e b r s x+(r-s)/2*((x.v:ℝ)/(N:ℝ))
lemma terminalRead {N m e:ℤ} {x:State} (hn:0<N) (mp:0<m) (room:100*m<period N)
    (stop:terminal N x) (tr:tracked (period N) m (residue N m e x) x.t) (b r s:ℝ) :
    read N m e b r s x=r := by
  have val:=attained mp room stop tr
  obtain ⟨t,u,v⟩:=stop
  have A:phase x= -(period N):=by dsimp only [phase,period];rw [t,u,v];ring
  have nz:(N:ℝ)≠0:=ne_of_gt (by exact_mod_cast hn)
  have mz:(m:ℝ)≠0:=ne_of_gt (by exact_mod_cast mp)
  simp only [read,Y,residue,val,A,mul_neg,add_neg_cancel,Int.cast_zero,mul_zero,div_self mz,
    one_mul,zero_add,v,div_self nz,mul_one];ring
lemma pairSafe {N m e:ℤ} {x:State} {b r s:ℝ} (hn:100≤N) (odd:Odd N)
    (cop:IsCoprime (period N) m) (good:Good N x) (tight:tight N x) (live:¬terminal N x)
    (count:|e|≤3*m) (mp:0<m) (bp:0<b) (rn:0≤r) (sn:0≤s)
    (tiny:512*(m:ℝ)*max r s≤b):
    (residue N m e x<0→ read N m e b r s x≤ -(b/(32*(m:ℝ)))) ∧
    (¬residue N m e x<0→b/(32*(m:ℝ))≤read N m e b r s x) := by
  have nr:(100:ℝ)≤N:=by exact_mod_cast hn
  have np:0<(N:ℝ):=by linarith only [nr]
  have mr:0<(m:ℝ):=by exact_mod_cast mp
  have er:|(e:ℝ)/(m:ℝ)|≤3:=by rw [abs_div,abs_of_pos mr,div_le_iff₀ mr];exact_mod_cast count
  have low:0≤(x.v:ℝ)/N:=div_nonneg (by exact_mod_cast (show 0≤x.v by have := good.2.1;omega)) np.le
  have top:(x.v:ℝ)/N≤1:=by rw [div_le_one np];exact_mod_cast good.2.2.1
  let A:=max r s
  have ra:r≤A:=le_max_left ..;have sa:s≤A:=le_max_right ..
  have an:0≤A:=rn.trans ra
  have off:|((e:ℝ)/(m:ℝ))*(r+s)/2|≤3*A:=by
    rw [abs_div,abs_mul,abs_of_nonneg (add_nonneg rn sn),abs_of_pos (by norm_num:0<(2:ℝ)),div_le_iff₀ (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right er (add_nonneg rn sn),ra,sa]
  have dif:|r-s|≤A:=abs_le.mpr ⟨by linarith,by linarith⟩
  have os:|(r-s)/2*((x.v:ℝ)/(N:ℝ))|≤A:=by
    rw [abs_mul,abs_of_nonneg low]
    apply (mul_le_of_le_one_right (abs_nonneg _) top).trans
    rw [abs_div,abs_of_pos (by norm_num: 0<(2:ℝ)),div_le_iff₀ (by norm_num)]
    linarith only [dif,an]
  have price:4*A≤b/(32*(m:ℝ)):=by rw [le_div_iff₀ (by positivity)];nlinarith only [tiny,mul_nonneg mr.le an]
  have half:b/(16*(m:ℝ))=2*(b/(32*(m:ℝ))):=by ring
  have nn:0≤b/(16*(m:ℝ)):=by positivity
  dsimp only [read,Y]
  constructor
  · intro neg
    have n:(residue N m e x:ℝ)≤ -1:=by exact_mod_cast (show residue N m e x≤ -1 by omega)
    nlinarith only [mul_le_mul_of_nonneg_left n nn,half,(abs_le.mp off).2,(abs_le.mp os).2,price]
  · intro neg
    have neq:=no_early_zero (e:=e) hn odd cop good tight live
    have n:1≤(residue N m e x:ℝ):=by exact_mod_cast (show 1≤residue N m e x by omega)
    nlinarith only [mul_le_mul_of_nonneg_left n nn,half,(abs_le.mp off).1,(abs_le.mp os).1,price]

end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkBurn
