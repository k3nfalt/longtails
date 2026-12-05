import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticIsotonic.IsotonicPrefix
import LongTails.Proofs.SeparableLogisticIsotonic.LadderCertificates

namespace LogisticRenewal.Seal
noncomputable section

lemma dominant_finance {P a d E E' : ℝ} (pp : 0<P) (pa : 2*P≤a)
    (dn : (1:ℝ)/2≤d^2) (en : 0≤E') (ee : E'≤E) (ep : E≤P^2) :
    ∃ s b:ℝ, 1/2≤s ∧ s≤1 ∧ 0≤b ∧ b≤P/2 ∧
      s*P+(a+b)=P+a ∧ s^2*E'+((a+b)*d)^2=E+(a*d)^2 := by
  let f (s:ℝ):ℝ := s^2*E'+((a+(1-s)*P)*d)^2
  let target := E+(a*d)^2
  have cf : Continuous f := by dsimp [f]; fun_prop
  have lo : f 1 ≤ target := by simpa [f,target] using ee
  have hi : target ≤ f (1/2) := by
    dsimp only [f,target]
    nlinarith only [ep, en, mul_nonneg (sq_nonneg P) (sq_nonneg d),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pa pp.le) (sq_nonneg d),
      mul_le_mul_of_nonneg_right dn (sq_nonneg P)]
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/2≤1)
    cf.continuousOn (show target∈Set.Icc (f 1) (f (1/2)) from ⟨lo,hi⟩)
  exact ⟨s,(1-s)*P,hs.1,hs.2,mul_nonneg (sub_nonneg.mpr hs.2) pp.le,
    by nlinarith only [mul_le_mul_of_nonneg_right hs.1 pp.le],by ring,eq⟩

lemma spread_finance {S E E' : ℝ} (sp : 0<S) (ep : 0<E) (en : 0≤E')
    (ee : E'≤E) (spread : 10*E≤9*S^2) :
    ∃s b:ℝ, 1/20≤s ∧ s≤1 ∧ E/S≤b ∧ b^2≤E ∧
      s*S+b=S ∧ s^2*E'+b^2=E := by
  let r:=E/S^2
  have ss : 0<S^2:=pow_pos sp _
  have rn : 0≤r:=div_nonneg ep.le ss.le
  have ru : r≤9/10:=(div_le_iff₀ ss).mpr (by linarith only [spread])
  have paid : r*S^2=E:=div_mul_cancel₀ _ ss.ne'
  let f (s:ℝ):ℝ:=s^2*E'+((1-s)*S)^2
  have cf : Continuous f:=by dsimp [f];fun_prop
  have hi : f 0≥E:=by simp only [f,zero_pow (by decide : 2≠0),zero_mul,sub_zero,one_mul,zero_add];linarith only [spread,ep]
  have lo : f (1-r)≤E:=by
    dsimp only [f]
    have ge : 0≤r^2*(1-r):=mul_nonneg (sq_nonneg _) (by linarith only [ru])
    nlinarith only [mul_le_mul_of_nonneg_left ee (sq_nonneg (1-r)),
      mul_nonneg ge ss.le,congrArg (fun z:ℝ=> (1-r)^2*z) paid,paid]
  obtain ⟨s,hs,eq⟩:= intermediate_value_Icc' (by linarith only [ru] : 0≤1-r)
    cf.continuousOn (show E∈Set.Icc (f (1-r)) (f 0) from ⟨lo,hi⟩)
  change s^2*E'+((1-s)*S)^2=E at eq
  have lower : 1/20 ≤ s:=by
    apply le_of_mul_le_mul_right (a:=S^2) _ ss
    nlinarith only [eq,spread,mul_nonneg (sq_nonneg s) en, mul_nonneg (sq_nonneg s) ss.le]
  exact ⟨s,(1-s)*S,lower,by linarith only [hs.2,rn],
    (div_le_iff₀ sp).mpr (by nlinarith only [paid,mul_le_mul_of_nonneg_right hs.2 ss.le]),
    by nlinarith only [eq,mul_nonneg (sq_nonneg s) en],by ring,eq⟩

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Weighted
noncomputable section

def scale (s : ℝ) : Recipe → Recipe
  | .empty => .empty
  | .mark a d t => .mark (s*a) d (scale s t)
  | .join a b => .join (scale s a) (scale s b)

lemma sm (s : ℝ) (r : Recipe) : (scale s r).mass=s*r.mass := by
  induction r <;> simp [scale, Recipe.mass, *, mul_add]

lemma se (s : ℝ) (r : Recipe) : (scale s r).energy=s^2*r.energy := by
  induction r <;> simp [scale, Recipe.energy, *] <;> ring

lemma rat (x y : ℝ) {s : ℝ} (sp : 0<s) : (s^2*x)/(s*y)=s*(x/y) := by
  rw [mul_div_mul_comm, sq, mul_div_cancel_right₀ _ sp.ne']

lemma sh {s : ℝ} (sp : 0<s) (r : Recipe) : (scale s r).height=s*r.height := by
  induction r with
  | empty => simp [scale, Recipe.height]
  | mark a d t ih =>
    simp only [scale, Recipe.height,sm,se,ih]
    rw [show s^2*t.energy+(s*a*d)^2=s^2*(t.energy+(a*d)^2) by ring,
      ← mul_add, rat _ _ sp, mul_max_of_nonneg _ _ sp.le]
  | join l r il ir =>
    simp only [scale, Recipe.height,sm,se,il,ir]
    rw [show s^2*l.energy+s*r.height*(s*r.mass)=s^2*(l.energy+r.height*r.mass) by ring,
      ← mul_add,rat _ _ sp,mul_max_of_nonneg _ _ sp.le]

lemma sf {s : ℝ} (sp : 0<s) (r : Recipe) : (scale s r).fee=r.fee := by
  induction r with
  | empty => rfl
  | mark a d t ih => simp [scale,Recipe.fee,ih]
  | join l r il ir =>
    simp only [scale,Recipe.fee,il,ir,sm,se,sh sp,mul_pow,
      mul_div_mul_left _ _ sp.ne',mul_div_mul_left _ _ (pow_ne_zero 2 sp.ne')]

lemma sv {s : ℝ} (sp : 0<s) (r : Recipe) (v : r.Valid) : (scale s r).Valid := by
  induction r with
  | empty => trivial
  | mark a d t ih => exact ⟨mul_pos sp v.1,v.2.1,ih v.2.2⟩
  | join l r il ir =>
    obtain ⟨vl,vr,ml,el,ht⟩:=v
    change (scale s l).Valid ∧ (scale s r).Valid ∧ _ ∧ _ ∧ _
    rw [sm,se,sh sp,rat _ _ sp,ht]
    exact ⟨il vl,ir vr,mul_pos sp ml,mul_pos (pow_pos sp _) el,rfl⟩

lemma sw (s : ℝ) (r : Recipe) : (scale s r).word=r.word.map (fun t=>(s*t.1,t.2)) := by
  induction r <;> simp [scale, Recipe.word, *]

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Weighted LogisticRenewal.PilotFrontier
noncomputable section

lemma markBlock (Y:Recipe) {s b d S E:ℝ} (sp:0<s) (bp:0<b) (dp:0<d)
    (du:d≤1) (sz:0<S) (ep:0<E) (valid:Y.Valid) (yn:0≤Y.fee)
    (mass:s*Y.mass+b=S) (energy:s^2*Y.energy+(b*d)^2=E)
    (cap:s*Y.height≤E/S):
    ∃ B:Block,B.tree.word=Y.word.map (fun x=>(s*x.1,x.2))++[(b,d)] ∧
      B.tree.mass=S ∧ B.tree.energy=E ∧ B.tree.height=E/S ∧
      B.tree.fee=Y.fee+(1/d)^2 := by
  let T:Recipe:=.mark b d (scale s Y)
  have m:T.mass=S:=by change (scale s Y).mass+b=S; rwa [sm]
  have e:T.energy=E:=by change (scale s Y).energy+(b*d)^2=E;rwa [se]
  have h:T.height=E/S:=by
    change max (scale s Y).height (T.energy/T.mass)=_
    rw [sh sp,m,e,max_eq_right cap]
  have f:T.fee=Y.fee+(1/d)^2:=by change (scale s Y).fee+_= _;rw [sf sp]
  have dout : 1≤1/d :=(le_div_iff₀ dp).mpr (by linarith only [du])
  let B:Block:={
    tree:=T
    valid:=⟨bp,dp,sv sp Y valid⟩
    mass_pos:=m ▸ sz
    energy_pos:=e ▸ ep
    attained:=by rw [h,m,e]
    one:=by rw [f];nlinarith only [yn,dout,sq_nonneg (1/d-1)]}
  exact ⟨B,by change (scale s Y).word++_=_;rw [sw],m,e,h,f⟩

lemma dominant (Y:Recipe) {a d E:ℝ} (pp:0<Y.mass) (pa:2*Y.mass≤a)
    (dp:0<d) (du:d≤1) (dn:(1:ℝ)/2≤d^2)
    (en:0≤Y.energy) (ee:Y.energy≤E) (ep:E≤Y.mass^2)
    (valid:Y.Valid) (yn:0≤Y.fee) (ceiling:Y.height≤(E+(a*d)^2)/(Y.mass+a)):
    ∃ (B:Block) (s b:ℝ), 1/2≤s ∧ s≤1 ∧ 0≤b ∧ b≤Y.mass/2 ∧
      B.tree.word=Y.word.map (fun x=>(s*x.1,x.2))++[(a+b,d)] ∧
      B.tree.mass=Y.mass+a ∧ B.tree.energy=E+(a*d)^2 ∧
      B.tree.height=(E+(a*d)^2)/(Y.mass+a) ∧ B.tree.fee≤Y.fee+2:=by
  obtain ⟨s,b,sl,su,bn,bu,ms,eq⟩:=dominant_finance pp pa dn en ee ep
  have pos:0<a:=by linarith only [pp,pa]
  have es:0<E+(a*d)^2:=add_pos_of_nonneg_of_pos (en.trans ee) (sq_pos_of_pos (mul_pos pos dp))
  have ss:0<Y.mass+a:=add_pos pp pos
  obtain ⟨B,bword,bm,be,bh,bf⟩:=markBlock Y (by linarith only [sl] : 0<s)
    (add_pos_of_pos_of_nonneg pos bn) dp du ss es valid yn ms eq
    (calc s*Y.height≤s*((E+(a*d)^2)/(Y.mass+a)):=mul_le_mul_of_nonneg_left ceiling (by linarith only [sl])
          _≤_:=mul_le_of_le_one_left (div_pos es ss).le su)
  refine ⟨B,s,b,sl,su,bn,bu,bword,bm,be,bh,?_⟩
  rw [bf,div_pow,one_pow]
  have v:1/d^2≤2:=(div_le_iff₀ (sq_pos_of_pos dp)).mpr (by linarith only [dn])
  linarith only [v]

lemma spread (Y:Recipe) {E:ℝ} (pp:0<Y.mass) (ep:0<E)
    (en:0≤Y.energy) (ee:Y.energy≤E) (small:10*E≤9*Y.mass^2)
    (valid:Y.Valid) (yn:0≤Y.fee) (ceiling:Y.height≤E/Y.mass):
    ∃ (B:Block) (s b:ℝ), 1/20≤s ∧ s≤1 ∧ E/Y.mass≤b ∧ b^2≤E ∧
      B.tree.word=Y.word.map (fun x=>(s*x.1,x.2))++[(b,1)] ∧ B.tree.mass=Y.mass ∧
      B.tree.energy=E ∧ B.tree.height=E/Y.mass ∧ B.tree.fee=Y.fee+1:=by
  obtain ⟨s,b,sl,su,bl,bu,ms,eq⟩:=spread_finance pp ep en ee small
  have sp:0<s:=by linarith only [sl]
  obtain ⟨B,bw,bm,be,bh,bf⟩:=markBlock Y sp ((div_pos ep pp).trans_le bl) zero_lt_one le_rfl
    pp ep valid yn ms (by simpa using eq)
    (calc s*Y.height≤s*(E/Y.mass):=mul_le_mul_of_nonneg_left ceiling sp.le
          _≤_:=mul_le_of_le_one_left (div_pos ep pp).le su)
  exact ⟨B,s,b,sl,su,bl,bu,bw,bm,be,bh,by simpa using bf⟩

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Weighted LogisticRenewal.PilotFrontier
noncomputable section

structure Sealed (n N:ℕ) (S E H C U R head low high:ℝ) where
  B:Block
  mass:B.tree.mass=S
  energy:B.tree.energy=E
  height:B.tree.height=H
  fee:B.tree.fee≤C
  edges:Edges B.tree.word R head low high
  count:n≤B.tree.word.length ∧ B.tree.word.length≤N
  raw:∀x∈B.tree.word,(1:ℝ)/40≤x.1 ∧ x.1≤U ∧ 0<x.2 ∧ x.2≤1

lemma mapped {s a d U V:ℝ} (Y:Recipe)
    (raw:∀x∈Y.word,(1:ℝ)/2≤x.1 ∧ x.1≤U ∧ 0<x.2 ∧ x.2≤1)
    (sl:1/20≤s) (su:s≤1) (uv:U≤V) (low:1/40≤a) (high:a≤V) (dp:0<d) (du:d≤1):
    ∀x∈Y.word.map (fun t=>(s*t.1,t.2))++[(a,d)],(1:ℝ)/40≤x.1 ∧ x.1≤V ∧ 0<x.2 ∧ x.2≤1:=by
  intro x hx
  rcases List.mem_append.mp hx with head|tail
  · obtain ⟨t,mem,rfl⟩:=List.mem_map.mp head
    obtain ⟨l,h,dpos,dhi⟩:=raw t mem
    exact ⟨by nlinarith only [mul_le_mul_of_nonneg_left l (show 0≤s by linarith only [sl]),sl],
      ((mul_le_of_le_one_left (by linarith only [l]) su).trans h).trans uv,dpos,dhi⟩
  · simp only [List.mem_singleton] at tail
    exact tail ▸ ⟨low,high,dp,du⟩

lemma fallback (a d:ℕ→ℝ) {n J:ℕ} {U Q C R:ℝ} (np:0<n) (cn:0≤C) (q:2≤Q)
    (ap:∀i,1≤a i ∧ a i≤U) (dp:∀i,1/2≤d i ∧ d i≤1 ∧ (1:ℝ)/2≤(d i)^2)
    (rn:0≤R) (rise:∀i,i+1<n→a (i+1)≤R*a i)
    (cap:U<Q^(J+1)) (src:tests a (pulseEnergy a d) 0 n C)
    (ceil:∀i≤n,roll (pulseEnergy a d) 0 i≤height a (pulseEnergy a d) 0 n*roll a 0 i):
    Nonempty (Sealed n (n*(J+1)+1) (roll a 0 n) (roll (pulseEnergy a d) 0 n)
      (height a (pulseEnergy a d) 0 n) ((C+2)/(cut Q)^2+512*Q^2+6) (max U (roll a 0 n))
      (2*Q+80*(C+2+R)) (a 0) (a (n-1)/(2*(C+2))) ((C+2)*a (n-1))):=by
  let e:=pulseEnergy a d
  let H:=height a e 0 n
  let S:=roll a 0 n
  let E:=roll e 0 n
  have apos i:0<a i:=zero_lt_one.trans_le (ap i).1
  have dpos i:0<d i:=lt_of_lt_of_le (by norm_num) (dp i).1
  have d2 i:(d i)^2≤1:=pow_le_one₀ (dpos i).le (dp i).2.1
  have upper i:e i≤(a i)^2:=by
    dsimp [e,pulseEnergy]; rw [mul_pow];exact mul_le_of_le_one_right (sq_nonneg _) (d2 _)
  have epos i:0<e i:=sq_pos_of_pos (mul_pos (apos i) (dpos i))
  have sp:0<S:=roll_pos a apos 0 np
  have ep:0<E:=roll_pos e epos 0 np
  have bound:E≤S^2:=roll_energy a e apos upper 0 n
  have hl: (1:ℝ)/2≤E/S:=by
    apply (le_div_iff₀ sp).mpr;dsimp [S,E,roll];rw [Finset.mul_sum]
    apply Finset.sum_le_sum;intro i hi
    change 1/2*a (0+i)≤(a (0+i)*d (0+i))^2
    simp only [Nat.zero_add]
    nlinarith only [mul_le_mul_of_nonneg_right (dp i).2.2 (sq_nonneg (a i)),mul_le_mul_of_nonneg_right (ap i).1 (apos i).le]
  let K:=2*Q+80*(C+2+R)
  have free:2*Q≤K:=by dsimp only [K];linarith only [cn,rn]
  have kn:0≤K:=by dsimp only [K];linarith only [cn,rn,q]
  have tr:=sourceLast a d np cn apos upper (fun i=>(dp i).2.2) src ceil
  have cpos:0<2*(C+2):=by linarith only [cn]
  have trivlo(i:ℕ):a i/(2*(C+2))≤a i:=(div_le_iff₀ cpos).mpr (by nlinarith only [apos i,mul_nonneg cn (apos i).le])
  have trivhi(i:ℕ):a i≤(C+2)*a i:=by nlinarith only [apos i,mul_nonneg cn (apos i).le]
  by_cases small:10*E≤9*S^2
  · obtain ⟨Y⟩:=grain a d np cn q ap dp cap src ceil
    have mc:Y.tree.mass=S:=Y.mass
    obtain ⟨B,s,b,sl,su,bl,bu,bw,bm,be,bh,bf⟩:=spread Y.tree (mc ▸ sp) ep
      (enon _) Y.energy (by rwa [mc]) Y.valid (fnon _) (by rw [mc];exact Y.height)
    have bp:0<b:=(div_pos ep (mc ▸ sp)).trans_le bl
    have bs:b≤S:=le_of_sq_le_sq (bu.trans bound) sp.le
    have len:B.tree.word.length=Y.tree.word.length+1:=by rw [bw];simp
    refine ⟨⟨B,bm.trans mc,be,(by rw [bh,mc];rfl),by linarith only [bf,Y.fee],?_,
      ⟨by simpa only [len] using Y.count.1.trans (Nat.le_succ _),by simpa only [len] using Nat.succ_le_succ Y.count.2⟩,?_⟩⟩
    · rw [bw]
      apply restoreEdges kn sl su free (apos _).le (apos _).le _ (fun x hx=>by linarith only [(Y.raw x hx).1])
        Y.edges le_rfl _ (bs.trans tr.1)
      · have allowance:40*(C+2)≤K:=by dsimp [K];linarith only [q,cn,rn]
        nlinarith only [bs,tr.1,mul_le_mul_of_nonneg_right allowance (apos (n-1)).le]
      · rw [mc] at bl
        apply (div_le_iff₀ cpos).mpr
        exact tr.2.trans ((mul_le_mul_of_nonneg_left bl cpos.le).trans_eq (mul_comm _ _))
    · rw [bw];apply mapped Y.tree Y.raw sl su (le_max_left ..) _ (bs.trans (le_max_right ..)) zero_lt_one le_rfl
      rw [mc] at bl;linarith only [hl,bl]
  cases n with
  | zero=>omega
  | succ m=>
    let P:=roll a 0 m
    let E0:=roll e 0 m
    have plus (f:ℕ→ℝ):roll f 0 (m+1)=roll f 0 m+f m:=by simp [roll,Finset.sum_range_succ]
    have sm:S=P+a m:=plus a
    have em:E=E0+(a m*d m)^2:=plus e
    have full:E=H*S:=(div_mul_cancel₀ E sp.ne').symm
    have be:9*P≤a m ∧ E0≤P^2:=by simpa only [Nat.zero_add] using final_pulse a e apos upper 0 m (ceil m (Nat.le_succ m)) full (le_of_not_ge small)
    have normal: ((C+2)/(cut Q)^2+512*Q^2)≥0:=add_nonneg (div_nonneg (by linarith only [cn]) (sq_nonneg _)) (by positivity)
    by_cases empty:m=0
    · subst m
      have z:P=0:=by simp [P,roll]
      have ez:E0=0:=by simp [E0,roll]
      have one:Recipe.empty.Valid:=trivial
      obtain ⟨B,bw,bm,ben,bh,bf⟩:=markBlock Recipe.empty (s:=1) zero_lt_one (apos 0) (dpos 0)
        (dp 0).2.1 sp ep one (fnon _) (by change 1*0+a 0=S; linarith only [sm,z])
        (by change 1^2*0+_=E;linarith only [em,ez]) (by change 1*0≤E/S;linarith only [hl])
      refine ⟨⟨B,bm,ben,bh,?_,?_,?_,?_⟩⟩
      · have price:(1/(d 0))^2≤2:=by rw [div_pow,one_pow,div_le_iff₀ (sq_pos_of_pos (dpos 0))];linarith only [(dp 0).2.2]
        change B.tree.fee≤_;rw [bf];change 0+(1/d 0)^2≤_;linarith only [price,normal]
      · rw [bw];simp only [Recipe.word,List.map_nil,List.nil_append]
        exact ⟨List.IsChain.singleton _,⟨_,rfl,le_rfl⟩,⟨_,rfl,trivlo 0,trivhi 0⟩⟩
      · simp [bw,Recipe.word]
      · intro x hx;simp [bw,Recipe.word] at hx;subst x
        exact ⟨by linarith only [(ap 0).1],(ap 0).2.trans (le_max_left ..),dpos 0,(dp 0).2.1⟩
    have mp:0<m:=Nat.pos_of_ne_zero empty
    obtain ⟨Y⟩:=grain a d mp cn q ap dp cap (fun j hj=>src j (hj.trans (Nat.lt_succ_self m)))
      (fun j hj=>ceil j (hj.trans (Nat.le_succ m)))
    have mc:Y.tree.mass=P:=Y.mass
    have ym:0<Y.tree.mass:=mc ▸ roll_pos a apos 0 mp
    obtain ⟨B,s,b,sl,su,bn,bu,bw,bm,ben,bh,bf⟩:=dominant Y.tree ym
      (a:=a m) (by rw [mc];linarith only [be.1,mc ▸ ym]) (dpos m) (dp m).2.1 (dp m).2.2 (enon _)
      Y.energy (by rw [mc];exact be.2) Y.valid (fnon _)
      (by rw [mc,←sm,←em];exact Y.height)
    have bh':B.tree.height=H:=by rw [bh,mc,←sm,←em];rfl
    have len:B.tree.word.length=Y.tree.word.length+1:=by rw [bw];simp
    have top:a m+b≤S:=by rw [sm];rw [mc] at bu;linarith only [bu,mc ▸ ym]
    refine ⟨⟨B,(by rw [bm,mc,←sm]),ben.trans em.symm,bh',by linarith only [bf,Y.fee],?_,?_,?_⟩⟩
    · rw [bw]
      have endidx:m-1+1=m:=by omega
      have jump:a m≤R*a (m-1):=by simpa only [endidx] using rise (m-1) (by omega)
      apply restoreEdges kn (by linarith only [sl]) su free (apos _).le (apos _).le _
        (fun x hx=>by linarith only [(Y.raw x hx).1]) Y.edges le_rfl
        (by simpa only [Nat.add_sub_cancel] using (trivlo m).trans (le_add_of_nonneg_right bn))
        (top.trans tr.1)
      have avail:80*R≤K:=by dsimp [K];linarith only [q,cn]
      rw [mc] at bu
      nlinarith only [bu,be.1,jump,mul_le_mul_of_nonneg_right avail (apos (m-1)).le,mc ▸ ym]
    · rw [len];constructor
      · exact Nat.succ_le_succ Y.count.1
      · have:=Y.count.2;rw [Nat.succ_mul];omega
    · rw [bw];apply mapped Y.tree Y.raw (by linarith only [sl]) su (le_max_left ..)
        (by linarith only [(ap m).1,bn]) (top.trans (le_max_right ..)) (dpos m) (dp m).2.1

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Weighted LogisticRenewal.PilotFrontier
noncomputable section

lemma localFallback (a d:ℕ→ℝ) {s n J:ℕ} {base U Q C R:ℝ} (bp:0<base) (np:0<n) (cn:0≤C) (q:2≤Q)
    (ap:∀i<n,base≤a (s+i) ∧ a (s+i)≤U) (dp:∀i<n,1/2≤d (s+i) ∧ d (s+i)≤1 ∧ (1:ℝ)/2≤(d (s+i))^2)
    (rn:0≤R) (rise:∀i,i+1<n→a (s+(i+1))≤R*a (s+i))
    (cap:U<base*Q^(J+1)) (src:tests a (pulseEnergy a d) s n C)
    (ceil:∀i≤n,roll (pulseEnergy a d) s i≤height a (pulseEnergy a d) s n*roll a s i):
    ∃ B:Block,B.tree.mass=roll a s n ∧ B.tree.energy=roll (pulseEnergy a d) s n ∧
      B.tree.height=height a (pulseEnergy a d) s n ∧ B.tree.fee≤(C+2)/(cut Q)^2+512*Q^2+6 ∧
      Edges B.tree.word (2*Q+80*(C+2+R)) (a s) (a (s+(n-1))/(2*(C+2))) ((C+2)*a (s+(n-1))) ∧
      n≤B.tree.word.length ∧ B.tree.word.length≤n*(J+1)+1 ∧ ∀x∈B.tree.word,
      base/40≤x.1 ∧ x.1≤max U (roll a s n) ∧ 0<x.2 ∧ x.2≤1:=by
  classical
  let f(i:ℕ):ℝ:=if i<n then a (s+i)/base else 1
  let r(i:ℕ):ℝ:=if i<n then d (s+i) else 1
  have ub:base≤U:=(ap 0 np).1.trans (ap 0 np).2
  have lo i:1≤f i ∧ f i≤U/base:=by
    dsimp [f];split
    · rename_i hi;exact ⟨(le_div_iff₀ bp).mpr (by simpa only [one_mul] using (ap i hi).1),
        div_le_div_of_nonneg_right (ap i hi).2 bp.le⟩
    · exact ⟨le_rfl,(le_div_iff₀ bp).mpr (by simpa only [one_mul] using ub)⟩
  have rd i:1/2≤r i ∧ r i≤1 ∧ (1:ℝ)/2≤(r i)^2:=by dsimp [r];split <;> first | exact dp _ (by assumption) | norm_num
  have cap':U/base<Q^(J+1):=(div_lt_iff₀ bp).mpr (by simpa only [mul_comm] using cap)
  have cancel (x:ℝ):base*(x/base)=x:=by field_simp [bp.ne']
  have mv i (hi:i≤n):base*roll f 0 i=roll a s i:=by
    simp only [roll,Nat.zero_add,Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj
    dsimp only [f];rw [ite_eq_left ((Finset.mem_range.mp hj).trans_le hi),cancel _]
  have ev i (hi:i≤n):base^2*roll (pulseEnergy f r) 0 i=roll (pulseEnergy a d) s i:=by
    simp only [roll,Nat.zero_add,Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj
    have lt: j<n:=(Finset.mem_range.mp hj).trans_le hi
    simp only [pulseEnergy,f,r,ite_eq_left lt];field_simp [bp.ne']
  have hl:base*height f (pulseEnergy f r) 0 n=height a (pulseEnergy a d) s n:=by
    dsimp [height]
    rw [←ev n le_rfl,←mv n le_rfl,rat _ _ bp]
  have source:tests f (pulseEnergy f r) 0 n C:=by
    intro l ln v vp vm
    have wave:=src l ln (fun j=>v j/base) (fun i=>div_pos (vp _) bp)
      (vm.div_const bp.le)
    refine Eq.trans_le (Finset.sum_congr rfl fun j hj=>?_) wave
    have jl:= (Finset.mem_range.mp hj).trans ln
    simp only [Nat.zero_add,pulseEnergy,f,r,ite_eq_left jl,value];field_simp [bp.ne']
  have pre i (hi:i≤n):roll (pulseEnergy f r) 0 i≤height f (pulseEnergy f r) 0 n*roll f 0 i:=by
    apply le_of_mul_le_mul_left (a:=base^2) _ (sq_pos_of_pos bp)
    rw [ev i hi, show base^2*(height f (pulseEnergy f r) 0 n*roll f 0 i)=
      (base*height f (pulseEnergy f r) 0 n)*(base*roll f 0 i) by ring,hl,mv i hi]
    exact ceil i hi
  have fr i (inn:i+1<n):f (i+1)≤R*f i:=by
    dsimp only [f]
    rw [ite_eq_left inn,ite_eq_left (by omega : i<n)]
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (rise i inn) bp.le
  obtain ⟨A⟩:=fallback f r np cn q lo rd rn fr cap' source pre
  let R:=scale base A.B.tree
  have hm:R.mass=roll a s n:=(sm ..).trans (by rw [A.mass,mv n le_rfl])
  have he:R.energy=roll (pulseEnergy a d) s n:=(se ..).trans (by rw [A.energy,ev n le_rfl])
  have hh:R.height=height a (pulseEnergy a d) s n:=(sh bp _).trans (by rw [A.height,hl])
  have fee:R.fee=A.B.tree.fee:=sf bp _
  let B:Block:={
    tree:=R
    valid:=sv bp _ A.B.valid
    mass_pos:=by dsimp [R];rw [sm];exact mul_pos bp A.B.mass_pos
    energy_pos:=by dsimp [R];rw [se];exact mul_pos (sq_pos_of_pos bp) A.B.energy_pos
    attained:=by rw [hm,he,hh];rfl
    one:=fee ▸ A.B.one}
  have w:B.tree.word=A.B.tree.word.map (fun t=>(base*t.1,t.2)):=sw ..
  have l:B.tree.word.length=A.B.tree.word.length:=by rw [w,List.length_map]
  have first:base*f 0=a s:=by simp [f,np,cancel]
  have final:base*f (n-1)=a (s+(n-1)):=by simp only [f,ite_eq_left (by omega : n-1<n),cancel]
  have rail:=scaled_edges bp.le A.edges
  rw [first,show base*(f (n-1)/(2*(C+2)))=a (s+(n-1))/(2*(C+2)) by rw [←final];ring,
    show base*((C+2)*f (n-1))=(C+2)*a (s+(n-1)) by rw [←final];ring,←w] at rail
  refine ⟨B,hm,he,hh,fee.trans_le A.fee,rail,l ▸ A.count.1,l ▸ A.count.2,?_⟩
  intro x hx
  rw [w] at hx
  obtain ⟨t,tx,rfl⟩:=List.mem_map.mp hx
  obtain ⟨tl,th,dt,du⟩:=A.raw t tx
  have high:=mul_le_mul_of_nonneg_left th bp.le
  rw [mul_max_of_nonneg _ _ bp.le,cancel _,mv n le_rfl] at high
  exact ⟨by change base/40≤base*t.1; nlinarith only [mul_le_mul_of_nonneg_left tl bp.le],high,dt,du⟩

end
end LogisticRenewal.Seal
