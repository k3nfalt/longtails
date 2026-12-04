import LongTails.Proofs.SeparableLogisticIsotonic.PeriodLadderSource
import Mathlib.Data.List.Chain
import LongTails.Proofs.SeparableLogisticIsotonic.RampGrain
import LongTails.Proofs.SeparableLogisticIsotonic.PoolExtraction

namespace LogisticRenewal.Seal
open LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Thermal
noncomputable section

def rungRadius (d:ℕ→ℝ) (k:ℕ→ℕ) (t:ℕ):ℝ:=d (owner (ends (widths k)) t)
lemma rs (d:ℕ→ℝ) (k:ℕ→ℕ) (j i:ℕ) (hi:i≤k j):
    rungRadius d k (ends (widths k) j+i)=d j:=by
  unfold rungRadius
  apply congrArg d
  exact owner_at (ends (widths k)) (empty _) (increasing _ fun _=>Nat.succ_pos _) (Nat.le_add_right ..)
    (by rw [next];exact Nat.add_lt_add_left (Nat.lt_succ_of_le hi) _)

lemma weighted {z a d:ℝ} (zp:0≤z) {k:ℕ} (x v:ℕ→ℝ) (xp:∀i,0≤x i) (vm:Monotone v)
    (sum:(∑i∈Finset.range (k+1),x i)=a) (large:z*a≤x k):
    z^2*(∑i∈Finset.range (k+1),value (x i) ((x i*d)^2) (v i))≤
      value a ((a*d)^2) (z^2*v k):=by
  have pn:0≤a:=sum ▸ Finset.sum_nonneg (fun i _=>xp i)
  have lin:(∑i∈Finset.range (k+1),2*x i*v i)≤2*a*v k:=by
    rw [←sum,Finset.mul_sum,Finset.sum_mul];apply Finset.sum_le_sum
    intro i hi;apply mul_le_mul_of_nonneg_left (vm (by have:=Finset.mem_range.mp hi;omega))
    positivity [xp i]
  have last:((x k*d)^2)*(v k)^2≤∑i∈Finset.range (k+1),(x i*d)^2*(v i)^2:=
    Finset.single_le_sum (f:=fun i=>(x i*d)^2*(v i)^2) (fun i _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have sq':(z*a)^2≤(x k)^2:=pow_le_pow_left₀ (mul_nonneg zp pn) large 2
  have quad : (z*a)^2*(d*v k)^2≤∑i∈Finset.range (k+1),(x i*d)^2*(v i)^2:=
    (mul_le_mul_of_nonneg_right sq' (sq_nonneg _)).trans_eq (by ring) |>.trans last
  simp only [value,Finset.sum_sub_distrib]
  nlinarith only [mul_le_mul_of_nonneg_left quad (sq_nonneg z),mul_le_mul_of_nonneg_left lin (sq_nonneg z)]

lemma localRamp {Q:ℝ} (q:2≤Q) (a d:ℕ→ℝ) (ap:∀i,0<a i) (k:ℕ→ℕ)
    (j b:ℕ) (small:b≤k j) (v:ℕ→ℝ) (vm:Monotone v):
    let u:=ends (widths k)
    let p:=Ladder.word Q a k
    let y(t:ℕ):=v (u j+t)
    let G:=∑i∈Finset.range (b+1),p (u j+i)
    (cut Q)^2*(∑i∈Finset.range (b+1),value (p (u j+i))
      (pulseEnergy p (rungRadius d k) (u j+i)) (y i))≤value G ((G*d j)^2) ((cut Q)^2*y b):=by
  let u:=ends (widths k)
  let p:=Ladder.word Q a k
  have qp:0<Q:=by linarith
  have zp:0<cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) q]
  have loc (i:ℕ) (hi:i≤b):p (u j+i)=rung Q (a j) (k j) i:=at_slot Q a k j i (hi.trans small)
  have dr : (∑i∈Finset.range (b+1),value (p (u j+i))
      (pulseEnergy p (rungRadius d k) (u j+i)) (v (u j+i)))=
      ∑i∈Finset.range (b+1),value (p (u j+i)) ((p (u j+i)*d j)^2) (v (u j+i)):=by
    apply Finset.sum_congr rfl;intro i hi;rw [pulseEnergy,rs d k j i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans small)]
  dsimp only
  rw [dr]
  apply weighted zp.le (fun i=>p (u j+i)) (fun i=>v (u j+i)) (fun i=>(positive qp a ap k _).le)
    (vm.comp (monotone_const.add monotone_id)) rfl
  rw [Finset.sum_congr rfl (fun i hi=>loc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))),loc b le_rfl]
  exact prefix_head (ap j).le q _ _

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Thermal
noncomputable section

lemma rungmass (Q:ℝ) (qp:0<Q) (a:ℕ→ℝ) (k:ℕ→ℕ) (j:ℕ):
    (∑i∈Finset.range (k j+1),Ladder.word Q a k (ends (widths k) j+i))=a j:=by
  apply Eq.trans _ (sum_rung (a:=a j) qp (k j))
  apply Finset.sum_congr rfl;intro i hi;exact at_slot _ _ _ _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

lemma cert {Q C:ℝ} (q:2≤Q) (a d:ℕ→ℝ) (ap:∀i,0<a i) (dl:∀i,(1:ℝ)/2≤(d i)^2)
    (k:ℕ→ℕ) (N:ℕ) (old:tests a (pulseEnergy a d) 0 N C):
    tests (Ladder.word Q a k) (pulseEnergy (Ladder.word Q a k) (rungRadius d k)) 0
      (ends (widths k) N) ((C+2)/(cut Q)^2):=by
  intro T tm v vp vm
  simp only [Nat.zero_add]
  let u:=ends (widths k)
  let j:=owner u T
  have z0:u 0=0:=empty _
  have inc:StrictMono u:=increasing _ fun _=>Nat.succ_pos _
  have ij:u j≤T ∧ T<u (j+1):=owner_slot _ z0 inc T
  have jn:j<N:=by by_contra! no;have le:=inc.monotone no;change T<u N at tm;omega
  have qp:0<Q:=by linarith only [q]
  have zp:0<cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) q]
  let p:=Ladder.word Q a k
  let e:=pulseEnergy p (rungRadius d k)
  let til i:=v (u i+k i)
  have ti:Monotone til:=by
    apply monotone_nat_of_le_succ;intro i;apply vm;change (u i+k i)≤u (i+1)+k (i+1)
    have eq:u (i+1)=u i+k i+1:=by simp only [u,next,widths,Nat.add_assoc]
    omega
  have head (i:ℕ):(cut Q)^2*(∑l∈Finset.range (widths k i),value (p (u i+l)) (e (u i+l)) (v (u i+l)))≤
      value (a i) ((a i*d i)^2) ((cut Q)^2*til i):=by
    have t:=localRamp q a d ap k i (k i) le_rfl v vm
    dsimp only at t
    rw [rungmass Q qp a k i] at t
    exact t
  have part: (cut Q)^2*(∑t∈Finset.range (u j),value (p t) (e t) (v t))≤C:=by
    rw [←join (fun t=>value (p t) (e t) (v t)) (widths k) j,Finset.mul_sum]
    have orig:=old j jn _ (fun i=>mul_pos (sq_pos_of_pos zp) (vp (u i+k i)))
      (monotone_const.mul ti (fun _=>sq_nonneg _) (fun _=>(vp _).le))
    simp only [Nat.zero_add] at orig
    exact (Finset.sum_le_sum fun i _=>head i).trans orig
  let l:=T-u j
  have close:u j+l=T:=by dsimp [l];omega
  apply (le_div_iff₀ (sq_pos_of_pos zp)).mpr
  rw [mul_comm,←close,Finset.sum_range_add,mul_add]
  apply add_le_add part
  cases hl:l with
  | zero=>norm_num
  | succ b=>
    have tw:u (j+1)=u j+k j+1:=by simp only [u,next,widths,Nat.add_assoc]
    have small:b≤k j:=by omega
    apply (localRamp q a d ap k j b small v vm).trans
    dsimp only; unfold value
    let x:ℝ:=(∑i∈Finset.range (b+1),p (u j+i))*((cut Q)^2*v (u j+b))
    change 2*(∑i∈Finset.range (b+1),p (u j+i))*((cut Q)^2*v (u j+b))-
      ((∑i∈Finset.range (b+1),p (u j+i))*d j)^2*((cut Q)^2*v (u j+b))^2≤2
    have xcap:2*x-(d j)^2*x^2≤2:=by
      nlinarith only [mul_le_mul_of_nonneg_right (dl j) (sq_nonneg x),sq_nonneg (x-2)]
    dsimp only [x] at xcap;convert xcap using 1;ring

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Thermal
noncomputable section

lemma localCost {Q:ℝ} (q:2≤Q) (a d:ℕ→ℝ) (ap:∀i,0<a i) (k:ℕ→ℕ)
    (j l:ℕ) (small:l≤k j+1):
    let u:=ends (widths k)
    let p:=Ladder.word Q a k
    let e:=pulseEnergy p (rungRadius d k)
    roll e (u j) l ≤ a j*(d j)^2*roll p (u j) l ∧ roll p (u j) l≤a j:=by
  let u:=ends (widths k)
  let p:=Ladder.word Q a k
  have qp:0<Q:=by linarith only [q]
  have pos i:0<p (u j+i):=positive qp a ap k _
  refine ⟨?_,?_⟩
  · unfold roll
    rw [Finset.mul_sum];apply Finset.sum_le_sum
    intro i hi
    have il:i≤k j:=by have := Finset.mem_range.mp hi; omega
    have bound:p (u j+i)≤a j:= (at_slot Q a k j i il).trans_le (rungle q (ap j).le il)
    rw [pulseEnergy,rs d k j i il]
    change (p (u j+i)*d j)^2≤a j*(d j)^2*p (u j+i)
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound (pos i).le) (sq_nonneg (d j))]
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono small) (fun i _ _=>(pos i).le)).trans_eq (rungmass Q qp a k j)

lemma complete {Q:ℝ} (q:2≤Q) (a d:ℕ→ℝ) (ap:∀i,0<a i) (k:ℕ→ℕ) (N:ℕ):
    let p:=Ladder.word Q a k
    let endp:=ends (widths k) N
    roll p 0 endp=roll a 0 N ∧
    roll (pulseEnergy p (rungRadius d k)) 0 endp≤roll (pulseEnergy a d) 0 N:=by
  have qp:0<Q:=by linarith only [q]
  simp only [roll,Nat.zero_add]
  refine ⟨mass Q qp a k N,?_⟩
  rw [←join _ (widths k) N]
  apply Finset.sum_le_sum;intro j _
  have c:=(localCost q a d ap k j (k j+1) le_rfl).1
  dsimp only [roll] at c
  rw [rungmass Q qp a k j] at c
  apply c.trans_eq;dsimp [pulseEnergy];ring

lemma ceilings {Q H:ℝ} (q:2≤Q) (a d:ℕ→ℝ) (ap:∀i,0<a i) (k:ℕ→ℕ) (N:ℕ)
    (old:∀i≤N,roll (pulseEnergy a d) 0 i≤H*roll a 0 i):
    let p:=Ladder.word Q a k
    let u:=ends (widths k)
    ∀T≤u N,roll (pulseEnergy p (rungRadius d k)) 0 T≤H*roll p 0 T:=by
  let u:=ends (widths k)
  let p:=Ladder.word Q a k
  let e:=pulseEnergy p (rungRadius d k)
  change ∀T≤u N, roll e 0 T ≤ H*roll p 0 T
  intro T ht
  by_cases done:T=u N
  · subst T;obtain ⟨m,en⟩:=complete q a d ap k N
    exact en.trans (m ▸ old N le_rfl)
  let j:=owner u T
  have inc:StrictMono u:=increasing _ fun _=>Nat.succ_pos _
  have rr:u j≤T ∧ T<u (j+1):=owner_slot _ (empty _) inc T
  have jn:j<N:=by by_contra! no;have:=inc.monotone no;change T≤u N at ht;omega
  let l:=T-u j
  have back:u j+l=T:=by dsimp [l];omega
  have width:l≤k j+1:=by have eq:u (j+1)=u j+(k j+1):=next _ _;omega
  obtain ⟨c,b⟩:=localCost q a d ap k j l width
  have sn:0≤roll p (u j) l:=Finset.sum_nonneg (fun i _=>(positive (by linarith only [q]:0<Q) a ap k _).le)
  obtain ⟨first,low⟩:=complete q a d ap k j
  have start:=old j jn.le
  have last:=old (j+1) jn
  have add (f:ℕ→ℝ):roll f 0 (j+1)=roll f 0 j+f j:=by simp [roll,Finset.sum_range_succ]
  rw [add _,add _] at last
  change roll (pulseEnergy a d) 0 j+(a j*d j)^2≤H*(roll a 0 j+a j) at last
  change roll e 0 T≤H*roll p 0 T
  rw [←back,roll_add,roll_add,Nat.zero_add,first]
  have between:roll (pulseEnergy a d) 0 j+a j*(d j)^2*roll p (u j) l≤H*(roll a 0 j+roll p (u j) l):=by
    apply le_of_mul_le_mul_right (a:=a j) _ (ap j)
    nlinarith only [mul_le_mul_of_nonneg_right start (sub_nonneg.mpr b),mul_le_mul_of_nonneg_right last sn]
  exact (add_le_add low c).trans between

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Thermal
noncomputable section

abbrev jumping (R:ℝ) (w:List (ℝ×ℝ)):=w.IsChain (fun x y=>y.1≤R*x.1)
structure Edges (w:List (ℝ×ℝ)) (R head lo hi:ℝ):Prop where
  chain:jumping R w
  first:∃f,f∈w.head? ∧ f.1≤head
  last:∃l,l∈w.getLast? ∧ lo≤l.1 ∧ l.1≤hi

lemma scaled_edges {w:List (ℝ×ℝ)} {R head lo hi s:ℝ} (sl:0≤s)
    (source:Edges w R head lo hi):
    Edges (w.map (fun x=>(s*x.1,x.2))) R (s*head) (s*lo) (s*hi):=by
  obtain ⟨first,hf,fb⟩:=source.first
  obtain ⟨last,hl,lb,ub⟩:=source.last
  conv at hf => change w.head?=some first
  conv at hl => change w.getLast?=some last
  refine ⟨List.isChain_map_of_isChain (R:=fun (x y:ℝ×ℝ)=>y.1≤R*x.1) _ (fun x y h=>?_) source.chain,
    ⟨(s*first.1,first.2),by simp [hf],mul_le_mul_of_nonneg_left fb sl⟩,
    ⟨(s*last.1,last.2),by simp [hl],mul_le_mul_of_nonneg_left lb sl,mul_le_mul_of_nonneg_left ub sl⟩⟩
  change s*y.1≤R*(s*x.1);nlinarith only [mul_le_mul_of_nonneg_left h sl]

lemma last_edges {w:List (ℝ×ℝ)} {R K head cap lo hi a d:ℝ} (kn:0≤K)
    (weak:R≤K) (non:∀x∈w,0≤x.1) (fwd:head≤cap) (grow:a≤K*lo)
    (base:Edges w R head lo hi):
    Edges (w++[(a,d)]) K cap a a:=by
  obtain ⟨first,hf,fb⟩:=base.first
  obtain ⟨last,hl,lb,ub⟩:=base.last
  change w.head?=some first at hf
  change w.getLast?=some last at hl
  refine ⟨?_,⟨first,by simp [hf],fb.trans fwd⟩,⟨(a,d),by simp,le_rfl,le_rfl⟩⟩
  apply List.isChain_append.mpr
  refine ⟨base.chain.imp_of_mem_imp (fun x y hx _ h=>h.trans (mul_le_mul_of_nonneg_right weak (non x hx))),
    List.IsChain.singleton _,?_⟩
  intro x hx y hy
  simp only [hl,Option.mem_some_iff] at hx
  simp only [List.head?_cons,Option.mem_some_iff] at hy
  subst x;subst y
  exact grow.trans (mul_le_mul_of_nonneg_left lb kn)

lemma full_edges {Q:ℝ} (q:2≤Q) (a d:ℕ→ℝ) (k:ℕ→ℕ) (ap:∀i,1≤a i) (rng:∀i,Q^(k i)≤a i ∧ a i<Q^(k i+1))
    {n:ℕ} (np:0<n):
    Edges (Motif.word (Ladder.word Q a k) (rungRadius d k) 0 (ends (widths k) n))
      (2*Q) (a 0) (a (n-1)/2) (a (n-1)):=by
  let u:=ends (widths k)
  let p:=Ladder.word Q a k
  let r:=rungRadius d k
  have step:=alternate q a ap k rng
  have nn:n-1+1=n:=by omega
  let j:=n-1
  have last:u n=u j+k j+1:=by rw [←nn];simp only [u,j,next,widths,Nat.add_assoc]
  have pos:u n>0:=by omega
  have idx:u n-1=u j+k j:=by omega
  have qp:0<Q:=by linarith only [q]
  have z:0<cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) q]
  have z2:1/2≤cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(2:ℝ)) q]
  have posA:0≤a j:=by linarith only [ap j]
  have atlast:p (u n-1)=rung Q (a j) (k j) (k j):=idx ▸ at_slot Q a k j (k j) le_rfl
  have low: a j/2≤p (u n-1):=by
    have h:=prefix_head posA q (k j) (k j); rw [sum_rung qp,←atlast] at h
    nlinarith only [h,mul_le_mul_of_nonneg_right z2 posA]
  have high:p (u n-1)≤a j:=atlast.trans_le (rungle q posA le_rfl)
  have first:p 0≤a 0:=(step.2.2 0).trans_eq (by rfl)
  change Edges (List.ofFn (fun i:Fin (u n)=>(p (0+i),r (0+i)))) _ _ _ _
  refine ⟨?_,⟨(p 0,r 0),?_,first⟩,⟨(p (u n-1),r (u n-1)),?_,low,high⟩⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    simp only [List.getElem_ofFn,Nat.zero_add]
    exact step.2.1 i
  · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using pos)]
    simp
  · rw [List.getLast?_eq_getElem?,List.length_ofFn,List.getElem?_eq_getElem (by simp only [List.length_ofFn];omega)]
    simp

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Thermal LogisticRenewal.Weighted
noncomputable section

structure Fragment (n N:ℕ) (S E H C U R head last:ℝ) where
  tree:Recipe
  valid:tree.Valid
  mass:tree.mass=S
  energy:tree.energy≤E
  height:tree.height≤H
  fee:tree.fee≤C
  edges:Edges tree.word R head (last/2) last
  count:n≤tree.word.length ∧ tree.word.length≤N
  raw:∀ x∈tree.word,(1:ℝ)/2≤x.1 ∧ x.1≤U ∧ 0<x.2 ∧ x.2≤1

lemma fnon (Y:Recipe):0≤Y.fee:=by
  induction Y with
  | empty=>rfl
  | mark a d t ih=>exact add_nonneg ih (sq_nonneg _)
  | join l r il ir=>exact il.trans (le_max_left ..)

lemma enon (Y:Recipe):0≤Y.energy:=by
  induction Y with
  | empty=>rfl
  | mark a d t ih=>exact add_nonneg ih (sq_nonneg _)
  | join l r il ir=>exact add_nonneg il ir

lemma grain (a d:ℕ→ℝ) {n J:ℕ} {U Q H C:ℝ} (np:0<n) (cn:0≤C) (q:2≤Q)
    (ap:∀i,1≤a i ∧ a i≤U) (dp:∀i,1/2≤d i ∧ d i≤1 ∧ (1:ℝ)/2≤(d i)^2)
    (cap:U<Q^(J+1)) (src:tests a (pulseEnergy a d) 0 n C)
    (ceil:∀i≤n,roll (pulseEnergy a d) 0 i≤H*roll a 0 i):
    Nonempty (Fragment n (n*(J+1)) (roll a 0 n) (roll (pulseEnergy a d) 0 n)
      H ((C+2)/(cut Q)^2+512*Q^2+4) U (2*Q) (a 0) (a (n-1))):=by
  classical
  have qp:0<Q:=by linarith only [q]
  have apos i:0<a i:=zero_lt_one.trans_le (ap i).1
  choose k width rng using fun i=>Ladder.choose q (ap i).1 (ap i).2 cap
  let p:=Ladder.word Q a k
  let r:=rungRadius d k
  let u:=ends (widths k)
  have jump:=alternate q a (fun i=>(ap i).1) k rng
  have len:n≤u n:=(increasing (widths k) (fun _=>Nat.succ_pos _)).id_le n
  have size:u n≤n*(J+1):=by
    have b:=Finset.sum_le_sum (s:=Finset.range n) (fun i _=>Nat.succ_le_succ (width i))
    simpa only [u,ends,widths,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,Nat.succ_eq_add_one] using b
  have ppos i:0<p i:=positive qp a apos k i
  have rlo i:1/2≤r i:= (dp _).1
  have rhi i:r i≤1:=(dp _).2.1
  have ce:=cert q a d apos (fun i=>(dp i).2.2) k n src
  obtain ⟨Y,bill⟩:=RampGrain.make p r ppos rlo (r:=2*Q) (by linarith only [q])
    (D:=512*Q^2) (by ring_nf; rfl) jump.2.1 (u n) (np.trans_le len) 0 _ (div_nonneg (by linarith only [cn]) (sq_nonneg _)) ce
  have complete:=complete q a d apos k n
  have all:=ceilings q a d apos k n ceil
  obtain ⟨v,vp,vu,ve⟩:=Y.owns
  have yh:Y.R.height≤H:=by
    apply le_of_mul_le_mul_right (a:=roll p 0 v) _ (roll_pos p ppos 0 vp)
    rw [←ve];exact all v vu
  have sz:Y.R.word.length=u n:=by rw [Y.chronological];simp [Motif.word]
  refine ⟨⟨Y.R,Y.valid,Y.mass.trans complete.1,Y.energy.trans_le complete.2,yh,bill,(by rw [Y.chronological];exact full_edges q a d k (fun i=>(ap i).1) rng np),
    ⟨len.trans_eq sz.symm,sz.le.trans size⟩,?_⟩⟩
  intro x hx
  rw [Y.chronological,Motif.word,List.mem_ofFn] at hx
  obtain ⟨i,rfl⟩:=hx
  simp only [Nat.zero_add]
  exact ⟨jump.1 _,(jump.2.2 _).trans (ap _).2,lt_of_lt_of_le (by norm_num) (rlo _),rhi _⟩

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Motif
noncomputable section

lemma last_bound {P E a e H:ℝ} (pp:0≤P) (ap:0<a) (radius:e≤a^2)
    (cap:E≤H*P) (att:E+e=H*(P+a)) (crowded:9*(P+a)^2≤10*(E+e)):
    9*P≤a:=by
  have ha:H≤a:=by
    apply le_of_mul_le_mul_right (a:=a) _ ap
    nlinarith only [radius,cap,att]
  have pos:0<P+a:=add_pos_of_nonneg_of_pos pp ap
  apply le_of_mul_le_mul_right (a:=P+a) _ pos
  nlinarith only [crowded,att,mul_le_mul_of_nonneg_right ha pos.le]

lemma roll_energy (p e:ℕ→ℝ) (pp:∀i,0<p i) (upper:∀i,e i≤(p i)^2)
    (s n:ℕ) : roll e s n≤(roll p s n)^2 := by
  induction n with
  | zero => simp [roll]
  | succ n ih =>
    have non:0≤roll p s n:=Finset.sum_nonneg fun _ _=>(pp _).le
    change (∑i∈Finset.range (n+1),e (s+i))≤(∑i∈Finset.range (n+1),p (s+i))^2
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    change roll e s n+e (s+n)≤(roll p s n+p (s+n))^2
    nlinarith only [ih,upper (s+n),mul_nonneg non (pp (s+n)).le]

lemma final_pulse (p e:ℕ→ℝ) (pp:∀i,0<p i) (upper:∀i,e i≤(p i)^2)
    (s n:ℕ) {H:ℝ}
    (cap:roll e s n≤H*roll p s n)
    (att:roll e s (n+1)=H*roll p s (n+1))
    (crowded:9*(roll p s (n+1))^2≤10*roll e s (n+1)):
    9*roll p s n≤p (s+n) ∧ roll e s n≤(roll p s n)^2:=by
  have plus (f:ℕ→ℝ):roll f s (n+1)=roll f s n+f (s+n):=Finset.sum_range_succ _ _
  rw [plus e,plus p] at att crowded
  exact ⟨last_bound (Finset.sum_nonneg fun _ _=>(pp _).le) (pp _) (upper _) cap att crowded,
    roll_energy p e pp upper s n⟩

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open LogisticRenewal.Motif LogisticRenewal.Weighted
noncomputable section

lemma restoreEdges {w:List (ℝ×ℝ)} {R K s orig start last a d low high:ℝ}
    (kn:0≤K) (sl:1/20≤s) (su:s≤1) (rp:R≤K) (op:0≤start) (lp:0≤last)
    (upgrade:40*a≤K*last) (non:∀x∈w,0≤x.1) (base:Edges w R start (last/2) last)
    (start0:start≤orig) (al:low≤a) (au:a≤high):
    Edges (w.map (fun t=>(s*t.1,t.2))++[(a,d)]) K orig low high:=by
  have sn:0≤s:=by linarith only [sl]
  have ed:=scaled_edges sn base
  have mn(x:ℝ×ℝ)(xm:x∈w.map (fun t=>(s*t.1,t.2))):0≤x.1:=by
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp xm
    exact mul_nonneg sn (non t ht)
  have cost:a≤K*(s*(last/2)):=by
    nlinarith only [upgrade,mul_le_mul_of_nonneg_right sl (mul_nonneg kn lp)]
  have big:=last_edges (d:=d) kn rp mn ((mul_le_of_le_one_left op su).trans start0) cost ed
  have fin:∃l,l∈(w.map (fun t=>(s*t.1,t.2))++[(a,d)]).getLast? ∧ low≤l.1 ∧ l.1≤high:=
    ⟨(a,d),by simp,al,au⟩
  exact ⟨big.chain,big.first,fin⟩

lemma budget_ratio (a d:ℕ→ℝ) {n:ℕ} {C:ℝ} (ap:∀i,0<a i) (dl:(1:ℝ)/2≤(d n)^2)
    (src:tests a (pulseEnergy a d) 0 (n+1) C):
    let S:=roll a 0 (n+1)
    let E:=roll (pulseEnergy a d) 0 (n+1)
    S^2≤(C+2)*E:=by
  let S:=roll a 0 (n+1)
  let E:=roll (pulseEnergy a d) 0 (n+1)
  have dn : d n≠0:=by intro z;rw [z] at dl;norm_num at dl
  have pos:0<E:=Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),
    by change 0<(a (0+n)*d (0+n))^2;simp only [Nat.zero_add];exact sq_pos_of_ne_zero (mul_ne_zero (ap _).ne' dn)⟩
  have s0:0<S:=roll_pos a ap 0 (Nat.succ_pos n)
  let v:=S/E
  have vpos:0<v:=div_pos s0 pos
  have lower:=src n (Nat.lt_succ_self _) (fun _=>v) (fun _=>vpos) monotone_const
  have extra:value (a n) ((a n*d n)^2) v≤2:=by
    unfold value
    nlinarith only [mul_le_mul_of_nonneg_right dl (sq_nonneg (a n*v)),sq_nonneg (a n*v-2)]
  have agg:(∑i∈Finset.range n,value (a (0+i)) (pulseEnergy a d (0+i)) v)+value (a (0+n)) (pulseEnergy a d (0+n)) v ≤ C+2:=add_le_add lower (by simpa only [Nat.zero_add,pulseEnergy] using extra)
  rw [←Finset.sum_range_succ,test_const] at agg
  have id:2*v*S-v^2*E=S^2/E:=by dsimp [v];field_simp [pos.ne'];ring
  exact (div_le_iff₀ pos).mp ((id ▸ agg):S^2/E≤C+2)

lemma terminalScale {S E P Ep H a e C:ℝ} (sp:0<S) (cn:0≤C) (pos:0<a) (pre:Ep≤H*P)
    (mass:P+a=S) (energy:Ep+e=E) (endp:E=H*S) (lower:a^2≤2*E) (unit:e≤a^2)
    (price:S^2≤(C+2)*E):
    S≤(C+2)*a ∧ a≤2*(C+2)*H:=by
  have h:H≤a:=by
    apply le_of_mul_le_mul_right (a:=a) _ pos
    nlinarith only [pre,energy,endp,unit,congrArg (fun x:ℝ=>H*x) mass]
  have price':S≤(C+2)*H:=by
    apply le_of_mul_le_mul_right (a:=S) _ sp
    nlinarith only [price,congrArg (fun x:ℝ=>(C+2)*x) endp]
  have hp:0≤H:=by
    rw [endp] at lower; apply nonneg_of_mul_nonneg_left (b:=S) _ sp
    nlinarith only [lower,sq_nonneg a]
  refine ⟨price'.trans (mul_le_mul_of_nonneg_left h (by linarith only [cn])),?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [lower,endp,mul_le_mul_of_nonneg_left price' hp,
    mul_nonneg (sq_nonneg ((C+1)*H)) (by norm_num:0≤(4:ℝ)),
    mul_nonneg cn (sq_nonneg H),sq_nonneg H]

lemma sourceLast (a d:ℕ→ℝ) {N:ℕ} (np:0<N) {C:ℝ} (cn:0≤C) (ap:∀i,0<a i)
    (upper:∀i,pulseEnergy a d i≤(a i)^2) (dl:∀i,(1:ℝ)/2≤(d i)^2)
    (src:tests a (pulseEnergy a d) 0 N C)
    (ceil:∀i≤N,roll (pulseEnergy a d) 0 i≤height a (pulseEnergy a d) 0 N*roll a 0 i):
    roll a 0 N≤(C+2)*a (N-1) ∧ a (N-1)≤2*(C+2)*height a (pulseEnergy a d) 0 N:=by
  cases N with
  | zero=>omega
  | succ n=>
    simp only [Nat.add_sub_cancel]
    have plus(f:ℕ→ℝ):roll f 0 n+f n=roll f 0 (n+1):=by simp [roll,Finset.sum_range_succ]
    have sp:=roll_pos a ap 0 np
    have lower:(a n)^2≤2*roll (pulseEnergy a d) 0 (n+1):=by
      rw [←plus]
      have en:0≤roll (pulseEnergy a d) 0 n:=Finset.sum_nonneg fun i _=>sq_nonneg _
      dsimp only [pulseEnergy]
      nlinarith only [en,mul_le_mul_of_nonneg_right (dl n) (sq_nonneg (a n))]
    exact terminalScale sp cn (ap n) (ceil n (Nat.le_succ n)) (plus a) (plus (pulseEnergy a d))
      (div_mul_cancel₀ _ sp.ne').symm lower (upper n) (budget_ratio a d ap (dl n) src)
end
end LogisticRenewal.Seal
