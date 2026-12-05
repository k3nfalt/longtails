import LongTails.Proofs.SeparableLogisticNestedLifts.Matched

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair StackClock
noncomputable section

lemma index_of_group {f:ℕ→ℕ} (mono:StrictMono f) {C j h:ℕ} (hc:h<C) (lo:f h≤j) (hi:j<f (h+1)):
    oldBlock f C j=h:=by
  have p:=group ((mono.monotone (Nat.zero_le h)).trans lo) (hi.trans_le (mono.monotone hc))
  apply le_antisymm
  · by_contra! gt
    exact (not_le_of_gt hi) ((mono.monotone gt).trans p.2.1)
  · by_contra! lt
    exact (not_le_of_gt p.2.2) ((mono.monotone lt).trans lo)

lemma stamp_at {f:ℕ→ℕ} (mono:StrictMono f) {C h:ℕ} (hc:h<C) (K s:ℕ) (hi:f h+s<f (h+1)):
    stamp f C K (f h+s)=edge f K h+K+s:=by
  have lo:f h≤f h+s:=Nat.le_add_right ..
  have early:f 0≤f h+s:=(mono.monotone (Nat.zero_le h)).trans lo
  rw [stamp,ite_eq_right (not_lt.mpr early),index_of_group mono hc lo hi]
  dsimp only [edge];rw [Nat.succ_mul];omega

def properDate (f:ℕ→ℕ) (C J h j:ℕ) (b:Bool):=edge f (2*J) (C-1-h)+(2*J-1-digitOf j b)
lemma clock_split {f:ℕ→ℕ} (mono:StrictMono f) (C J:ℕ) {t:ℕ} (live:t<edge f (2*J) C):
    (∃s<f C,t=stamp f C (2*J) s) ∨ (∃h<C,∃j<J,∃b,t=properDate f C J h j b):=by
  have ef:edge f (2*J) 0=f 0:=by simp [edge]
  by_cases e:t<f 0
  · exact Or.inl ⟨t,e.trans_le (mono.monotone (Nat.zero_le _)),by simp only [stamp,ite_eq_left e]⟩
  have lo:edge f (2*J) 0≤t:=by rw [ef];omega
  let h:=oldBlock (edge f (2*J)) C t
  let d:=t-edge f (2*J) h
  have p:=group lo live
  change h<C ∧ edge f (2*J) h≤t ∧ t<edge f (2*J) (h+1) at p
  have eq:t=edge f (2*J) h+d:=(Nat.add_sub_of_le p.2.1).symm
  by_cases ds:d<2*J
  · let j:=J-1-d/2
    let b:=decide (d%2=1)
    have jb:j<J:=by dsimp only [j];omega
    have delta:2*J-1-digitOf j b=d:=by
      dsimp only [digitOf,j,b]
      split <;> rename_i m <;> simp only [decide_eq_true_eq] at m <;> omega
    exact Or.inr ⟨C-1-h,by omega,j,jb,b,by rw [properDate,delta,show C-1-(C-1-h)=h by omega,eq]⟩
  · let s:=d-2*J
    have t':t=edge f (2*J) h+2*J+s:=by dsimp only [s];omega
    have lim:=p.2.2
    unfold edge at lim
    rw [Nat.succ_mul] at lim
    dsimp only [edge] at eq
    have hi:f h+s<f (h+1):=by dsimp only [s];omega
    exact Or.inl ⟨f h+s,hi.trans_le (mono.monotone p.1),by rw [stamp_at mono p.1 (2*J) s hi];exact t'⟩

lemma Data.decompose {e:Env} (Z:Data e) {t:ℕ} (live:t<e.horizon):
    (∃s<e.f e.C,t=e.finalDate s) ∨ (∃h<e.C,∃j<e.L,∃b,t=innerDate e h j b) ∨
    (∃h<e.C₂,∃j<e.M,∃b,t=outerDate e h j b):=by
  rcases clock_split Z.order.2 e.C₂ e.M live with ⟨s,sc,eq⟩|w
  · have lp:0<e.L:=Z.seed.lp
    have end':e.F e.C₂=edge e.f (2*e.L) e.C:=boundary _ _ _ (by omega)
    rw [end'] at sc
    rcases clock_split Z.order.1 e.C e.L sc with ⟨v,vc,id⟩|⟨h,hc,j,jc,b,id⟩
    · exact Or.inl ⟨v,vc,by rw [eq,id];rfl⟩
    · let a:=e.C₂-1-address e h j b
      have z:=reflected jc b
      have leaf:=reverse_address hc (digitOf_spec jc b).1
      have addr:a=(e.C-1-h)*(2*e.L)+(2*e.L-1-digitOf j b):=leaf
      have saddr:e.F a=s:=by rw [addr,show e.F=StackClock.next e.f (2*e.L) from rfl,locate _ _ z.1,id];rfl
      have cap:address e h j b<e.C₂:=by
        have h':=Nat.mul_le_mul_right (2*e.L) hc
        have i':=(digitOf_spec jc b).1
        rw [Nat.succ_mul] at h';dsimp only [address,Env.C₂];omega
      have ac:a<e.C₂:=by dsimp only [a];omega
      have lifted:=stamp_at Z.order.2 ac (2*e.M) 0 (by simpa only [Nat.add_zero] using Z.order.2 (Nat.lt_succ_self a))
      simp only [Nat.add_zero] at lifted
      exact Or.inr (Or.inl ⟨h,hc,j,jc,b,by rw [eq,←saddr];exact lifted⟩)
  · exact Or.inr (Or.inr w)

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair StackClock
noncomputable section

def injection {α:Type*} {n:ℕ} (b:Bool) (x z:α):Fin (n+2)→α:=join (if b then x else z) (if b then z else x) (fun _=>z)

lemma stamped_actions {n:ℕ} {f:ℕ→ℕ} (mono:StrictMono f) (C:ℕ) (D:Schedule) (w:ℕ→Fin n→ℝ)
    (old:ℕ→Fin n→Option Bool) {t:ℕ} (live:t<f C) (pos:0<f 0):
    let j:=stamp f C (2*D.length) t
    let v:=if t=0 then (1:ℝ)/2 else 0
    let bit:=if t=0 then none else some false
    extended f C D w j=join v v (w t) ∧ tag f C D.length old j=join bit bit (old t):=by
  intro j v bit
  by_cases early:t<f 0
  · have addr:j=t:=by simp only [j,stamp,ite_eq_left early]
    rw [addr]
    simp only [extended,tag,whereAt,ite_eq_left early];exact ⟨rfl,rfl⟩
  · let h:=oldBlock f C t
    have g:=group (le_of_not_gt early) live
    change h<C ∧ f h≤t ∧ t<f (h+1) at g
    let s:=t-f h
    have eq:f h+s=t:=Nat.add_sub_of_le g.2.1
    have live':f h+s<f (h+1):=eq ▸ g.2.2
    have addr:j=edge f (2*D.length) h+2*D.length+s:=by dsimp only [j];rw [←eq];exact stamp_at mono g.1 _ s live'
    have site:=at_ordinary (K:=2*D.length) mono g.1 s live'
    have z:t≠0:=by omega
    simp only [addr,extended,tag,site,eq,v,bit,ite_eq_right z];exact ⟨trivial,trivial⟩

lemma proper_actions {n:ℕ} {f:ℕ→ℕ} (mono:StrictMono f) (C:ℕ) (D:Schedule) (w:ℕ→Fin n→ℝ)
    (old:ℕ→Fin n→Option Bool) {h j:ℕ} (hc:h<C) (jc:j<D.length) (b:Bool):
    let t:=properDate f C D.length h j b
    extended f C D w t=injection b (D.amount h j b) 0 ∧
    tag f C D.length old t=injection b none (some false):=by
  intro t
  have ⟨dc,idx,side⟩:=reflected jc b
  have eq:=at_proper mono (show C-1-h<C by omega) dc
  dsimp only [t,properDate,extended,tag,injection]
  rw [eq]
  simp only [idx,side,show C-1-(C-1-h)=h by omega,and_self]

lemma Data.innerStamp {e:Env} (Z:Data e) {h j:ℕ} (hc:h<e.C) (jc:j<e.L) (b:Bool):
    let s:=properDate e.f e.C e.L h j b
    s<e.F e.C₂ ∧ 0<s ∧ innerDate e h j b=stamp e.F e.C₂ (2*e.M) s:=by
  let a:=e.C₂-1-address e h j b
  have z:=reflected jc b
  have addr:a=(e.C-1-h)*(2*e.L)+(2*e.L-1-digitOf j b):=reverse_address hc (digitOf_spec jc b).1
  intro s
  have at':e.F a=s:=by rw [addr,show e.F=StackClock.next e.f (2*e.L) from rfl,locate _ _ z.1];rfl
  have ct:=Nat.mul_le_mul_right (2*e.L) hc
  have di:=(digitOf_spec jc b).1
  rw [Nat.succ_mul] at ct
  have fit:address e h j b<e.C₂:=by dsimp only [address,Env.C₂];omega
  have ac:a<e.C₂:=by dsimp only [a];omega
  have fp:0<e.F 0:=by simp [Env.F,StackClock.next,Env.f,Dates.origin]
  rw [←at']
  refine ⟨Z.order.2 ac,fp.trans_le (Z.order.2.monotone (Nat.zero_le _)),?_⟩
  symm
  change stamp e.F e.C₂ (2*e.M) (e.F a)=edge e.F (2*e.M) a+2*e.M
  simpa only [Nat.add_zero] using stamp_at Z.order.2 ac (2*e.M) 0 (by simpa only [Nat.add_zero] using Z.order.2 (Nat.lt_succ_self a))

lemma Data.actions {e:Env} (Z:Data e) (x:e.X):
    (∀t<e.f e.C,let v:=if t=0 then (1:ℝ)/2 else 0
                 let bit:=if t=0 then none else some false
                 e.nine x (e.finalDate t)=join v v (join v v (e.source x t)) ∧
                 e.tag₉ (e.finalDate t)=join bit bit (join bit bit (e.tag₅ t))) ∧
    (∀h<e.C,∀j<e.L,∀b,e.nine x (innerDate e h j b)=join 0 0 (injection b ((e.D x).amount h j b) 0) ∧
                       e.tag₉ (innerDate e h j b)=join (some false) (some false) (injection b none (some false))) ∧
    (∀h<e.C₂,∀j<e.M,∀b,e.nine x (outerDate e h j b)=injection b ((e.G x).amount h j b) 0 ∧
                       e.tag₉ (outerDate e h j b)=injection b none (some false)):=by
  have f₀:e.f 0=e.burn+1:=Dates.origin ..
  have F₀:e.F 0=e.f 0:=by simp [Env.F,StackClock.next]
  have fp:0<e.f 0:=by omega
  have Fp:0<e.F 0:=by omega
  have end':e.F e.C₂=edge e.f (2*e.L) e.C:=by
    have p:0<e.L:=Z.seed.lp
    exact boundary _ _ _ (by omega)
  refine ⟨?_,?_,fun h hc j jc b=>proper_actions Z.order.2 _ (e.G x) _ _ hc jc b⟩
  · intro t tc v bit
    have one:=stamped_actions Z.order.1 _ (e.D x) (e.source x) e.tag₅ tc fp
    have live:e.middleDate t<e.F e.C₂:=by rw [end'];exact (stamp_bounds _ tc).2
    have two:=stamped_actions Z.order.2 _ (e.G x) (e.seven x) e.tag₇ live Fp
    have eq:e.middleDate t=0 ↔ t=0:=by
      constructor
      · intro z;have st:= (stamp_bounds (2*e.L) tc).1;change t≤e.middleDate t at st;omega
      · rintro rfl;exact ite_eq_left fp
    change e.seven x (e.middleDate t)=_ ∧ e.tag₇ (e.middleDate t)=_ at one
    change e.nine x (e.finalDate t)=_ ∧ e.tag₉ (e.finalDate t)=_ at two
    simp only [eq,one.1,one.2] at two
    exact two
  · intro h hc j jc b
    let s:=properDate e.f e.C e.L h j b
    obtain ⟨sc,sp,tt⟩:=Z.innerStamp hc jc b
    have A:=proper_actions Z.order.1 _ (e.D x) (e.source x) e.tag₅ hc jc b
    change e.seven x s=_ ∧ e.tag₇ s=_ at A
    change s<e.F e.C₂ at sc
    have B:=stamped_actions Z.order.2 _ (e.G x) (e.seven x) e.tag₇ sc Fp
    change e.nine x (stamp e.F e.C₂ (2*e.M) s)=_ ∧ e.tag₉ (stamp e.F e.C₂ (2*e.M) s)=_ at B
    change 0<s at sp
    rw [tt]
    simpa only [ite_eq_right sp.ne',A.1,A.2] using B

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine

namespace LongTails.Proofs.SeparableLogisticPairExtension.Nine
open SeparableLogisticNestedPair StackClock
noncomputable section

def blockStart (f:ℕ→ℕ) (K L h:ℕ):=edge (StackClock.next f K) L (h*K)
def blockStop (f:ℕ→ℕ) (K L h:ℕ):=blockStart f K L h+K*(L+1)

lemma lifted_block {f:ℕ→ℕ} {K L h d:ℕ} (dc:d<K):
    edge (StackClock.next f K) L (h*K+d)=blockStart f K L h+d*(L+1):=by
  have kp:0<K:=by omega
  unfold blockStart edge
  rw [locate f h dc,boundary f K h kp,Nat.add_mul]
  ring

lemma block_stop {f:ℕ→ℕ} {C K L h:ℕ} (mono:StrictMono f) (M:StrictMono (StackClock.next f K))
    (kp:0<K) (hc:h<C):
    stamp (StackClock.next f K) (C*K) L (stamp f C K (f h))=blockStop f K L h:=by
  let a:=h*K+(K-1)
  have idx:K-1<K:=by omega
  have inc:=Nat.mul_le_mul_right K hc
  rw [Nat.succ_mul] at inc
  have ac:a<C*K:=by dsimp only [a];omega
  have end':a+1=(h+1)*K:=by dsimp only [a];rw [Nat.succ_mul];omega
  let F:=StackClock.next f K
  have base:F a=edge f K h+(K-1):=locate f h idx
  have cap:F a+1<F (a+1):=by
    rw [base,end',show F ((h+1)*K)=edge f K (h+1) from boundary _ _ _ kp]
    have jump:f h<f (h+1):=mono (Nat.lt_succ_self h)
    dsimp only [edge];rw [Nat.succ_mul];omega
  have inner:=stamp_at mono hc K 0 (by simpa only [Nat.add_zero] using mono (Nat.lt_succ_self h))
  rw [Nat.add_zero,Nat.add_zero] at inner
  have eq:stamp f C K (f h)=F a+1:=by rw [inner,base];omega
  rw [eq,stamp_at M ac L 1 cap]
  change edge (StackClock.next f K) L (h*K+(K-1))+L+1=_
  rw [lifted_block idx,blockStop]
  have size:(K-1)*(L+1)+(L+1)=K*(L+1):=by rw [←Nat.succ_mul,show (K-1).succ=K by omega]
  omega

lemma slot_after {f:ℕ→ℕ} {C K L h d i:ℕ} (mono:StrictMono f) (M:StrictMono (StackClock.next f K))
    (hc:h<C) (dc:d<K) (ic:i<L+1) :
    let a:=h*K+d
    let t:=blockStart f K L h+d*(L+1)+i
    (i<L ∧ whereAt (StackClock.next f K) (C*K) L t=.proper a i) ∨
    (i=L ∧ whereAt (StackClock.next f K) (C*K) L t=.ordinary a 0 ∧ whereAt f C K (StackClock.next f K a)=.proper h d):=by
  intro a t
  have ac:a<C*K:=by
    have inc:=Nat.mul_le_mul_right K hc;rw [Nat.succ_mul] at inc;dsimp only [a];omega
  have eq:t=edge (StackClock.next f K) L a+i:=by rw [show edge (StackClock.next f K) L a=_ from lifted_block dc]
  by_cases inner:i<L
  · exact Or.inl ⟨inner,eq ▸ at_proper M ac inner⟩
  · have il:i=L:=by omega
    have old:=at_ordinary (K:=L) M ac 0 (by simpa only [Nat.add_zero] using M (Nat.lt_succ_self a))
    have prior:=at_proper mono hc dc
    rw [←locate f h dc] at prior
    exact Or.inr ⟨il,by simpa only [eq,il,Nat.add_zero] using old,prior⟩

lemma Data.zone {e:Env} (Z:Data e) {h:ℕ} (hc:h<e.C) (x:e.X) {t:ℕ}
    (left:blockStart e.f (2*e.L) (2*e.M) h≤t) (right:t<blockStop e.f (2*e.L) (2*e.M) h) (i:Fin 5):
    e.nine x t i.succ.succ.succ.succ=0 ∧ e.tag₉ t i.succ.succ.succ.succ=some false:=by
  let K:=2*e.L
  let L:=2*e.M
  let r:=t-blockStart e.f K L h
  have ru:r<K*(L+1):=by dsimp only [blockStop] at right;dsimp only [r,K,L];omega
  have dc:r/(L+1)<K:=(Nat.div_lt_iff_lt_mul (Nat.succ_pos L)).mpr ru
  have ic:=Nat.mod_lt r (Nat.succ_pos L)
  have site:=slot_after (L:=L) Z.order.1 Z.order.2 hc dc ic
  have eq:blockStart e.f K L h+r/(L+1)*(L+1)+r%(L+1)=t:=by
    rw [Nat.add_assoc,Nat.div_add_mod'];exact Nat.add_sub_of_le left
  rw [eq] at site
  rcases site with ⟨_,outer⟩|⟨_,outer,inner⟩
  · change whereAt e.F e.C₂ (2*(e.G x).length) t=_ at outer
    simp only [Env.nine,extended,Env.tag₉,tag,show (e.G x).length=e.M from rfl] at *
    rw [outer];exact ⟨rfl,rfl⟩
  · change whereAt e.F e.C₂ (2*e.M) t=.ordinary _ 0 at outer
    change whereAt e.f e.C (2*e.L) (e.F _)=_ at inner
    simp only [Env.nine,Env.tag₉,extended,tag,show (e.G x).length=e.M from rfl,outer,Nat.add_zero,join,Fin.cons_succ,Env.seven,Env.tag₇,
      show (e.D x).length=e.L from rfl,inner]
    exact ⟨trivial,trivial⟩

end
end LongTails.Proofs.SeparableLogisticPairExtension.Nine
