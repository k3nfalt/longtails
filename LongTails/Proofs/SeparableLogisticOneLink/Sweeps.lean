import LongTails.Proofs.SeparableLogisticNestedPair.LaunchContraction
import LongTails.Proofs.SeparableLogisticNestedPair.SweepGuards
import LongTails.Proofs.SeparableLogisticNestedPair.JointShooting

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLink
open SeparableLogisticMixedPivots (lower)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
noncomputable section

variable {K P J:ℕ}
def blockAt (δ r v:ℝ) (g:Gates K P J) (k:Fin K) (i:Fin P):Block :=
  let o:=SeparableLogisticNestedPair.blockAt δ r v g k (ExpandedClock.rank i true)
  {o with reset:=if i.val=0 then some (gateWeight δ r v g k .initial,g.mid k) else none}

def seq (δ r v:ℝ) (g:Gates K P J) (n:ℕ) : Block :=
  if h:n/P<K ∧ n%P<P then blockAt δ r v g ⟨_,h.1⟩ ⟨_,h.2⟩ else ⟨0,fun _=>0,fun _=>0,none⟩

lemma seq_at (δ r v:ℝ) (g:Gates K P J) (k:Fin K) (i:Fin P) :
    seq δ r v g (k.val*P+i.val)=blockAt δ r v g k i := by
  have pos:0<P:=(Nat.zero_le _).trans_lt i.isLt
  have div:(k.val*P+i.val)/P=k.val:=by rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt i.isLt,Nat.zero_add]
  have rem:(k.val*P+i.val)%P=i.val:=by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]
  have h:(k.val*P+i.val)/P<K ∧ (k.val*P+i.val)%P<P:=by rw [div,rem];exact ⟨k.isLt,i.isLt⟩
  rw [seq,dite_eq_left h]
  congr 1 <;> apply Fin.ext <;> assumption

lemma ok {δ r v τ t:ℝ} (S:Scale δ r v) (T:Timing δ τ P K) (g:Gates K P J) (fit:g.Fit τ t)
    (tn:0≤t) (n:ℕ) (nn:n<K*P) : BlockOK (lower δ P) t (seq δ r v g n) := by
  have pos:0<P:=by
    by_contra! h
    have z:P=0:=by omega
    simp [z] at nn
  let k:Fin K:=⟨n/P,(Nat.div_lt_iff_lt_mul pos).mpr nn⟩
  let i:Fin P:=⟨n%P,Nat.mod_lt n pos⟩
  have ix:n=k.val*P+i.val:=(Nat.div_add_mod' n P).symm
  rw [ix,seq_at]
  let s:=ExpandedClock.rank i true
  have bnd:blockNo k s<K*(2*P):=Model.block_lt k s
  have old:=blocks_good S T g fit tn (blockNo k s) bnd
  rw [at_no] at old
  refine ⟨old.tlo,old.thi,old.lo,old.hi,?_⟩
  intro u z h
  change (if i.val=0 then some (gateWeight δ r v g k .initial,g.mid k) else none)=some (u,z) at h
  split at h
  · cases h
    have w:=weightRange S T g fit.core k .initial
    exact ⟨w.1,w.2.trans (by norm_num),fit.mid k⟩
  · contradiction

def tail (δ r v q b:ℝ) (g:Gates K P J) (n:ℕ) :=
  history q b J (seq δ r v g) ⟨0,0⟩ n
lemma charts {δ r v q b τ t:ℝ} (S:Scale δ r v) (T:Timing δ τ P K) (g:Gates K P J) (fit:g.Fit τ t)
    (tn:0≤t) (ql:1/2≤q) (qu:q≤1) (bp:0<b) (mp:0<lower δ P)
    (heat:65536*t≤b*lower δ P) (depth:(1:ℝ)/2048≤(q^2)^J ∧ (q^2)^J≤1/1024) :
    (∀n≤K*P,GoodChart b (tail δ r v q b g n)) ∧
    ∀n<K*P,∀j<J,
      let a:=seq δ r v g n
      let x:=rewind q b a (tail δ r v q b g n) j
      b*lower δ P/8192≤first x (a.left j) ∧ first x (a.left j)≤5*b ∧
      b*lower δ P/8192≤second q x (a.left j) (a.right j) ∧ second q x (a.left j) (a.right j)≤5*b := by
  have co:=calendar ql qu bp mp tn heat J depth (seq δ r v g) (K*P) (ok S T g fit tn) ⟨0,0⟩ ⟨le_rfl,le_rfl,by dsimp [mass];linarith⟩
  refine ⟨co.1,?_⟩
  intro n hn j hj
  have z:=co.2 n hn j hj
  exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1⟩

lemma localTerminal {δ r v q b τ t:ℝ} (S:Scale δ r v) (T:Timing δ τ P K) (g:Gates K P J) (fit:g.Fit τ t)
    (tn:0≤t) (ql:1/2≤q) (qu:q≤1) (bp:0<b) (mp:0<lower δ P)
    (heat:65536*t≤b*lower δ P) (depth:(1:ℝ)/2048≤(q^2)^J ∧ (q^2)^J≤1/1024)
    (dp:0<δ) (warm:t≤b*δ/4) (plen:4≤(P:ℝ)*δ) (tiny:δ≤1)
    (pairCap:∀k i,(blockAt δ r v g k i).dose≤13*δ) (k:Fin K) (ii:ℕ) (lastIndex:ii≤P) (pl:4≤(ii:ℝ)*δ):
    let f:=tail δ r v q b g (k.val*P+ii)
    f.p≤8*b*δ ∧ f.m≤4*b*δ := by
  have pp:0<P:=by by_contra! h;rw [show P=0 by omega,Nat.cast_zero,zero_mul] at plen;norm_num at plen
  have ip : 0 < ii :=by
    by_contra! z
    have h : ii = 0 := by omega
    rw [h] at pl
    norm_num at pl
  have fit':2≤((ii-1:ℕ):ℝ)*δ:=by rw [Nat.cast_sub (by omega)];push_cast;linarith
  let A:=k.val*P+1
  let u:=fun i:ℕ=>Y q (tail δ r v q b g (A+i))
  have ix (i:ℕ) (h:i≤P-1): A+i≤K*P:=by
    have z:=Nat.mul_le_mul_right P (show k.val+1≤K from k.isLt)
    rw [Nat.add_mul,Nat.one_mul] at z
    dsimp [A];omega
  have charts':=(charts S T g fit tn ql qu bp mp heat depth).1
  have z0:=charts' _ (ix 0 (by omega))
  have st:u 0≤b/64:=by
    dsimp only [u,Y];have z:=mul_le_of_le_one_left z0.1 qu
    have h:=z0.2.2;dsimp only [mass] at h;linarith
  have fin:=charts' _ (ix (ii-1) (by have := lastIndex;omega))
  have norm:0≤u (ii-1):=add_nonneg fin.2.1 (mul_nonneg (by linarith only [ql]) fin.1)
  have move (i:ℕ) (h:i<P-1):u (i+1)≤u i/2+b*δ:=by
    let j:Fin P:=⟨1+i,by omega⟩
    have eq:A+i=k.val*P+j.val:=by dsimp [A,j];omega
    have src:=charts' _ (ix i h.le)
    have bd:A+i<K*P:=by have z:=ix (i+1) (by omega);omega
    have spec:=ok S T g fit tn _ bd
    rw [eq,seq_at] at spec
    have rew:tail δ r v q b g (A+(i+1))=
        rewind q b (blockAt δ r v g k j) (tail δ r v q b g (A+i)) J:=by
      rw [←Nat.add_assoc];change rewind _ _ (seq _ _ _ _ (A+i)) _ _=_; rw [eq,seq_at];rfl
    change Y q (tail _ _ _ _ _ _ (A+(i+1)))≤_/2+b*δ
    rw [rew]
    apply LaunchContraction.regular_decay (by linarith only [ql]) qu bp.le dp tn ⟨src.1,src.2.1⟩
      (mp.le.trans spec.tlo) (pairCap k j) (by simp [blockAt,j]) depth.2 spec.lo spec.hi warm
  obtain ⟨i,hi,small⟩:=LaunchContraction.small_slot bp fit' st norm (fun k hk=>move k (by have := lastIndex;omega))
  have keep (d:ℕ) (hd:i+d≤P-1):u (i+d)≤4*b*δ:=by
    induction d with
    | zero => simpa using small
    | succ d ih =>
      have a:=move (i+d) (by omega)
      rw [Nat.add_succ]
      linarith only [ih (by omega),a,mul_nonneg bp.le dp.le]
  have last:=keep (ii-1-i) (by have := lastIndex;omega)
  rw [Nat.add_sub_of_le hi.le] at last
  have eq:A+(ii-1)=k.val*P+ii:=by dsimp [A];omega
  dsimp only [u,Y] at last
  rw [eq] at last fin
  exact ⟨by nlinarith only [last,fin.2.1,mul_le_mul_of_nonneg_right ql fin.1],by linarith only [last,mul_nonneg (show 0≤q by linarith only [ql]) fin.1]⟩

lemma terminal {δ r v q b τ t:ℝ} (S:Scale δ r v) (T:Timing δ τ P K) (g:Gates K P J) (fit:g.Fit τ t)
    (tn:0≤t) (ql:1/2≤q) (qu:q≤1) (bp:0<b) (mp:0<lower δ P)
    (heat:65536*t≤b*lower δ P) (depth:(1:ℝ)/2048≤(q^2)^J ∧ (q^2)^J≤1/1024)
    (dp:0<δ) (warm:t≤b*δ/4) (plen:4≤(P:ℝ)*δ) (tiny:δ≤1)
    (pairCap:∀k i,(blockAt δ r v g k i).dose≤13*δ) (k:Fin K) :
    let f:=tail δ r v q b g ((k.val+1)*P)
    f.p≤8*b*δ ∧ f.m≤4*b*δ := by
  have bound:=localTerminal S T g fit tn ql qu bp mp heat depth dp warm plen tiny pairCap k P le_rfl plen
  simpa only [Nat.add_mul,Nat.one_mul] using bound

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLink

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkSlot
noncomputable section

lemma views {K V b h L a w p d err R H B:ℝ} {s:Scores} {l r:ℕ→ℝ} {J:ℕ}
    (kp:0<K) (ku:K<1) (bv:K*V=b) (bn:0≤b) (dn:0≤d)
    (wn:0≤w) (pos:0≤L*a)
    (bounded:∀j<J,let u:=walk (1-2*K) s l r j
      d≤first u (l j) ∧ d≤second (1-2*K) u (l j) (r j))
    (endpoint:-err≤p+oldCorrection K (-V) 0 s) :
    let q:=1-2*K
    let Bleft (seen:Bool) (z:Scores):=p+(if seen then 0 else L*a*w)+oldCorrection K (-V) 0 z
    let Bright (seen:Bool) := R+(if seen then L*w else 0)
    let helper (seen:Bool) (z:Scores) := H+(if seen then 0 else -B*w)+oldCorrection K h 0 z
    (∀j<J,∀seen:Bool,
       b*d-err≤Bleft seen (back q (walk q s l r j) (l j) (r j)) ∧
       b*d-err≤Bleft seen (beforeFirst q (walk q s l r j) (l j))) ∧
    Bright false=R ∧ Bright true=R+L*w ∧
    (∀z,helper true z-helper false z=B*w) := by
  intro q Bleft Bright helper
  have neg:K*(-V)+0≤ -b:=by nlinarith only [bv]
  have neg':K*(-V)-0≤ -b:=by nlinarith only [bv]
  have guard:=oldGuard kp ku dn bn neg neg' s l r J p bounded
  refine ⟨?_,by simp [Bright],by simp [Bright],?_⟩
  · intro j hj seen
    have g:=guard j hj
    dsimp only at g
    cases seen <;> dsimp [Bleft,q] <;>
      constructor <;> linarith only [g.1,g.2,endpoint,mul_nonneg pos wn]
  · intro z
    simp [helper]

def midMass (K b g h t:ℝ) (out target:Scores) :=
  resetMass K (b/2) g h t out target

lemma reset {K:ℝ} (kp:0<K) (ku:K<1) (b g h t l:ℝ) (out target:Scores) :
    let x:=shift (b*l) target
    let v:=midMass K b g h t out target
    let z:Scores:=⟨target.p+v.p-(1-2*K)*v.m+(g+h)*t,target.m+v.m-(1-2*K)*v.p+(g-h)*t⟩
    shift (-(b*l)) x=target ∧ z=shift b out ∧ shift (-b) z=out := by
  intro x v z
  have base:=resetReplay kp ku (b/2) g h t (2*l) out target
  have eq : z=shift (b/2) (middle K (b/2) g h t v target):=by
    dsimp [z,shift,middle];congr 1 <;> ring
  have xeq:shift (-(b*l)) x=target:=by cases target;simp [x,shift]
  have mz:=base.2.1
  change middle K (b/2) g h t v (shift (-(b/2*(2*l))) (shift (b/2*(2*l)) target))=shift (b/2) out at mz
  rw [base.1] at mz
  rw [eq,mz]
  cases out
  refine ⟨xeq,?_,?_⟩ <;> dsimp [shift] <;> congr 1 <;> ring

lemma resetRoom {K b h t τ:ℝ} (kp:0<K) (ku:K≤1/10) (bp:0<b)
    (small:100*b≤K) (hs:|h|≤b) (ht:2/5≤t ∧ t≤3/5) (tb:τ≤b)
    (out target:Scores) (op:|out.p|≤b) (om:|out.m|≤b)
    (lp:|target.p|≤τ) (lm:|target.m|≤τ) :
    let v:=midMass K b (-2*K+17*b/8) h t out target
    1/4≤v.p ∧ v.p≤3/4 ∧ 1/4≤v.m ∧ v.m≤3/4 := by
  have ao:=avg_skew op om
  have at':=avg_skew lp lm
  have de:=sub_pos.mpr (by linarith only [ku]:K<1)
  have tn:0≤t:=by linarith only [ht.1]
  have g1:0≤b*t:=mul_nonneg bp.le tn
  have g2:b*t≤b:=mul_le_of_le_one_right bp.le (by linarith only [ht.2])
  let a:=(avg out+b-(-2*K+17*b/8)*t-avg target)/(2*K)
  let d:=(skew out-h*t-skew target)/(2*(1-K))
  have az:|a-t|≤1/25:=by
    rw [abs_le]
    constructor
    · dsimp only [a]
      rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
      nlinarith only [(abs_le.mp ao.1).1,(abs_le.mp at'.1).2,tb,g2,small,bp]
    · dsimp only [a]
      rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
      nlinarith only [(abs_le.mp ao.1).2,(abs_le.mp at'.1).1,tb,g1,small,bp]
  have dh:|h*t|≤b:=by rw [abs_mul,abs_of_nonneg tn];exact (mul_le_mul_of_nonneg_right hs tn).trans g2
  have ds:|d|≤1/25:=by
    dsimp only [d]
    have pos:0<2*(1-K):=by positivity
    rw [abs_div,abs_of_pos pos,div_le_iff₀ pos]
    have t1:=abs_sub (skew out) (h*t)
    have t2:=abs_sub (skew out-h*t) (skew target)
    linarith only [t1,t2,ao.2,at'.2,tb,dh,ku,small]
  have vf:midMass K b (-2*K+17*b/8) h t out target=⟨a+d,a-d⟩:=by
    dsimp [midMass,resetMass,a,d];congr 1 <;> ring
  rw [vf]
  dsimp
  constructor
  · linarith only [(abs_le.mp az).1,(abs_le.mp ds).1,ht.1]
  constructor
  · linarith only [(abs_le.mp az).2,(abs_le.mp ds).2,ht.2]
  constructor <;> linarith only [(abs_le.mp az).1,(abs_le.mp az).2,(abs_le.mp ds).1,(abs_le.mp ds).2,ht.1,ht.2]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkSlot

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLink
open ExpandedClock (rank rankRow rankFirst)
open Shooting (ContinuousScores ContinuousModel)
open SeparableLogisticMixedPivots (Gate)
variable {K P J:ℕ}
noncomputable section

def packet (w:Model K P J) (k:Fin K) (i:Fin P):=blockAt w.δ w.r w.a w.gates k i
def after (w:Model K P J):=tail w.δ w.r w.a w.q w.b w.gates
def atInner (w:Model K P J) (k:Fin K) (i:Fin P):=
  rewind w.q w.b (packet w k i) (after w (k.val*P+i.val))
def resetDoses (w:Model K P J) (k:Fin K):=
  OneLinkSlot.midMass w.Kx w.b w.g w.h (w.coreWeight k .third) (after w (k.val*P)) (w.gates.mid k)
def weight (w:Model K P J):Pivot K P J→ℝ
  | .core k a=>w.coreWeight k a
  | .joint k plus=>if plus then (resetDoses w k).p else (resetDoses w k).m
  | .aux k s j plus=>
    let i:=rankRow s
    let e:=packet w k i
    let v:=atInner w k i j
    if plus then first v (e.left j) else second w.q v (e.left j) (e.right j)
def offset (w:Model K P J) (k:Fin K):Gate P→ℝ
  | .third=>oldCorrection w.Kx (w.g/w.Kx) w.h (w.gates.mid k)
  | .initial=> -(w.b/w.Kx)*avg (shift (w.b*w.coreWeight k .initial) (w.gates.mid k))
  | .pair i true=> -(w.b/w.Kx)*avg (atInner w k i 0)
  | .pair _ false=>0

variable {X:Type*} [TopologicalSpace X] {W:X→Model K P J}
lemma packet_cont (cw:ContinuousModel W) (k:Fin K) (i:Fin P) {out:X→Scores} (co:ContinuousScores out) (j:ℕ):
    ContinuousScores (fun x=>rewind (W x).q (W x).b (packet (W x) k i) (out x) j) :=by
  apply Shooting.walk_cont cw.q
  · apply Shooting.shift_cont (cw.b.mul (cw.core k (.pair (rankRow (rank i true)) (rankFirst (rank i true)))))
    by_cases z:i.val=0
    · simp only [packet,blockAt,z,ite_true,entered]
      exact Shooting.shift_cont (cw.b.mul (cw.core k .initial)) (cw.mid k)
    · simpa only [packet,blockAt,ite_eq_right z,entered] using co
  · exact fun j=>(Shooting.block_targets cw k (rank i true) j).1
  · exact fun j=>(Shooting.block_targets cw k (rank i true) j).2

lemma after_cont (cw:ContinuousModel W):∀n,ContinuousScores (fun x=>after (W x) n):=by
  intro n
  induction n with
  | zero=>exact ⟨continuous_const,continuous_const⟩
  | succ n ih=>
    by_cases h:n/P<K ∧ n%P<P
    · simp only [after,tail,history,seq,dite_eq_left h]
      exact packet_cont cw ⟨_,h.1⟩ ⟨_,h.2⟩ ih J
    · simp only [after,tail,history,seq,dite_eq_right h,rewind,entered]
      exact Shooting.walk_cont cw.q (Shooting.shift_cont (cw.b.mul continuous_const) ih)
        (fun _=>continuous_const) (fun _=>continuous_const) J

lemma inner_cont (cw:ContinuousModel W) (k:Fin K) (i:Fin P) (j:ℕ):
    ContinuousScores (fun x=>atInner (W x) k i j):=
  packet_cont cw k i (after_cont cw _) j

lemma reset_cont (cw:ContinuousModel W) (k:Fin K):ContinuousScores (fun x=>resetDoses (W x) k):=by
  let a:=after_cont cw (k.val*P)
  let mid:=cw.mid k
  have d0 (x:X):2*(W x).Kx≠0:=by positivity [cw.kp x]
  have d1 (x:X):2*(1-(W x).Kx)≠0:=by have := cw.ku x;positivity
  let two:Continuous (fun _:X=>(2:ℝ)):=continuous_const
  let mean:=(((((a.1.add a.2).div_const 2).add (two.mul (cw.b.div_const 2))).sub (cw.g.mul (cw.core k .third))).sub ((mid.1.add mid.2).div_const 2)).div (two.mul cw.kx) d0
  let dif:=(((((a.1.sub a.2).div_const 2).sub (cw.h.mul (cw.core k .third))).sub ((mid.1.sub mid.2).div_const 2))).div (two.mul (continuous_const.sub cw.kx)) d1
  exact ⟨mean.add dif,mean.sub dif⟩

lemma weight_cont (cw:ContinuousModel W) (p:Pivot K P J):Continuous (fun x=>weight (W x) p):=by
  cases p with
  | core k a=>exact cw.core k a
  | joint k plus=>cases plus;exact (reset_cont cw k).2;exact (reset_cont cw k).1
  | aux k s j plus=>
    let z:=inner_cont cw k (rankRow s) j
    let v:=Shooting.block_targets cw k (rank (rankRow s) true) j
    cases plus
    · exact (z.2.add (cw.q.mul (z.1.sub v.1))).sub v.2
    · exact z.1.sub v.1

lemma offset_cont (cw:ContinuousModel W) (k:Fin K) (a:Gate P):Continuous (fun x=>offset (W x) k a):=by
  have nz (x:X): (W x).Kx≠0:=(cw.kp x).ne'
  have n1 (x:X): 1-(W x).Kx≠0:=(sub_pos.mpr (cw.ku x)).ne'
  let mid:=cw.mid k
  let neg:Continuous (fun x=> -((W x).b/(W x).Kx)):=(cw.b.div cw.kx nz).neg
  cases a with
  | third=>exact ((cw.g.div cw.kx nz).mul ((mid.1.add mid.2).div_const 2)).add ((cw.h.div (continuous_const.sub cw.kx) n1).mul ((mid.1.sub mid.2).div_const 2))
  | initial=>
    let z:=Shooting.shift_cont (cw.b.mul (cw.core k .initial)) mid
    exact neg.mul ((z.1.add z.2).div_const 2)
  | pair i fst=>
    cases fst
    · exact continuous_const
    · let z:=inner_cont cw k i 0
      exact neg.mul ((z.1.add z.2).div_const 2)

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLink

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLink
open ExpandedClock (rank rankRow)
open SeparableLogisticMixedPivots (lower Gate)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticMixedStages (Timing)
variable {K P J:ℕ} {w:Model K P J} {τ t:ℝ}
noncomputable section
def regular (w:Model K P J):Model K P J:={w with g:= -2*w.Kx+25*w.b/8}

structure Window (w:Model K P J) (τ t:ℝ):Prop where
  checked : (regular w).Windows τ t
  helper : w.g= -2*w.Kx+17*w.b/8

lemma windowCharts (W:Window w τ t):
    (∀i≤K*P,GoodChart w.b (after w i)) ∧ ∀k i j,j<J→
      let a:=packet w k i
      let z:=atInner w k i j
      w.b*lower w.δ P/8192≤first z (a.left j) ∧ first z (a.left j)≤5*w.b ∧
      w.b*lower w.δ P/8192≤second w.q z (a.left j) (a.right j) ∧ second w.q z (a.left j) (a.right j)≤5*w.b:=by
  have H:=W.checked
  have ku:w.Kx≤1/10:=H.ku
  have kp:0<w.Kx:=H.kp
  have core:Scale w.δ w.r w.a:=H.scale
  have z:=charts core H.time w.gates H.fit H.tiny (show 1/2≤w.q by change 1/2≤1-2*w.Kx;linarith only [ku]) (show w.q≤1 by change 1-2*w.Kx≤1;linarith only [kp]) H.bp H.positive H.heat H.depth
  refine ⟨z.1,?_⟩
  intro k i j hj
  have bd:k.val*P+i.val<K*P:=by
    have g:=Nat.mul_le_mul_right P (show k.val+1≤K from k.isLt)
    rw [Nat.add_mul,Nat.one_mul] at g;omega
  have hit:=z.2 _ bd j hj
  simp only [seq_at] at hit
  exact hit

lemma amp (W:Window w τ t) (p:Pivot K P J):
    w.b*lower w.δ P/8192≤weight w p ∧ weight w p≤3/4 ∧
    (∀ k s j plus,p=.aux k s j plus→weight w p≤1/4):=by
  let U:=W.checked
  have core:Scale w.δ w.r w.a:=U.scale
  have fit:w.gates.Fit τ t:=U.fit
  have heat:65536*t≤w.b*lower w.δ P:=U.heat
  let m:=lower w.δ P
  have bp:0<w.b:=U.bp
  have bk:100*w.b≤w.Kx:=U.bk
  have ku:w.Kx≤1/10:=U.ku
  have mp:0<m:=U.positive
  have b1:w.b≤1:=by linarith
  have bm:w.b*m≤m:=mul_le_of_le_one_left mp.le b1
  have part:=windowCharts W
  cases p with
  | core k a=>
    have u:=weightRange core U.time w.gates fit.core k a
    change m≤_ ∧ _≤5/8 at u
    exact ⟨by change w.b*m/8192≤gateWeight w.δ w.r w.a w.gates k a;linarith only [u.1,bm,mp],
      u.2.trans (by norm_num),fun _ _ _ _ h=>by cases h⟩
  | aux k s j plus=>
    have z:=part.2 k (rankRow s) j j.isLt
    have cap:5*w.b≤1/4:=by linarith
    cases plus
    · exact ⟨z.2.2.1,z.2.2.2.trans (by linarith),fun _ _ _ _ _=>z.2.2.2.trans cap⟩
    · exact ⟨z.1,z.2.1.trans (by linarith),fun _ _ _ _ _=>z.2.1.trans cap⟩
  | joint k plus=>
    let out:=after w (k.val*P)
    let tar:=w.gates.mid k
    have ply:=part.1 _ (Nat.mul_le_mul_right P k.isLt.le)
    have op:|out.p|≤w.b:=by rw [abs_of_nonneg ply.1];have c:=ply.2.2;change out.p+out.m≤w.b/64 at c;linarith only [c,ply.2.1,bp]
    have om:|out.m|≤w.b:=by rw [abs_of_nonneg ply.2.1];have c:=ply.2.2;change out.p+out.m≤w.b/64 at c;linarith only [c,ply.1,bp]
    have a:=Model.third_weight U k
    have u:=(weightRange core U.time w.gates fit.core k .third).1
    change m≤w.coreWeight k .third at u
    have m1:m≤1:=u.trans (a.2.trans (by norm_num))
    have bb:=mul_le_of_le_one_right bp.le m1
    have tb:t≤w.b:=by linarith only [bb,show 65536*t≤w.b*m from heat,bp]
    have z:=OneLinkSlot.resetRoom U.kp ku bp U.bk U.hb a tb out tar op om (U.fit.mid k).1 (U.fit.mid k).2
    have small:w.b*m/8192≤1/4:=by linarith only [bb,b1]
    cases plus <;> dsimp only [weight,resetDoses,ite_true,Bool.false_eq_true,ite_false] <;> rw [W.helper]
    · exact ⟨small.trans z.2.2.1,z.2.2.2,fun _ _ _ _ h=>by cases h⟩
    · exact ⟨small.trans z.1,z.2.1,fun _ _ _ _ h=>by cases h⟩

lemma correction (W:Window w τ t) (k:Fin K) (a:Gate P):
    |offset w k a|≤max (6*(w.b/w.Kx)*w.b) (3*t) :=by
  have U:=W.checked
  have bp:0<w.b:=U.bp
  have kp:0<w.Kx:=U.kp
  have ku:w.Kx≤1/10:=U.ku
  have bk:100*w.b≤w.Kx:=U.bk
  have vp:0≤w.b/w.Kx:=div_nonneg bp.le kp.le
  have tn:0≤t:=U.tiny
  have core:Scale w.δ w.r w.a:=U.scale
  have fit:w.gates.Fit τ t:=U.fit
  have heat:65536*t≤w.b*lower w.δ P:=U.heat
  let m:=lower w.δ P
  have r:=(weightRange core U.time w.gates fit.core k .initial)
  have hi:w.coreWeight k .initial≤1:=r.2.trans (by norm_num)
  have wp:0≤w.coreWeight k .initial:=U.positive.le.trans r.1
  have tlim:t≤w.b:=by
    have p:=mul_le_of_le_one_right bp.le (r.1.trans hi)
    linarith only [p,heat,tn,bp]
  have mid:=avg_skew (fit.mid k).1 (fit.mid k).2
  cases a with
  | third=>
    apply le_trans _ (le_max_right ..)
    have bnd:|w.g/w.Kx|≤2:=by rw [W.helper,abs_div,abs_of_pos kp,div_le_iff₀ kp,abs_le];constructor <;> linarith
    have dn:0<1-w.Kx:=by linarith only [ku]
    have hlim:|w.h|≤w.b:=U.hb
    have small:|w.h/(1-w.Kx)|≤1:=by rw [abs_div,abs_of_pos dn,div_le_iff₀ dn];linarith only [hlim,bk,ku]
    change |_*avg _+_*skew _|≤_
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul bnd mid.1 (abs_nonneg _) (by norm_num),mul_le_mul small mid.2 (abs_nonneg _) zero_le_one]
  | initial=>
    apply le_trans _ (le_max_left ..)
    change |-(w.b/w.Kx)*avg (shift _ _)|≤_
    rw [abs_mul,abs_neg,abs_of_nonneg vp]
    have gap:avg (shift (w.b*w.coreWeight k .initial) (w.gates.mid k))=avg (w.gates.mid k)+w.b*w.coreWeight k .initial:=by dsimp [shift,avg];ring
    rw [gap]
    have r0:=mul_nonneg bp.le wp
    have r1:=mul_le_of_le_one_right bp.le hi
    have bd:|avg (w.gates.mid k)+w.b*w.coreWeight k .initial|≤6*w.b:=by
      apply (abs_add_le ..).trans;rw [abs_of_nonneg r0];linarith only [mid.1,tlim,bp,r1]
    nlinarith only [mul_le_mul_of_nonneg_left bd vp]
  | pair i first=>
    cases first
    · exact le_trans (by simpa [offset] using tn : |offset w k (.pair i false)|≤3*t) (le_max_right ..)
    · apply le_trans _ (le_max_left ..)
      have cap:=windowCharts W
      let B:=packet w k i
      let z:=after w (k.val*P+i.val)
      have ix:k.val*P+i.val<K*P:=by have v:=Nat.mul_le_mul_right P (show k.val+1≤K from k.isLt);rw [Nat.add_mul,Nat.one_mul] at v;omega
      have s:=ok core U.time w.gates fit U.tiny _ ix
      rw [seq_at] at s
      let u:=entryBounds bp U.positive U.heat s (cap.1 _ ix.le)
      have m:=u.2.2
      change mass (entered w.b B z)≤3*w.b at m
      have am:0≤avg (entered w.b B z):=div_nonneg (add_nonneg u.1 u.2.1) (by norm_num)
      have av:avg (shift (w.b*B.dose) (entered w.b B z))=avg (entered w.b B z)+w.b*B.dose:=by dsimp [avg,shift];ring
      change |-(w.b/w.Kx)*avg (shift (w.b*B.dose) (entered w.b B z))|≤_
      have lo:0≤B.dose:=U.positive.le.trans s.tlo
      rw [abs_mul,abs_neg,abs_of_nonneg vp,av,abs_of_nonneg (add_nonneg am (mul_nonneg bp.le lo))]
      have h:w.b*B.dose≤w.b:=mul_le_of_le_one_right bp.le s.thi
      change (entered w.b B z).p+(entered w.b B z).m≤3*w.b at m

      nlinarith only [mul_le_mul_of_nonneg_left (show avg (entered w.b B z)+w.b*B.dose≤6*w.b by dsimp [avg];linarith only [m,h,bp]) vp]

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLink
