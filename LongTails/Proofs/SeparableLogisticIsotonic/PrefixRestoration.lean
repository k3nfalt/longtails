import LongTails.Proofs.SeparableLogisticIsotonic.IsotonicPrefix
import LongTails.Proofs.SeparableLogisticIsotonic.SuffixCredit
import LongTails.Proofs.SeparableLogisticIsotonic.FundedInterval

namespace LogisticRenewal.PilotFrontier
open Weighted Motif
open scoped RealInnerProductSpace
noncomputable section

lemma rentCap (R:Recipe) (valid:R.Valid) (mp:0<R.mass) (fn:0≤R.fee):R.mass≤R.fee*R.height:=by
  obtain ⟨M⟩:=R.realize valid le_rfl
  let :=M.ng;let :=M.ip
  have s:=real_inner_mul_inner_self_le M.A.u (M.A.pos M.A.last)
  have e:=M.dominates M.A.last
  rw [M.mass,M.price,M.energy] at s
  change _≤R.height*_ at e
  rw [M.energy,M.mass] at e
  apply le_of_mul_le_mul_right (a:=R.mass) _ mp
  nlinarith only [s,mul_le_mul_of_nonneg_left e fn]

lemma cheapAppend (A:Block) (T:Recipe) (tv:T.Valid) (mn:0<T.mass)
    (height:T.height≤A.tree.height) (fn:1≤T.fee):
    let U:=Recipe.join A.tree T
    U.Valid ∧ U.fee=max A.tree.fee (A.rent+T.fee) ∧ U.height=A.tree.height:=by
  intro U
  have fp:0≤T.fee:=zero_le_one.trans fn
  have h:=rentCap T tv mn fp
  have forced:T.mass/A.tree.height≤T.fee:=(div_le_iff₀ A.height_pos).mpr (h.trans (mul_le_mul_of_nonneg_left height fp))
  have ident:A.tree.height*A.tree.mass=A.tree.energy:=by rw [A.attained,div_mul_cancel₀ _ A.mass_pos.ne']
  refine ⟨⟨A.valid,tv,A.mass_pos,A.energy_pos,A.attained⟩,?_,?_⟩
  · change max A.tree.fee (A.rent+max 1 (max T.fee (T.mass/A.tree.height)))=_
    rw [max_eq_left forced,max_eq_right fn]
  · change max A.tree.height ((A.tree.energy+T.height*T.mass)/(A.tree.mass+T.mass))=_
    apply max_eq_left
    apply (div_le_iff₀ (add_pos A.mass_pos mn)).mpr
    nlinarith only [ident,mul_le_mul_of_nonneg_right height mn.le]

def joinBehind : List Block→Recipe→Recipe
  | [],T=>T
  | A::L,T=>joinBehind L (.join A.tree T)

def blockMass (L:List Block):ℝ:=(L.map fun B=> B.tree.mass).sum
def blockEnergy (L:List Block):ℝ:=(L.map fun B=> B.tree.energy).sum

lemma unfoldBehind (L:List Block) (T:Recipe):
    (joinBehind L T).word=word L++T.word ∧ (joinBehind L T).mass=blockMass L+T.mass ∧
    (joinBehind L T).energy=blockEnergy L+T.energy:=by
  induction L generalizing T with
  | nil=>simp [joinBehind,word,blockMass,blockEnergy]
  | cons A L ih=>
    obtain ⟨w,m,e⟩:=ih (.join A.tree T)
    exact ⟨by simpa only [joinBehind,word,Recipe.word,List.append_assoc] using w,
      by simpa only [joinBehind,blockMass,List.map_cons,List.sum_cons,Recipe.mass,add_assoc,add_left_comm,add_comm] using m,
      by simpa only [joinBehind,blockEnergy,List.map_cons,List.sum_cons,Recipe.energy,add_assoc,add_left_comm,add_comm] using e⟩

lemma stack (L:List Block) (T:Recipe) (ok:T.Valid) (mp:0<T.mass) (one:1≤T.fee)
    (ord:ordered L) (after:∀B∈L,T.height≤B.tree.height)
    {Q H:ℝ} (cap:T.height≤H) (high:∀B∈L,B.tree.height≤H)
    (source:funded L Q) (bill:rent L+T.fee≤Q):
    (joinBehind L T).Valid ∧ (joinBehind L T).fee≤Q ∧ (joinBehind L T).height≤H:=by
  induction L generalizing T with
  | nil=>exact ⟨ok,by simpa [rent,joinBehind] using bill,cap⟩
  | cons A L ih=>
    obtain ⟨good,balance,same⟩:=cheapAppend A T ok mp (after A (by simp)) one
    have ofee:1≤(Recipe.join A.tree T).fee:=balance ▸ A.one.trans (le_max_left ..)
    have capital:rent L+(Recipe.join A.tree T).fee≤Q:=by
      rw [balance,add_max,max_le_iff]
      exact ⟨source.2,by change (rent L+A.rent)+T.fee≤Q at bill;linarith only [bill]⟩
    exact ih _ good (add_pos A.mass_pos mp) ofee ord.1 (fun B h=>same ▸ ord.2 B h)
      (same ▸ high A (by simp)) (fun B h=>high B (List.mem_cons_of_mem _ h)) source.1 capital

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.PilotFrontier
open Weighted Motif
noncomputable section

lemma Span.totals {p e :ℕ→ℝ} {s n:ℕ} {L:List Block} (t:Span p e s L n):
    blockMass L=roll p s n ∧ blockEnergy L=roll e s n:=by
  induction t with
  | empty=>simp [blockMass,blockEnergy,roll]
  | add before seg ih=>
    constructor
    · simp only [blockMass,List.map_cons,List.sum_cons,roll_add,←seg.mass,←ih.1,add_comm]
    · simp only [blockEnergy,List.map_cons,List.sum_cons,roll_add,←seg.energy,←ih.2,add_comm]

lemma Span.upper {p e:ℕ→ℝ} (pp:∀i,0<p i) {s n:ℕ} {L:List Block} (t:Span p e s L n)
    (o:ordered L) {H:ℝ} (limit:∀j≤n,roll e s j≤H*roll p s j):
    ∀B∈L,B.tree.height≤H:=by
  induction t with
  | empty=>simp
  | @add L m k A before seg ih=>
    have earlier:=ih o.1 (fun j hj=>limit j (by omega))
    have endh:A.tree.height≤H:=by
      cases zz:L with
      | nil=>
        have m0:m=0:=by
          have zspan:=zz ▸ before
          obtain ⟨h,_⟩:=zspan.totals
          by_contra! nz;have pos:=roll_pos p pp s (Nat.pos_of_ne_zero nz);simp [blockMass] at h;linarith
        subst m
        rw [A.attained,div_le_iff₀ A.mass_pos,seg.mass,seg.energy,Nat.add_zero]
        exact limit k (by omega)
      | cons B T=>
        have member:B∈L:=zz ▸ List.mem_cons_self
        exact (o.2 B member).trans (earlier _ member)
    intro B h
    rcases List.mem_cons.mp h with rfl|hb
    · exact endh
    · exact earlier _ hb

lemma precursor {p e:ℕ→ℝ} (pp:∀i,0<p i) {s n:ℕ} {L:List Block} {Q H:ℝ}
    (nt:0<n) (t:Span p e s L n) (ord:ordered L) (f:funded L Q)
    (limit:∀j≤n,roll e s j≤H*roll p s j):
    ∃R:Recipe,R.Valid ∧ R.word=word L ∧ R.mass=roll p s n ∧ R.energy=roll e s n ∧ R.fee≤Q ∧ R.height≤H:=by
  obtain ⟨mass,energy⟩:=t.totals
  have high:=t.upper pp ord limit
  cases L with
  | nil=>simp [blockMass] at mass;linarith only [mass,roll_pos p pp s nt]
  | cons A L=>
    obtain ⟨ok,paid,cap⟩:=stack L A.tree A.valid A.mass_pos A.one ord.1 ord.2 (high A (by simp))
      (fun B h=>high B (List.mem_cons_of_mem _ h)) f.1 f.2
    obtain ⟨wc,mc,ec⟩:=unfoldBehind L A.tree
    refine ⟨_,ok,wc,?_,?_,paid,cap⟩
    · rw [mc,←mass];simp [blockMass,add_comm]
    · rw [ec,←energy];simp [blockEnergy,add_comm]

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.Seal
open Motif Weighted PilotFrontier
noncomputable section

structure PrefixSolution (len steps:ℕ) (S E H price base K head last mult:ℝ) where
  R:Recipe
  valid:R.Valid
  mass:R.mass=S
  energy:R.energy≤E
  height:R.height≤H
  bill:R.fee≤price
  size:len≤R.word.length ∧ R.word.length≤len*steps
  raw:∀x∈R.word,base≤x.1 ∧ 0<x.2 ∧ x.2≤1
  edge:Edges R.word K head (last/mult) (mult*last)

structure Restored (n cap:ℕ) (S E H price base K head last mult:ℝ) where
  B:Block
  mass:B.tree.mass=S
  energy:B.tree.energy=E
  height:B.tree.height=H
  bill:B.tree.fee≤price
  size:n≤B.tree.word.length ∧ B.tree.word.length≤cap
  raw:∀x∈B.tree.word,base≤x.1 ∧ 0<x.2 ∧ x.2≤1
  edge:Edges B.tree.word K head (last/mult) (mult*last)

lemma rails {s b d base lo:ℝ} (w:List (ℝ×ℝ))
    (bn:0≤base) (sl:1/20≤s) (b0:lo≤b) (l:lo≤base/20) (d0:0<d) (d1:d≤1)
    (raw:∀x∈w,base≤x.1 ∧ 0<x.2 ∧ x.2≤1):
    ∀x∈w.map (fun v=>(s*v.1,v.2))++[(b,d)],lo≤x.1 ∧ 0<x.2 ∧ x.2≤1:=by
  intro x hx
  rcases List.mem_append.mp hx with head|tail
  · obtain ⟨v,inw,rfl⟩:=List.mem_map.mp head
    refine ⟨?_,(raw v inw).2⟩
    nlinarith only [l,mul_le_mul sl (raw v inw).1 bn (by linarith only [sl]:0≤s)]
  · simp only [List.mem_singleton] at tail;exact tail ▸ ⟨b0,d0,d1⟩

lemma spliceEdges {K K' s lo hi b d head upper lower:ℝ} {w:List (ℝ×ℝ)}
    (kn:0≤K') (kk:K≤K') (sl:1/20≤s) (su:s≤1) (ls:0≤lo)
    (hn:0≤head) (pos:∀x∈w,0≤x.1) (before:Edges w K head lo hi)
    (ready:20*b≤K'*lo) (b0:lower≤b) (b1:b≤upper):
    Edges (w.map (fun v=>(s*v.1,v.2))++[(b,d)]) K' head lower upper:=by
  have sn:0≤s:=by linarith only [sl]
  have old:=scaled_edges sn before
  have non:∀x∈w.map (fun v=>(s*v.1,v.2)),0≤x.1:=by
    intro x hx;obtain ⟨v,inw,rfl⟩:=List.mem_map.mp hx;exact mul_nonneg sn (pos _ inw)
  have fit:b≤K'*(s*lo):=by nlinarith only [ready,mul_le_mul_of_nonneg_right sl (mul_nonneg kn ls)]
  have done:=last_edges (d:=d) kn kk non (mul_le_of_le_one_left hn su) fit old
  exact ⟨done.chain,done.first,⟨(b,d),by simp,b0,b1⟩⟩

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open Motif Weighted PilotFrontier
noncomputable section

lemma spreadStep {n steps:ℕ} {S E budget base K J head last M C lo:ℝ}
    (sp:0<S) (ep:0<E) (threshold:10*E≤9*S^2)
    (bn:0≤base) (hr:0≤head) (lp:0<last) (mp:1≤M) (cn:0≤C)
    (fit:S≤(C+2)*last) (closing:last≤2*(C+2)*(E/S))
    (floor:lo≤E/S) (grain:lo≤base/20) (src:PrefixSolution n steps S E (E/S) budget base K head last M)
    (jump:20*(C+2)*M≤J) (old:K≤J):
    Nonempty (Restored n (n*steps+1) S E (E/S) (budget+1) lo J head last (2*(C+2))):=by
  have sm:=src.mass
  obtain ⟨B,s,b,sl,su,rent,sq,w,m,e,h,p⟩:=spread src.R (by rwa [sm]) ep (enon _)
    src.energy (by rwa [sm]) src.valid (fnon _) (by rw [sm];exact src.height)
  rw [sm] at rent m h
  have es:E≤S^2:=by linarith only [threshold,sq_nonneg S]
  have bs:b≤S:=le_of_sq_le_sq (sq.trans es) sp.le
  have cp:0<2*(C+2):=by linarith only [cn]
  have m0:=zero_lt_one.trans_le mp
  have pn:0≤J:=by nlinarith only [jump,mul_nonneg cn m0.le,mp]
  have u:20*b≤J*(last/M):=by
    apply le_of_mul_le_mul_right (a:=M) _ m0
    rw [mul_assoc J,div_mul_cancel₀ _ m0.ne']
    nlinarith only [mul_le_mul_of_nonneg_right jump lp.le,mul_le_mul_of_nonneg_right (bs.trans fit) m0.le]
  have len:B.tree.word.length=src.R.word.length+1:=by rw [w];simp
  refine ⟨⟨B,m,e,h,by linarith only [p,src.bill],?_,?_,?_⟩⟩
  · rw [len];exact ⟨src.size.1.trans (Nat.le_succ _),Nat.succ_le_succ src.size.2⟩
  · rw [w];exact rails _ bn sl (floor.trans rent) grain zero_lt_one le_rfl src.raw
  · rw [w];apply spliceEdges pn old sl su (div_nonneg lp.le m0.le) hr (fun x hx=>bn.trans (src.raw x hx).1) src.edge u
    · rw [div_le_iff₀ cp];nlinarith only [closing,mul_le_mul_of_nonneg_right rent cp.le]
    · nlinarith only [bs,fit,mul_nonneg cn lp.le,lp]

lemma dominantStep {n steps:ℕ} {S E a d H price base K J head last M C lo:ℝ}
    (sp:0<S) (a0:0<a) (heavy:9*S≤a) (eu:E≤S^2) (Hval:H=(E+(a*d)^2)/(S+a))
    (dp:0<d) (du:d≤1) (norm:(1:ℝ)/2≤d^2)
    (bn:0≤base) (hr:0≤head) (lp:0<last) (mp:1≤M) (cn:0≤C)
    (floor:lo≤a) (grain:lo≤base/20) (src:PrefixSolution n steps S E H price base K head last M)
    (jump:40*a*M≤J*last) (jn:0≤J) (old:K≤J):
    Nonempty (Restored (n+1) (n*steps+1) (S+a) (E+(a*d)^2) H (price+2) lo J head a (2*(C+2))):=by
  have sm:=src.mass
  obtain ⟨B,s,b,sl,su,bn0,bu,w,m,ea,h,p⟩:=dominant src.R (by rwa [sm])
    (by rw [sm];linarith only [heavy,sp]:2*src.R.mass≤a) dp du norm (enon _) src.energy
    (by rwa [sm]) src.valid (fnon _) (by rw [sm,←Hval];exact src.height)
  rw [sm] at bu m h
  have mt:=zero_lt_one.trans_le mp
  have u:20*(a+b)≤J*(last/M):=by
    apply le_of_mul_le_mul_right (a:=M) _ mt;rw [mul_assoc J,div_mul_cancel₀ _ mt.ne']
    have bl:b≤a:=by linarith only [bu,sp,heavy]
    nlinarith only [jump,mul_le_mul_of_nonneg_right bl mt.le]
  have len:B.tree.word.length=src.R.word.length+1:=by rw [w];simp
  have ss:1/20≤s:=by linarith only [sl]
  have pos:0<2*(C+2):=by linarith only [cn]
  refine ⟨⟨B,m,ea,h.trans Hval.symm,p.trans (add_le_add_left src.bill 2),?_,?_,?_⟩⟩
  · rw [len];exact ⟨Nat.succ_le_succ src.size.1,Nat.succ_le_succ src.size.2⟩
  · rw [w];apply rails _ bn ss _ grain dp du src.raw;linarith only [floor,bn0]
  · rw [w];apply spliceEdges jn old ss su (div_nonneg lp.le mt.le) hr (fun x hx=>bn.trans (src.raw x hx).1) src.edge u
    · rw [div_le_iff₀ pos];nlinarith only [mul_nonneg cn a0.le,mul_nonneg cn bn0,bn0,a0]
    · nlinarith only [mul_nonneg cn a0.le,heavy,bu,sp]

end
end LogisticRenewal.Seal

namespace LogisticRenewal.Seal
open Motif Weighted PilotFrontier
noncomputable section

lemma rebound (p d:ℕ→ℝ) (m steps:ℕ) {C price base lo K J M R:ℝ}
    (cn:0≤C) (pp:∀i,0<p i) (dp:∀i,0<d i ∧ d i≤1 ∧ 1/2≤(d i)^2)
    (src:tests p (pulseEnergy p d) 0 (m+2) C)
    (ceil:∀j≤m+2,roll (pulseEnergy p d) 0 j≤height p (pulseEnergy p d) 0 (m+2)*roll p 0 j)
    (old:K≤J) (bn:0≤base) (grain:lo≤base/20) (mp:1≤M)
    (floor:lo≤height p (pulseEnergy p d) 0 (m+2)) (dose:lo≤p (m+1))
    (rise:p (m+1)≤R*p m) (jump:20*(C+2)*M≤J) (jump':40*R*M≤J)
    (solution:∀j,0<j→j≤m+2→Nonempty (PrefixSolution j steps (roll p 0 j)
      (roll (pulseEnergy p d) 0 j) (height p (pulseEnergy p d) 0 (m+2)) price base K (p 0) (p (j-1)) M)):
    Nonempty (Restored (m+2) ((m+2)*steps+1) (roll p 0 (m+2)) (roll (pulseEnergy p d) 0 (m+2))
      (height p (pulseEnergy p d) 0 (m+2)) (price+2) lo J (p 0) (p (m+1)) (2*(C+2))):=by
  let e:=pulseEnergy p d
  let S:=roll p 0 (m+2)
  let E:=roll e 0 (m+2)
  let H:=E/S
  have sp:0<S:=roll_pos p pp 0 (by omega)
  have ep:0<E:=roll_pos e (fun i=>sq_pos_of_pos (mul_pos (pp i) (dp i).1)) 0 (by omega)
  have upper (i):e i≤(p i)^2:=by
    dsimp [e,pulseEnergy];rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (dp i).1.le (dp i).2.1)
  have cap:=sourceLast p d (by omega:0<m+2) cn pp upper (fun i=>(dp i).2.2) src ceil
  have cost:0≤J:=by nlinarith only [jump,mul_nonneg cn (zero_le_one.trans mp),mp]
  by_cases spread:10*E≤9*S^2
  · obtain ⟨Y⟩:=solution (m+2) (by omega) le_rfl
    obtain ⟨B⟩:=spreadStep sp ep spread bn (pp 0).le (pp (m+1)) mp cn cap.1 cap.2 floor grain Y jump old
    exact ⟨⟨B.B,B.mass,B.energy,B.height,by linarith only [B.bill],B.size,B.raw,B.edge⟩⟩
  · have h := final_pulse p e pp upper 0 (m+1) (ceil (m+1) (by omega)) (div_mul_cancel₀ E sp.ne').symm (le_of_not_ge spread)
    obtain ⟨Y⟩:=solution (m+1) (by omega) (by omega)
    have plus (f:ℕ→ℝ):roll f 0 (m+2)=roll f 0 (m+1)+f (m+1):=by simp [roll,Finset.sum_range_succ]
    have fit:40*p (m+1)*M≤J*p m:=by
      nlinarith only [mul_le_mul_of_nonneg_right rise (zero_le_one.trans mp),mul_le_mul_of_nonneg_right jump' (pp m).le]
    have hEq:H=(roll e 0 (m+1)+(p (m+1)*d (m+1))^2)/(roll p 0 (m+1)+p (m+1)):=by
      dsimp only [H,E,S];rw [plus e,plus p];rfl
    obtain ⟨B⟩:=dominantStep (roll_pos p pp 0 (by omega:0<m+1)) (pp (m+1)) (by simpa only [Nat.zero_add] using h.1) h.2 hEq (dp _).1 (dp _).2.1 (dp _).2.2 bn
      (pp 0).le (pp m) mp cn dose grain Y fit cost old
    refine ⟨⟨B.B, B.mass.trans (plus p).symm,B.energy.trans (plus e).symm,B.height,B.bill,?_,B.raw,B.edge⟩⟩
    exact ⟨B.size.1,B.size.2.trans (by gcongr;omega)⟩

end
end LogisticRenewal.Seal
