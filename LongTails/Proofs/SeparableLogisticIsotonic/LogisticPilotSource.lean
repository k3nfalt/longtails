import LongTails.Proofs.SeparableLogisticIsotonic.IntervalInduction
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodCoordinates
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarAtom
import LongTails.Proofs.SeparableLogisticIsotonic.LadderRestoration
import LongTails.Proofs.SeparableLogisticIsotonic.LadderCertificates
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPrice
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch

namespace LogisticRenewal.PilotLedger
open Motif PilotFrontier Weighted
noncomputable section

lemma unitPrice {f : ℕ → ℝ} {n : ℕ} {v d C : ℝ} (vp : 0<v) (dp : 0<d)
    (b : tests f (fun i => (f i)^2) 0 n C) :
    tests (fun i => v*f i) (pulseEnergy (fun i => v*f i) (fun _ => d)) 0 n (C/d^2) := by
  intro j hj t tp tm
  have dn := sq_pos_of_pos dp
  have up := mul_pos vp dn
  have h := b j hj (fun i => (v*d^2)*t i) (fun i => mul_pos up (tp i))
    (fun i k hik => mul_le_mul_of_nonneg_left (tm hik) up.le)
  apply (le_div_iff₀ dn).mpr
  rw [Finset.sum_mul]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold value pulseEnergy
  ring

lemma majorityLine {p : ℕ → ℝ} (pp : ∀ i, 0 < p i) {N : ℕ} {d : ℝ} (maj : 2*roll p 0 N ≤ p N) :
    Ceiling p (pulseEnergy p (fun _ => d)) 0 (N+1) (height p (pulseEnergy p (fun _ => d)) 0 (N+1)) := by
  let e := pulseEnergy p (fun _ => d)
  let S := roll p 0 N
  let H := d^2*S
  have line (j : ℕ) (h : j≤N) : roll e 0 j ≤ H*roll p 0 j := by
    dsimp only [H,roll]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have is : p (0+i) ≤ S := Finset.single_le_sum (f:=fun i => p (0+i))
      (fun _ _ => (pp _).le) (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h))
    change (p (0+i)*d)^2 ≤ d^2*S*p (0+i)
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right is (pp (0+i)).le) (sq_nonneg d)]
  have sn : 0 ≤ S := Finset.sum_nonneg fun _ _ => (pp _).le
  have strong : H ≤ height p e 0 (N+1) := by
    rw [height,le_div_iff₀ (roll_pos p pp 0 (Nat.zero_lt_succ _))]
    have m : roll p 0 (N+1)=S+p N := by simpa [S,roll] using Finset.sum_range_succ (f:=fun i => p i) N
    have v : roll e 0 (N+1)=roll e 0 N+(p N*d)^2 := by simpa [roll,e,pulseEnergy] using Finset.sum_range_succ (f:=fun i => (p i*d)^2) N
    rw [m,v]
    have en : 0≤roll e 0 N := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change 2*S ≤ p N at maj
    have enough : S*(S+p N) ≤ (p N)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right maj sn,mul_le_mul_of_nonneg_right maj (pp N).le, mul_nonneg sn (pp N).le]
    dsimp only [H]
    nlinarith only [mul_le_mul_of_nonneg_right enough (sq_nonneg d),en]
  intro j hj
  by_cases old : j ≤ N
  · exact (line j old).trans (mul_le_mul_of_nonneg_right strong (Finset.sum_nonneg fun _ _ => (pp _).le))
  · rw [show j=N+1 by omega,height,div_mul_cancel₀ _ (roll_pos p pp 0 (Nat.zero_lt_succ _)).ne']


end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.Motif.FiniteBank
noncomputable section
open LogisticRenewal.Period
open scoped RealInnerProductSpace
variable {p d:ℕ→ℝ} {n:ℕ} {C:ℝ}

def unitLift (X:FiniteBank p d 0 n C) (rad:∀i<n,(d i)^2≤1) (pn:∀i<n,0≤p i):
    FiniteBank p (fun _=>1) 0 n C:=by
  let v (i:Fin n):=Real.sqrt (1-(d i)^2)
  let dose (i:Fin n):=p i*v i
  let tag (t:ℕ):Space n:=if h:t<n then EuclideanSpace.single (⟨t,h⟩:Fin n) (v ⟨t,h⟩) else 0
  let f (t:ℕ):Space n:=full dose 1 t
  let :=X.ng;let :=X.ip
  refine ⟨WithLp 2 (X.E×Space n),fun i=>combine (X.r i) (tag i),fun t=>combine (X.pos t) (f t),combine X.u 0,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [f];rw [X.origin,private_zero];rfl
  · simp only [dot,inner_zero_right,add_zero,X.cost]
  · intro i hi;simp only [dot,inner_zero_left,add_zero,X.separates i hi]
  · intro i hi
    dsimp only [tag];rw [dite_eq_left hi,dot,X.exact_radius i hi]
    rw [EuclideanSpace.inner_single_left]
    simp [v,Real.sq_sqrt (sub_nonneg.mpr (rad i hi)),←sq]
  · intro i hi
    dsimp only [tag,f,full]
    rw [dite_eq_left hi,dot,X.contact i hi,single_read]
    simp
  · intro i hi t ht
    dsimp only [tag,f,full]
    rw [dite_eq_left hi,dot,single_read]
    apply add_nonneg (X.supports i hi t ht)
    split
    · dsimp only [dose,v];positivity [pn i hi]
    · simp
  · intro i hi
    change combine (X.pos (i+1)) (full dose 1 (i+1))=_
    have step:=private_next dose 1 (⟨i,hi⟩:Fin n)
    have id:dose ⟨i,hi⟩ • EuclideanSpace.single (⟨i,hi⟩:Fin n) 1=p i • tag i:=by
      dsimp only [tag,dose];rw [dite_eq_left hi]
      ext j
      by_cases eq:j=(⟨i,hi⟩:Fin n) <;> simp [PiLp.smul_apply,eq]
    rw [id] at step
    rw [X.evolves i hi,step,Nat.zero_add]
    rfl

end
end LogisticRenewal.Motif.FiniteBank

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep CalendarSource
open LogisticRenewal.Thermal LogisticRenewal.Motif LogisticRenewal.Motif.Ladder LogisticRenewal.Weighted LogisticRenewal.Seal
attribute [local instance] Piece.ng Piece.ip Piece.fd

def capped (p:ℕ→ℝ) (N:ℕ) (a:ℝ) (i:ℕ):ℝ:=if i<N then p i else a

lemma deliver {A C Q K r F price massCap k:ℝ} {J N:ℕ} (a1:1≤A) (c0:0≤C)
    (qq:16≤Q) (lo:A≤F) (top:F≤massCap*A) (kp:1≤k) (np:0<N)
    (len:envelope A C≤N) (size:N+1≤(envelope A C+2)*(J+1))
    (p d:ℕ→ℝ) (rad:∀i<N,0<d i ∧ d i≤1) (raw:∀i<N,1/2≤k*p i)
    (rise:∀i,i+1<N→p (i+1)≤2*Q*p i) (endp:3*F≤2*Q*p (N-1))
    (mass:∑i∈Finset.range N,p i=F)
    (R:Recipe) (valid:R.Valid) (chron:R.word=word p d 0 N) (fee:R.fee+1≤price)
    (r64:64≤r) (k64:64≤K) (count:r^2*((C+2)*(J+1:ℝ))≤K)
    (heat:r^3*(1+Q)≤K) (large:8*(k*massCap)≤K) (axis:4*price≤K):
    ∃B:Piece A C K r,‖B.trace.axis‖^2=price/(1-8/r)^2:=by
  have kp0:=zero_lt_one.trans_le kp
  have fp:=zero_lt_one.trans_le (a1.trans lo)
  let f:=capped (fun i=>k*p i) N (3*(k*F))
  let g:=capped d N 1
  let T:=Recipe.mark (3*(k*F)) 1 (LogisticRenewal.Seal.scale k R)
  have ok:T.Valid:=⟨by positivity,by norm_num,sv kp0 R valid⟩
  have paid:T.fee≤price:=by simpa only [T,Recipe.fee,sf kp0,div_one,one_pow] using fee
  have fw i (hi:i<N):f i=k*p i:=ite_eq_left hi
  have gw i (hi:i<N):g i=d i:=ite_eq_left hi
  have fx i (hi:N ≤ i):f i=3*(k*F):=ite_eq_right (by omega)
  have gx i (hi:N ≤ i):g i=1:=ite_eq_right (by omega)
  have w:T.word=word f g 0 (N+1):=by
    rw [word_add,Recipe.word,sw,chron]
    congr 1
    · apply List.ext_getElem
      · simp [LogisticRenewal.Motif.word]
      · intro i l h;simp only [LogisticRenewal.Motif.word,List.getElem_map,List.getElem_ofFn,Nat.zero_add]
        have ii:i<N:=by simpa only [LogisticRenewal.Motif.word,List.length_ofFn] using h
        rw [fw i ii,gw i ii]
    · simp [LogisticRenewal.Motif.word,List.ofFn_succ,fx N le_rfl,gx N le_rfl]
  have high i:f i≤3*(k*F):=by
    by_cases ii:i<N
    · rw [fw i ii]
      have nn j (ji:j<N):0≤p j:=by
        apply le_of_mul_le_mul_left (a:=k) _ kp0;rw [mul_zero];linarith only [raw j ji]
      have b:=Finset.single_le_sum (s:=Finset.range N) (f:=p) (fun j hj=>nn _ (Finset.mem_range.mp hj)) (Finset.mem_range.mpr ii)
      rw [mass] at b;nlinarith only [mul_le_mul_of_nonneg_left b kp0.le,mul_pos kp0 fp]
    · exact (fx i (by omega)).le
  have low i:1/2≤f i:=by
    by_cases ii:i<N
    · rw [fw i ii];exact raw i ii
    · rw [fx i (by omega)];nlinarith only [mul_le_mul_of_nonneg_left (a1.trans lo) kp0.le,kp]
  have sum:∑i∈Finset.range N,f i=k*F:=by
    rw [←mass,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi=>fw _ (Finset.mem_range.mp hi)
  have last:2*(∑i∈Finset.range N,f i)≤f N:=by rw [sum,fx N le_rfl];linarith only [mul_pos kp0 fp]
  let M:Core (envelope A C+1) J (k*F) Q (3*(k*F)) (N+1:ℝ):={
    f:=f,N:=N,length:=by omega,size:=by simpa only [Nat.add_assoc] using size,low:=low,high:=high
    next:=by
      intro i;by_cases ii:i+1<N
      · rw [fw _ ii,fw i (by omega)];nlinarith only [mul_le_mul_of_nonneg_left (rise i ii) kp0.le]
      · rw [fx _ (by omega)];by_cases hh:i<N
        · have id:i=N-1:=by omega
          rw [fw i hh,id];nlinarith only [mul_le_mul_of_nonneg_left endp kp0.le]
        · rw [fx i (by omega)];nlinarith only [mul_le_mul_of_nonneg_right qq (mul_pos kp0 fp).le,mul_pos kp0 fp]
    mass:=by rw [Finset.sum_range_succ,sum,fx N le_rfl];ring
    last:=last,major:=by rw [fx N le_rfl];linarith only [mul_pos kp0 fp]
    fee:=by
      intro t ht v _ _
      have bound:∑i∈Finset.range t,value (f (0+i)) (pulseEnergy f (fun _=>1) (0+i)) (v i)≤∑_i∈Finset.range t,(1:ℝ):=by
        apply Finset.sum_le_sum;intro i _;simp only [Nat.zero_add,value,pulseEnergy,mul_one]
        nlinarith only [sq_nonneg (f i*v i-1)]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at bound
      have le:t≤N:=by omega
      linarith only [bound,(Nat.cast_le (α:=ℝ)).mpr le]}
  obtain ⟨X⟩:=bank_of_word f g 0 (N+1) (Nat.zero_lt_succ _) w ok paid
  let U:=X.unitLift (fun i hi=>by
    by_cases ii:i<N
    · rw [gw i ii];nlinarith only [(rad i ii).2,(rad i ii).1,mul_nonneg (rad i ii).1.le (sub_nonneg.mpr (rad i ii).2)]
    · rw [gx i (by omega)];norm_num) (fun i _=>by linarith only [low i])
  exact makePiece a1 c0 qq (lo.trans (le_mul_of_one_le_left fp.le kp))
    (by nlinarith only [mul_le_mul_of_nonneg_left top kp0.le]:k*F≤k*massCap*A) M U r64 k64 count heat large axis

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep CalendarSource
open LogisticRenewal.Thermal LogisticRenewal.Motif LogisticRenewal.Weighted LogisticRenewal.Seal
attribute [local instance] Piece.ng Piece.ip Piece.fd

lemma wordMass (R:Recipe):(R.word.map Prod.fst).sum=R.mass:=by
  induction R <;> simp [Recipe.word,Recipe.mass, *]

lemma deliverWord {A C Q K r F price massCap k head lower upper:ℝ} {J:ℕ} (a1:1≤A) (c0:0≤C)
    (qq:16≤Q) (lo:A≤F) (top:F≤massCap*A) (kp:1≤k)
    (R:Recipe) (ok:R.Valid) (len:envelope A C≤R.word.length)
    (size:R.word.length+1≤(envelope A C+2)*(J+1)) (mass:R.mass=F)
    (edge:Edges R.word (2*Q) head lower upper) (last:3*F≤2*Q*lower)
    (rails:∀x∈R.word,1/2≤k*x.1 ∧ 0<x.2 ∧ x.2≤1) (fee:R.fee+1≤price)
    (r64:64≤r) (k64:64≤K) (count:r^2*((C+2)*(J+1:ℝ))≤K)
    (heat:r^3*(1+Q)≤K) (large:8*(k*massCap)≤K) (axis:4*price≤K):
    ∃B:Piece A C K r,‖B.trace.axis‖^2=price/(1-8/r)^2:=by
  let w:=R.word
  let c(i:ℕ):ℝ×ℝ:=(w[i]?).getD (1,1)
  let p(i:ℕ):=(c i).1
  let d(i:ℕ):=(c i).2
  have decl i (ii:i<w.length):c i=w[i]:=by dsimp only [c];rw [List.getElem?_eq_getElem ii];rfl
  have ch: w=word p d 0 w.length:=by
    apply List.ext_getElem
    · simp [LogisticRenewal.Motif.word]
    · intro i hi _
      simp only [LogisticRenewal.Motif.word,List.getElem_ofFn,Nat.zero_add,p,d,decl i hi]
  have bounds i (ii:i<w.length):1/2≤k*p i ∧ 0<d i ∧ d i≤1:=by
    simpa only [p,d,decl i ii] using rails w[i] (List.getElem_mem ii)
  obtain ⟨v,atlast,ltop,_⟩:=edge.last
  have wp:0<w.length:=by
    by_contra! empty
    have nil:w=[]:=List.length_eq_zero_iff.mp (by omega)
    change w.getLast?=some v at atlast
    simp [nil] at atlast
  have lastAt:c (w.length-1)=v:=by
    change w.getLast?=some v at atlast
    rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at atlast
    rw [decl _ (by omega)];exact Option.some.inj atlast
  have amount:∑i∈Finset.range w.length,p i=F:=by
    have eq:(w.map Prod.fst).sum=F:=(wordMass R).trans mass
    conv at eq => lhs;rw [ch]
    simp only [LogisticRenewal.Motif.word,List.map_ofFn,List.sum_ofFn,Nat.zero_add] at eq
    exact (Fin.sum_univ_eq_sum_range p w.length).symm.trans eq
  apply deliver a1 c0 qq lo top kp wp len size p d (fun i ii=>(bounds i ii).2) (fun i ii=>(bounds i ii).1) ?_ ?_ amount R ok ch fee r64 k64 count heat large axis
  · intro i ii
    have step:=List.isChain_iff_getElem.mp edge.chain i ii
    simpa only [p,decl i (by omega),decl (i+1) ii] using step
  · change 3*F≤2*Q*(c (w.length-1)).1
    rw [lastAt]
    exact last.trans (mul_le_mul_of_nonneg_left ltop (by linarith only [qq]))

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep CalendarSource LogisticRenewal.Thermal
open LogisticRenewal.Weighted LogisticRenewal.Seal
attribute [local instance] Piece.ng Piece.ip Piece.fd

lemma privateTax {r P:ℝ} (rp:64≤r) (pp:0≤P) (room:32*(P+1)≤r):
    P/(1-8/r)^2≤P+1:=by
  have r0:0<r:=by linarith only [rp]
  have a:0<1-8/r:=by rw [sub_pos,div_lt_one r0];linarith only [rp]
  rw [div_le_iff₀ (sq_pos_of_pos a)]
  have lo:0≤8/r:=by positivity
  have id:r*(8/r)=8:=by field_simp
  have budget:=mul_le_mul_of_nonneg_right room lo
  nlinarith only [budget,id,sq_nonneg (8/r),mul_nonneg pp (sq_nonneg (8/r))]

lemma pieces {A C Z F price head bottom top:ℝ} (Z0:10000000000≤Z) (a1:1≤A) (cn:0≤C)
    (cp:C≤Z^2) (lo:A≤F) (massCap:F≤8*(C+1)*A) (R:Recipe) (ok:R.Valid)
    (len:envelope A C≤R.word.length)
    (size:R.word.length+1≤(envelope A C+2)*(⌈Z^6⌉₊+1)) (mass:R.mass=F)
    (edge:Edges R.word (2*Z^10) head bottom top) (endp:3*F≤2*Z^10*bottom)
    (rails:∀x∈R.word,1/2≤Z^16*x.1 ∧ 0<x.2 ∧ x.2≤1)
    (fee:R.fee+1≤price) (np:0≤price) (priceCap:price≤2*Z^2):
    ∃B:Piece A C (Z^32) (Z^7),‖B.trace.axis‖^2≤price+1:=by
  have z:1≤Z:=by linarith only [Z0]
  have zn:0≤Z:=zero_le_one.trans z
  have pow (j:ℕ) (jp:1≤j):Z≤Z^j:=by simpa only [pow_one] using pow_le_pow_right₀ z jp
  have zz:=pow 2 (by decide)
  have sq:0≤Z^2:=sq_nonneg _
  have double {j:ℕ}:2*Z^j≤Z^(j+1):=by
    rw [pow_succ];nlinarith only [mul_le_mul_of_nonneg_right (show 2≤Z by linarith only [Z0]) (pow_nonneg zn j)]
  have r64:64≤Z^7:=by linarith only [Z0,pow 7 (by decide)]
  have cost:32*(price+1)≤Z^7:=by
    have prev:=pow_le_pow_right₀ z (by decide:3≤7)
    nlinarith only [priceCap,prev,mul_le_mul_of_nonneg_right Z0 sq,zz,Z0]
  have cc:C+2≤Z^3:=by
    nlinarith only [cp,double (j:=2),zz,Z0]
  have jc:(⌈Z^6⌉₊:ℝ)+1≤Z^7:=by
    nlinarith only [Nat.ceil_lt_add_one (show 0≤Z^6 by positivity),double (j:=6),pow 6 (by decide),Z0]
  have N1:0≤(⌈Z^6⌉₊:ℝ)+1:=by positivity
  have count:(Z^7)^2*((C+2)*((⌈Z^6⌉₊:ℝ)+1))≤Z^32:=by
    have y:=mul_le_mul cc jc N1 (pow_nonneg zn 3)
    have v:=mul_le_mul_of_nonneg_left y (pow_nonneg zn 14)
    nlinarith only [v,pow_le_pow_right₀ z (by decide:24≤32)]
  have heat:(Z^7)^3*(1+Z^10)≤Z^32:=by
    have p10 : 1≤Z^10:=one_le_pow₀ z
    have upper:1+Z^10≤Z^11:=by
      calc
        1+Z^10≤Z^10+Z^10:=add_le_add p10 le_rfl
        _ = 2*Z^10:=by ring
        _ ≤ Z^11:=double (j:=10)
    nlinarith only [mul_le_mul_of_nonneg_left upper (pow_nonneg zn 21)]
  have cap:8*(Z^16*(8*(C+1)))≤Z^32:=by
    have scale:64*(C+1)≤Z^4:=by
      have z3 : 64*Z^2≤Z^3 := by nlinarith only [mul_le_mul_of_nonneg_right Z0 sq]
      have z4:=double (j:=3)
      nlinarith only [cp,z3,z4,Z0,pow 3 (by decide)]
    nlinarith only [mul_le_mul_of_nonneg_left scale (pow_nonneg zn 16),pow_le_pow_right₀ z (by decide:20≤32)]
  have axis:4*price≤Z^32:=by linarith only [cost,np,pow_le_pow_right₀ z (by decide:7≤32)]
  obtain ⟨B,paid⟩:=deliverWord a1 cn (show 16≤Z^10 by linarith only [Z0,pow 10 (by decide)])
    lo massCap (one_le_pow₀ (n:=16) z) R ok len size mass edge endp
    rails fee r64
    (by linarith only [Z0,pow 32 (by decide)]) count heat cap axis
  exact ⟨B,paid.le.trans (privateTax r64 np cost)⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LogisticRenewal.PilotLedger LogisticRenewal.PilotFrontier LogisticRenewal.Motif LogisticRenewal.Seal LogisticRenewal.Thermal
open CalendarSource CalendarPrice
noncomputable section
attribute [local instance] Piece.ng Piece.ip

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open LogisticRenewal LogisticRenewal.PilotLedger LogisticRenewal.Motif LogisticRenewal.PilotFrontier
open LogisticRenewal.Seal LogisticRenewal.Thermal CalendarSource CalendarPrice
noncomputable section
attribute [local instance] Piece.ng Piece.ip

lemma physicalSource (c : PilotStage.Settings) (f : ℕ → ℝ) {N : ℕ} {x Q : ℝ}
    (low : ∀i, 1/2≤f i) (high : ∀i, 2*f i≤c.U) (up : ∀i, f (i+1) ≤ c.R*f i)
    (cert : tests f (fun i => (f i)^2) 0 (N+1) (x+5)) (maj : 2*roll f 0 N ≤ f N)
    (capacity : Q ≤ c.root) (al:c.α≤1/2) (money:x+5≤(Q-c.reserve)*(1-c.α))
    (solver:let p i:=2*f i;let d:=fun _:ℕ=>Real.sqrt (1-c.α);
       PilotStage.Input c p d 0 (N+1) Q → Nonempty (Prepared p (pulseEnergy p d) 0 (N+1) Q c.sizes)) :
    let p i := 2*f i
    ∃ B : Block, B.tree.mass = roll p 0 (N+1) ∧ B.tree.fee ≤ Q ∧ Output p 0 (N+1) B.tree.word c.sizes := by
  intro p
  let d := Real.sqrt (1-c.α)
  let e := pulseEnergy p (fun _ => d)
  have rad : 0<d := Real.sqrt_pos.mpr (by linarith only [al])
  have energy : d^2=1-c.α := Real.sq_sqrt (by linarith only [al])
  have lim : d≤1 := by nlinarith only [energy,c.alpha_pos,sq_nonneg (d-1),rad]
  have start : 1/2≤d := by apply le_of_sq_le_sq _ rad.le; nlinarith only [energy,al]
  have pp i : 0<p i := by dsimp [p];linarith only [low i]
  have costs := unitPrice (v:=2) (by norm_num) rad cert
  have pay : (x+5)/d^2 ≤ Q-c.reserve := (div_le_iff₀ (sq_pos_of_pos rad)).mpr (energy.symm ▸ money)
  have state : State c.D c.T c.root c.reserve p e 0 (0+(N+1)) Q :=
    PilotStage.stateAt c capacity (fun i _=>by dsimp only [p];linarith only [low (0+i)])
      (fun i hi v vp vm=>(costs i hi v vp vm).trans pay)
  let I : PilotStage.Input c p (fun _ => d) 0 (N+1) Q :=
    ⟨state,pp,high,(fun _ => ⟨start,lim,by linarith only [energy,al],by linarith only [energy]⟩),
      fun i => by dsimp only [p];nlinarith only [up i]⟩
  obtain ⟨P⟩ := solver I
  have mp (j : ℕ) : roll p 0 j = 2*roll f 0 j := by simp [p,roll,Finset.mul_sum]
  have last : 2*roll p 0 N ≤ p N := by rw [mp];dsimp only [p];linarith only [maj]
  have line := majorityLine pp (d:=d) last
  have covered := inclusive I.energy I.radiusFour (Nat.zero_lt_succ N) I.cert
  obtain ⟨B,eq,fee,seg⟩ := sealBlock pp I.energy P.span (Nat.zero_lt_succ N) P.decreasing
    covered (by linarith only [c.tariffLarge]) P.price line (div_mul_cancel₀ _ (roll_pos p pp 0 (Nat.zero_lt_succ _)).ne')
  exact ⟨B,seg.mass,fee,eq ▸ P.output⟩


lemma supplyStage {P A x Z:ℝ} (c:PilotStage.Settings) {Q:ℝ} (z0:10000000000≤Z)
    (top:P≤Z^2) (x1:1≤x) (xc:x+5≤P) (a1:1≤A)
    (area:6*((x+1)*A)≤(2:ℝ)^(levels Z))
    (capacity:Q≤c.root) (al:c.α≤1/2) (money:x+5≤(Q-c.reserve)*(1-c.α))
    (limit:Q+1≤2*Z^2) (qp:0≤Q)
    (amp:6*(x+1)*A≤c.U) (rate:2*(P+16)≤c.R)
    (jump:c.sizes.jump≤2*Z^10) (ratio:c.sizes.ratio≤Z^8)
    (raw:1/2≤Z^16*c.sizes.base) (rows:(levels Z+1)*c.sizes.steps≤⌈Z^6⌉₊)
    (solver:∀ {p : ℕ→ℝ} {n:ℕ}, 0<n →
      let d:=fun _:ℕ=>Real.sqrt (1-c.α);
      PilotStage.Input c p d 0 n Q → Nonempty (Prepared p (pulseEnergy p d) 0 n Q c.sizes)) :
    ∃B:Piece A x (Z^32) (Z^7), ‖B.trace.axis‖^2≤Q+2:=by
  let J:=levels Z
  have area':6*((x+1)*A)≤(2:ℝ)^J:=area
  have pp:0<P:=by linarith only [x1,xc]
  have z1:1≤Z:=by linarith only [z0]
  have zn:=zero_lt_one.trans_le z1
  have ap:=zero_lt_one.trans_le a1
  obtain ⟨S⟩ := CalendarSource.source (A:=A) (C:=x) (Q:=P+16) (J:=J) a1 (zero_le_one.trans x1)
    (by linarith only [pp]) (by linarith only [xc]) (by
      have boot := binaryRange (A:=A) (C:=x) (Q:=P+16) a1 (zero_le_one.trans x1) (by linarith only [pp]) area'
      exact boot)
  let M := S.core
  let p i := 2*M.f i
  have bare : tests M.f (fun i => (M.f i)^2) 0 (M.N+1) (x+5) := by
    have h := M.fee
    rw [show pulseEnergy M.f (fun _ => 1)=(fun i => (M.f i)^2) by funext i;simp [pulseEnergy]] at h
    simpa only [show x+1+4=x+5 by ring] using h
  have major : 2*roll M.f 0 M.N ≤ M.f M.N := by simpa [roll] using M.last
  obtain ⟨B,bmass,bfee,out⟩:=physicalSource c M.f M.low (N:=M.N) (x:=x)
    (fun i=>le_trans (by nlinarith only [M.high i,S.upper] : 2*M.f i≤6*(x+1)*A) amp)
    (fun i=>(M.next i).trans (mul_le_mul_of_nonneg_right rate (by linarith only [M.low i]))) bare major
    capacity al money (solver (Nat.zero_lt_succ _))
  have mass : B.tree.mass=8*S.F := by
    rw [bmass]
    have h := M.mass
    change ∑ i ∈ Finset.range (M.N+1), 2*M.f (0+i) = _
    rw [←Finset.mul_sum];simp only [Nat.zero_add];rw [h];ring
  obtain ⟨front,first,head⟩ := out.edges.first
  obtain ⟨last,ending,bot,ceiling⟩ := out.edges.last
  let bottom := p M.N/c.sizes.ratio
  have edge : Edges B.tree.word (2*Z^10) (p 0) bottom (c.sizes.ratio*p M.N) := by
    refine ⟨out.edges.chain.imp_of_mem_imp (fun i j hi _ h => h.trans (mul_le_mul_of_nonneg_right jump
      ((c.base.1 : 0≤c.sizes.base).trans (out.dose i hi).1))),
      ⟨front,first,head⟩,⟨last,ending,?_,?_⟩⟩
    · simpa only [bottom,p,Nat.zero_add,Nat.add_sub_cancel] using bot
    · simpa only [p,Nat.zero_add,Nat.add_sub_cancel] using ceiling
  have size : B.tree.word.length+1≤(envelope A x+2)*(⌈Z^6⌉₊+1) := by
    have cnt:=out.length_max
    have ml:M.N+1≤(envelope A x+2)*(J+1):=M.size
    have pre: B.tree.word.length≤(envelope A x+2)*⌈Z^6⌉₊:=by
      apply (cnt.trans (Nat.mul_le_mul_right _ ml)).trans
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ rows
    rw [Nat.mul_succ];omega
  have Fp:=ap.trans_le S.lower
  have terminal:3*(8*S.F)≤2*Z^10*bottom:=by
    change 3*(8*S.F)≤2*Z^10*(2*M.f M.N/c.sizes.ratio)
    rw [←mul_div_assoc,le_div_iff₀ (by linarith only [c.rails.1])]
    have power: 3*Z^8≤Z^10:=by
      have sq:3≤Z^2:=by nlinarith only [z0,sq_nonneg (Z-1)]
      nlinarith only [mul_le_mul_of_nonneg_left sq (pow_nonneg zn.le 8)]
    nlinarith only [mul_le_mul_of_nonneg_left ratio Fp.le,mul_le_mul_of_nonneg_right power Fp.le,
      mul_le_mul_of_nonneg_right M.major (pow_nonneg zn.le 10)]
  obtain ⟨B,paid⟩:=pieces z0 a1 (zero_le_one.trans x1) (by linarith only [xc,top])
    (by linarith only [S.lower,Fp]:A≤8*S.F) (by nlinarith only [S.upper]) B.tree B.valid
    (by have a:=M.length;have b:=out.length_min;omega)
    size mass edge terminal (fun y hy=>⟨raw.trans (mul_le_mul_of_nonneg_left (out.dose y hy).1
      (pow_nonneg zn.le 16)),(out.dose y hy).2⟩) (add_le_add bfee le_rfl)
    (by linarith only [qp]) limit
  refine ⟨B,?_⟩;linarith only [paid]

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
open CalendarSource CalendarPrice LogisticRenewal.PilotLedger LogisticRenewal.Thermal
noncomputable section
attribute [local instance] Piece.ng Piece.ip

lemma rowLimit {Z : ℝ} (z0 : 10000000000≤Z) :
    (levels Z+1)*(levels Z+6)+1 ≤ ⌈Z^6⌉₊+1 := by
  have z1 : 1≤Z := by linarith only [z0]
  have len := (index z1).2
  have est : ((levels Z:ℝ)+1)*((levels Z:ℝ)+6) ≤ Z^6 := by
    have x := mul_le_mul (by linarith only [len,z1] : (levels Z:ℝ)+1≤8*Z)
      (by linarith only [len,z1] : (levels Z:ℝ)+6≤13*Z) (by positivity) (by positivity)
    have pow := pow_le_pow_right₀ z1 (by decide : 3≤6)
    nlinarith only [x,mul_le_mul_of_nonneg_right z0 (sq_nonneg Z),pow,sq_nonneg Z]
  exact Nat.add_le_add_right (by exact_mod_cast est.trans (Nat.le_ceil (Z^6))) _

lemma supply {V P A x Z : ℝ} (z0 : 10000000000≤Z) (vp : 2^30≤V) (master : V^11=2048*P)
    (guard : 2^52*V^6+4≤P) (top : P≤Z^2)
    (x1 : 1≤x) (xc : x+5≤P) (a1 : 1≤A) (area : 6*((x+1)*A) ≤ (2:ℝ)^(levels Z)) :
    ∃ B : Piece A x (Z^32) (Z^7), ‖B.trace.axis‖^2 ≤ x+2^52*V^6+2 := by
  let J := levels Z
  have v1 : 1≤V := by linarith only [vp]
  have pp : 1≤P := by linarith only [xc,x1]
  have zn : 0<Z := by linarith only [z0]
  have z1 : 1≤Z := by linarith only [z0]
  have area' := area
  let c : Settings := {
    A:=V, root:=V^11, U:=6*(x+1)*A, R:=2*(P+16), J:=J+4, big:=vp
    floor:=pow_le_pow_right₀ v1 (by decide), ceiling:=le_rfl, rise:=by linarith only [pp]
    range:=by
      rw [show J+4+1=J+5 by omega,pow_add]
      have pos := one_le_pow₀ (n:=J) (by norm_num : (1:ℝ)≤2)
      nlinarith only [area',pos] }
  have maxQ : V^11≤2048*Z^2 := by rw [master];linarith only [top]
  have v3 : V^3≤V^11 := pow_le_pow_right₀ v1 (by decide)
  have z2 := one_le_pow₀ (n:=2) z1
  have jump : c.sizes.jump ≤ 2*Z^10 := by
    change 256*(1+V^11+2*(P+16)+V^3)*(1+V^11)≤_
    have pos := pow_nonneg (zero_le_one.trans v1) 11
    have prod := mul_le_mul (by linarith only [maxQ,v3,top,z2] : 1+V^11+2*(P+16)+V^3≤4140*Z^2)
      (by linarith only [maxQ,z2] : 1+V^11≤2049*Z^2) (by linarith only [pos]) (by positivity)
    have z5 := pow_le_pow_right₀ z1 (by decide : 5≤10)
    nlinarith only [prod,z5,mul_le_mul_of_nonneg_right z0 (pow_nonneg zn.le 4),pow_nonneg zn.le 4]
  let Q:=x+2^52*V^6
  have u:0≤V^6:=pow_nonneg (zero_le_one.trans v1) 6
  have cap:Q≤V^11:=by dsimp only [Q];rw [master];linarith only [guard,xc,pp]
  have a5:2≤V^5:=by nlinarith only [vp,pow_le_pow_right₀ v1 (by decide : 1≤5)]
  have al:c.α≤1/2:=by
    change 1/V^5≤_;rw [div_le_div_iff₀ (by positivity [show 0<V by linarith only [vp]]) (by norm_num)]
    linarith only [a5]
  have money:x+5≤(Q-c.reserve)*(1-c.α):=by
    have tax:c.α*V^11=V^6:=by change 1/V^5*V^11=_;field_simp [show V≠0 by linarith only [vp]]
    have debit:=mul_le_mul_of_nonneg_right cap c.alpha_pos.le
    rw [mul_comm (V^11) c.α,tax] at debit
    change x+5≤(Q-2^51*V^6)*(1-c.α)
    dsimp only [Q] at *
    nlinarith only [debit,one_le_pow₀ (n:=6) v1,mul_nonneg u c.alpha_pos.le]
  have ratio:c.sizes.ratio≤Z^8:=by
    change 4*(V^11+4)≤Z^8
    nlinarith only [maxQ,z2,mul_le_mul_of_nonneg_right z0 (sq_nonneg Z),
      pow_le_pow_right₀ z1 (by decide:3≤8)]
  have raw:1/2≤Z^16*c.sizes.base:=by
    change 1/2≤Z^16*(1/80)
    nlinarith only [pow_le_pow_right₀ z1 (by decide:1≤16),z0]
  have rows:(J+1)*c.sizes.steps≤⌈Z^6⌉₊:=Nat.le_of_succ_le_succ (rowLimit z0)
  exact supplyStage c.stage z0 top x1 xc a1 area cap al money
    (by linarith only [x1,xc,guard,top]) (by linarith only [x1,u])
    le_rfl le_rfl jump ratio raw rows (fun np I=>construct c _ np I)

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge

namespace LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
noncomputable section
open CalendarSource CalendarPrice
local notation "cubeRoot" => CalendarPitch.pitch
attribute [local instance] Piece.ng Piece.ip

lemma atPrice {P x A Z : ℝ} (Z0 : 10000000000≤Z) (top : P≤Z^2)
    (x1 : 1≤x) (xc : x+5≤P) (a1 : 1≤A) (area : 6*((x+1)*A)≤(2:ℝ)^(levels Z))
    (smaller : 2^60*P^(6/11:ℝ)<1024*(cubeRoot P)^2) (paid : 2^60*P^(6/11:ℝ)≤P) :
    ∃ B:Piece A x (Z^32) (Z^7), ‖B.trace.axis‖^2 ≤ x+(2^60*P^(6/11:ℝ)-26) := by
  have pp : 1≤P := by linarith only [xc,x1]
  have pn := zero_le_one.trans pp
  let r := P^(1/33:ℝ)
  have r1 : 1≤r := Real.one_le_rpow pp (by norm_num)
  have rp := zero_lt_one.trans_le r1
  have pi : r^33=P := by dsimp [r];rw [←Real.rpow_natCast,←Real.rpow_mul pn];norm_num
  have eq18 : r^18=P^(6/11:ℝ) := by dsimp [r];rw [←Real.rpow_natCast,←Real.rpow_mul pn];norm_num
  have eq22 : r^22=(cubeRoot P)^2 := by
    dsimp [r,CalendarPitch.pitch];rw [←Real.rpow_natCast,←Real.rpow_mul pn,←Real.rpow_natCast,←Real.rpow_mul pn];norm_num
  have cheaper := smaller
  rw [←eq18,←eq22,show r^22=r^4*r^18 by ring] at cheaper
  have below : 2^60<1024*r^4 := lt_of_mul_lt_mul_right (by nlinarith only [cheaper] : (2:ℝ)^60*r^18<(1024*r^4)*r^18) (pow_nonneg rp.le _)
  have size : 1024 ≤ r := by
    by_contra! small
    nlinarith only [pow_le_pow_left₀ rp.le small.le 4,below]
  let V := 2*r^3
  have big : 2^30≤V := by dsimp [V]; nlinarith only [pow_le_pow_left₀ (by norm_num : 0≤(1024:ℝ)) size 3]
  have exponent : V^11=2048*P := by dsimp only [V];rw [mul_pow,←pow_mul,←pi];norm_num
  have six : V^6=64*r^18 := by dsimp [V];ring
  have h1 := one_le_pow₀ (n:=18) r1
  have slack : 2^52*V^6+4≤P := by rw [six]; rw [←eq18] at paid; nlinarith only [paid,h1]
  obtain ⟨B,fee⟩ := supply Z0 big exponent slack top x1 xc a1 area
  refine ⟨B,?_⟩
  rw [←eq18];rw [six] at fee
  nlinarith only [fee,h1]

end
end LongTails.Proofs.SeparableLogisticIsotonic.PilotBridge
