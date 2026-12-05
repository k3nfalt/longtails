import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.FinalBlock
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceDoubling
import LongTails.Proofs.SeparableLogisticIsotonic.SquareLeaf

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware LongTails.Proofs.SeparableLogisticIsotonic CalendarPrice CalendarSource
noncomputable section

lemma leafMoney {A P u Z:ℝ} (big:2^110≤A) (wide:A^550≤Z) (top:P≤2^82*A^894) (x:1≤u) (room:u+5≤P):
    let B:=u+16
    let C:=u+10+A^440
    let K:=sizeBudget C (4*B)
    let g:=1/(2*(B+1))
    1≤K ∧ K≤Z^4 ∧ jump K≤2*Z^10 ∧ 60*K≤Z^10 ∧
    1/2≤Z^16*(g*(7/8*(seed K/3))) ∧ C≤2^85*A^894 ∧
    C+2^85*A^440+1024+1≤u+(2^95*A^440-27) ∧
    C+2^85*A^440+1024+1≤2*Z^2 ∧ u≤Z^2 ∧ B+1≤Z^2 := by
  intro B C K g
  have a1:1≤A:=by linarith only [big]
  have an:=zero_le_one.trans a1
  have mono (i j:ℕ) (h:i≤j):A^i≤A^j:=pow_le_pow_right₀ a1 h
  have low:A≤A^550:=by simpa only [pow_one] using mono 1 550 (by decide)
  have s0:1≤A^440:=one_le_pow₀ a1
  have s1:=mono 440 894 (by decide)
  have sep:(2:ℝ)^110*A^894≤Z^2:=calc
    _ ≤ A^206*A^894:=mul_le_mul_of_nonneg_right (big.trans (by simpa only [pow_one] using mono 1 206 (by decide))) (pow_nonneg an _)
    _ = (A^550)^2:=by ring
    _ ≤ _:=pow_le_pow_left₀ (pow_nonneg an _) wide 2
  have zh:2^110≤Z:=big.trans (low.trans wide)
  have z1:1≤Z:=a1.trans (low.trans wide)
  have zn:=zero_le_one.trans z1
  have bn:1≤B:=by dsimp only [B];linarith only [x]
  have cn:1≤C:=by dsimp only [C];linarith only [x,s0]
  have rf:0≤C+4*B+1:=by linarith only [bn,cn]
  have short:2^11*(C+4*B+1)≤Z^2:=by
    dsimp only [C,B];linarith only [s0,s1,top,room,sep]
  have sz:K≤Z^4:=by
    dsimp only [K,sizeBudget]
    nlinarith only [pow_le_pow_left₀ (show 0≤2^11*(C+4*B+1) by positivity) short 2]
  have k1:1≤K:=by dsimp only [K,sizeBudget];nlinarith only [one_le_pow₀ (n:=2) (by linarith only [cn,bn]:1≤C+4*B+1)]
  have sq:K^2≤Z^8:=by convert pow_le_pow_left₀ (zero_le_one.trans k1) sz 2 using 1;ring
  have zsq:2^110≤Z^2:=zh.trans (by simpa only [pow_one] using pow_le_pow_right₀ z1 (by decide:1≤2))
  have powerCost (i:ℕ):(2:ℝ)^25*Z^i≤Z^(i+2):=by
    rw [pow_add,mul_comm (Z^i)];exact mul_le_mul_of_nonneg_right ((by norm_num:(2:ℝ)^25≤2^110).trans zsq) (pow_nonneg zn _)
  have bsz:B+1≤Z^2:=by dsimp only [B];linarith only [s0,s1,top,room,sep]
  have KP:0<K:=zero_lt_one.trans_le k1
  have cut:2*(B+1)*(2^20*K^2)*3≤Z^16:=by
    have prod:=mul_le_mul bsz sq (sq_nonneg _) (sq_nonneg Z)
    have sup:=powerCost 10
    have ext:=pow_le_pow_right₀ z1 (by decide:12≤16)
    calc
      _ = (6*2^20)*((B+1)*K^2):=by ring
      _ ≤ (6*2^20)*(Z^2*Z^8):=mul_le_mul_of_nonneg_left prod (by norm_num)
      _ ≤ 2^25*Z^10:=by rw [←pow_add];norm_num;linarith only [pow_nonneg zn 10]
      _ ≤ _:=sup.trans ext
  refine ⟨k1,sz,?_,?_,?_,?_,?_,?_,?_,bsz⟩
  · dsimp only [jump];calc
      _≤64*Z^8:=mul_le_mul_of_nonneg_left sq (by norm_num)
      _≤2^25*Z^8:=mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg zn _)
      _≤Z^10:=powerCost 8
      _≤_:=by linarith only [pow_nonneg zn 10]
  · calc
      _≤60*Z^4:=mul_le_mul_of_nonneg_left sz (by norm_num)
      _≤2^25*Z^4:=mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg zn _)
      _≤Z^6:=powerCost 4
      _≤_:=pow_le_pow_right₀ z1 (by decide)
  · dsimp only [g,seed]
    field_simp
    nlinarith only [cut,pow_nonneg zn 16]
  · dsimp only [C];linarith only [s0,s1,room,top]
  · dsimp only [C];linarith only [s0]
  · dsimp only [C];linarith only [s0,s1,room,top,sep]
  · dsimp only [B] at bsz;linarith only [bsz]

lemma leafDays {Z:ℝ} {j m:ℕ} (large:10000000000≤Z) (js:(j:ℝ)≤7*Z) (span:(m:ℝ)≤Z^3):
    2*(j+1)*m≤⌈Z^6⌉₊:=by
  have z1:1≤Z:=by linarith only [large]
  have z3:=pow_nonneg (zero_le_one.trans z1) 3
  have fit:2*((j:ℝ)+1)≤16*Z:=by linarith only [js,z1]
  have cmp:=mul_le_mul fit span (Nat.cast_nonneg _) (by positivity : 0≤16*Z)
  have last:16*Z^4≤Z^6:=by
    rw [show Z^6=Z^2*Z^4 by ring];gcongr
    exact (show (16:ℝ)≤Z by linarith only [large]).trans (by simpa only [pow_one] using pow_le_pow_right₀ z1 (by decide:1≤2))
  have val:((2*(j+1)*m:ℕ):ℝ)≤(⌈Z^6⌉₊:ℝ):=by push_cast; nlinarith only [cmp,last,Nat.le_ceil (Z^6)]
  exact_mod_cast val
end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware LongTails.Proofs.SeparableLogisticIsotonic CalendarPrice CalendarSource
noncomputable section
lemma binaryIndex (Z:ℝ) (hi:1≤Z) : Z≤(2:ℝ)^(levels Z):=by
  have bound (j:ℕ): (j:ℝ)+1≤(2:ℝ)^j:=by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith only [ih,(Nat.cast_nonneg j:0≤(j:ℝ))]
  linarith only [bound (levels Z),(index hi).1,hi]

lemma sourceWidth {V u Z F A K:ℝ} (big:2^110≤A) (z0:10000000000≤Z) (zp:Z≤4*A^600)
    (x:1≤u) (bs:u+17≤Z^2) (fmax:F≤(u+1)*V) (fp:0<F) (area:6*((u+1)*V)≤(2:ℝ)^(levels Z))
    (k1:1≤K) (ku:K≤Z^4) (a11:A^11≤Z):
    let j:=levels Z
    let B:=u+16
    let W:=8*(B+1)*F
    let Vbits:=3*j+6
    2*(6*(B+1)*F)≤(2:ℝ)^Vbits ∧ Real.log W≤10*Z ∧ Real.log W≤A^800 ∧
    (Vbits:ℝ)+4*A^11+12+2*Real.log (max 512 (2*W/seed K))≤Z^3 := by
  intro j B W Vbits
  have z1:1≤Z:=by linarith only [z0]
  have zn:=zero_le_one.trans z1
  have zp0:=zero_lt_one.trans_le z1
  have jp:0≤(j:ℝ):=Nat.cast_nonneg j
  have bp:1≤B+1:=by dsimp only [B];linarith only [x]
  have hB:B+1≤Z^2:=by dsimp only [B];linarith only [bs]
  have launch:F≤(2:ℝ)^j:=by linarith only [fmax,area,fp]
  have jlow (t:ℕ) : 0<(2:ℝ)^t:=by positivity
  have powW:W≤8*Z^2*(2:ℝ)^j:=by
    dsimp only [W]
    have b:=mul_le_mul hB launch fp.le (sq_nonneg Z)
    linarith only [b]
  have wp:0<W:=by dsimp only [W];positivity
  have logZ:=Real.log_le_sub_one_of_pos zp0
  have cut := Real.log_le_log wp powW
  have logEq:Real.log (8*Z^2*2^j)=3*Real.log 2+2*Real.log Z+(j:ℝ)*Real.log 2:=by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,
      show (8:ℝ)=2^3 by norm_num,Real.log_pow];norm_num
  rw [logEq] at cut
  have logRoom : Real.log W≤10*Z:=by
    have sz:=mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le jp
    linarith only [sz,Real.log_two_lt_d9,cut,logZ,(index z1).2,show j=levels Z from rfl,z0]
  have kp:=zero_lt_one.trans_le k1
  have kz:=Real.log_le_log kp ku
  rw [Real.log_pow] at kz
  have kSeed:0<seed K:=(width k1).1
  have hot:Real.log (2*W/seed K)≤32*Z:=by
    have logSeed:Real.log (seed K)= -(20*Real.log 2 + 2*Real.log K):=by
      rw [seed,Real.log_div (by norm_num) (by positivity),Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow];norm_num
    rw [Real.log_div (by positivity) kSeed.ne',Real.log_mul (by norm_num) wp.ne',logSeed]
    push_cast at *
    linarith only [Real.log_two_lt_d9,logRoom,kz,logZ,z0]
  have total:Real.log (max 512 (2*W/seed K))≤32*Z:=by
    rcases le_total (512:ℝ) (2*W/seed K) with left|right
    · rwa [max_eq_right left]
    · rw [max_eq_left right,show (512:ℝ)=2^9 by norm_num,Real.log_pow];push_cast
      linarith only [Real.log_two_lt_d9,z0]
  refine ⟨?_,logRoom,?_,?_⟩
  · have b2:=pow_le_pow_left₀ zn (binaryIndex Z z1) 2
    have rhs:(2:ℝ)^Vbits=64*((2:ℝ)^j)^2*2^j:=by
      dsimp only [Vbits];rw [pow_add,pow_mul'];ring
    rw [rhs]
    have wide:= mul_le_mul_of_nonneg_right b2 (jlow j).le
    dsimp only [W] at powW
    nlinarith only [powW,wide,mul_nonneg (sq_nonneg ((2:ℝ)^j)) (jlow j).le]
  · have a1:1≤A:=by linarith only [big]
    have side:40≤A^200:=by linarith only [big,show A≤A^200 by simpa only [pow_one] using pow_le_pow_right₀ a1 (by decide:1≤200)]
    have paid:40*A^600≤A^800:=by rw [show A^800=A^200*A^600 by ring];exact mul_le_mul_of_nonneg_right side (pow_nonneg (zero_le_one.trans a1) _)
    linarith only [logRoom,zp,paid]
  · dsimp only [Vbits];push_cast
    have sq:128*Z≤Z^2:=by nlinarith only [mul_le_mul_of_nonneg_right z0 zn]
    linarith only [(index z1).2,total,show (j:ℝ)=(levels Z:ℝ) from rfl,a11,sq,pow_le_pow_right₀ z1 (by decide:2≤3),z0]
end
end LogisticRenewal.PilotLedger.Snapshot

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth
open CalendarSource CalendarPrice LogisticRenewal.Thermal
noncomputable section
attribute [local instance] Piece.ng Piece.ip
lemma stochasticSmall {A Z x V:ℝ} (big:(2:ℝ)^110≤A) (z0:10000000000≤Z) (wide:A^880≤Z^2)
    (x1:1≤x) (low:x+5≤A^880) (v1:1≤V) (area:6*((x+1)*V)≤(2:ℝ)^(levels Z)):
    ∃B:Piece V x (Z^32) (Z^7),‖B.trace.axis‖^2≤x+(2^95*A^440-26):=by
  have a1:1≤A:=by linarith only [big]
  have ap:=zero_lt_one.trans_le a1
  have pow1 (k:ℕ) (h:1≤k):A≤A^k:=by simpa only [pow_one] using pow_le_pow_right₀ a1 h
  have root:Real.sqrt (A^880)=A^440:=by rw [show A^880=(A^440)^2 by ring,Real.sqrt_sq (pow_nonneg ap.le _)]
  have pow6:(A^880)^(6/11:ℝ)=A^480:=by
    rw [←Real.rpow_natCast A 880,←Real.rpow_mul ap.le]
    norm_num
  have f:2^94*Real.sqrt (A^880)≤A^880:=by
    rw [root,show A^880=A^440*A^440 by ring]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg ap.le _)
    linarith only [big,pow1 440 (by decide)]
  have win:2^94*Real.sqrt (A^880)<2^60*(A^880)^(6/11:ℝ):=by
    rw [root,pow6,show A^480=A^40*A^440 by ring,←mul_assoc]
    apply mul_lt_mul_of_pos_right _ (pow_pos ap _)
    linarith only [big,pow1 40 (by decide)]
  obtain ⟨B,b⟩:=PilotBridge.squareLeaf z0 wide x1 low v1 area win f
  refine ⟨B,?_⟩;rw [root] at b
  linarith only [b,pow_pos ap 440]
end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier RawHardware LongTails.Proofs.SeparableLogisticIsotonic CalendarPrice CalendarSource
noncomputable section
def SingleCompiler (A:ℝ) := ∀(p:ℕ→ℝ) (N bits:ℕ) (C R:ℝ),
    (∀i,1≤p i) → A^880≤C → C≤2^85*A^894 → 0≤R →
    (∀i,p (i+1)≤R*p i) → (∀i,2*p i≤(2:ℝ)^bits) →
    tests p (fun i=>p i^2) 0 (N+1) (C-A^440) →
    2*roll p 0 N≤p N → Real.log (roll p 0 (N+1))≤A^800 →
    Real.log (roll (fun i=>p i^2) 0 (N+1))-Real.log (1/4)≤A^600*2^40 →
    let K:=sizeBudget C R
    let S:=roll p 0 (N+1)
    ∃(B:Block) (m:ℕ),B.tree.fee≤C+2^85*A^440+1024 ∧
      31*S≤32*B.tree.mass ∧ 4*B.tree.mass≤5*S ∧
      ((N+1:ℕ):ℝ)/2≤B.tree.word.length ∧ B.tree.word.length≤m*(N+1) ∧
      (m:ℝ)≤bits+4*A^11+12+2*Real.log (max 512 (2*S/seed K)) ∧
      Anchored K (p 0) (p N) B.tree.word ∧ Radii B.tree.word ∧
      ∀w∈B.tree.word,7/8*(seed K/3)≤w.1

lemma energyLog {p:ℕ→ℝ} {n:ℕ} {Z A:ℝ} (big:1≤A) (zp:Z≤4*A^600) (np:0<n)
    (pp:∀i,0<p i) (cap:Real.log (roll p 0 n)≤10*Z):
    Real.log (roll (fun i=>p i^2) 0 n)-Real.log (1/4)≤A^600*2^40:=by
  have per j (hi:j∈Finset.range n):p j≤roll p 0 n:=by
    simp only [roll,Nat.zero_add];exact Finset.single_le_sum (fun i _=>(pp i).le) hi
  have eq:roll (fun i=>p i^2) 0 n≤(roll p 0 n)^2:=by
    rw [pow_two,show roll p 0 n*(roll p 0 n)=∑i∈Finset.range n,roll p 0 n*p i by simp [roll,Finset.mul_sum]]
    simp only [roll,Nat.zero_add] at *
    exact Finset.sum_le_sum fun i hi=>by nlinarith only [mul_le_mul_of_nonneg_right (per i hi) (pp i).le]
  have l:=Real.log_le_log (roll_pos _ (fun i=>sq_pos_of_pos (pp i)) _ np) eq
  rw [Real.log_pow] at l
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast at *
  linarith only [l,cap,zp,one_le_pow₀ (n:=600) big,Real.log_two_lt_d9]

attribute [local instance] Piece.ng Piece.ip
lemma leafFromCompiler {A P u Z V:ℝ} (run:SingleCompiler A) (big:2^110≤A) (wide:A^550≤Z)
    (zp:Z≤4*A^600) (top:P≤2^82*A^894) (x:1≤u) (room:u+5≤P)
    (v1:1≤V) (area:6*((P+1)*V)≤(2:ℝ)^(levels Z)):
    ∃B:Piece V u (Z^32) (Z^7),‖B.trace.axis‖^2≤u+(2^95*A^440-26):=by
  let D:=A^440
  let C:=u+10+D
  let B:=u+16
  let K:=sizeBudget C (4*B)
  let g:=1/(2*(B+1))
  have a1:1≤A:=by linarith only [big]
  have z0:10000000000≤Z:=by linarith only [big,wide,show A≤A^550 by simpa only [pow_one] using pow_le_pow_right₀ a1 (by decide:1≤550)]
  have zi:1≤Z:=by linarith only [z0]
  have ua:=mul_le_mul_of_nonneg_right (by linarith only [room]:u+1≤P+1) (zero_le_one.trans v1)
  have va:6*((u+1)*V)≤(2:ℝ)^(levels Z):=(mul_le_mul_of_nonneg_left ua (by norm_num)).trans area
  by_cases low:C<A^880
  · have dom:A^880≤Z^2:=by
      convert (pow_le_pow_right₀ a1 (by decide:880≤1100)).trans
        (show A^1100≤Z^2 by rw [show A^1100=(A^550)^2 by ring];exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans a1) _) wide 2) using 1
    apply CalendarDepth.stochasticSmall big z0 dom x _ v1 va
    dsimp only [C,D] at low;linarith only [low,one_le_pow₀ (n:=440) a1]
  have bn:16≤B:=by dsimp only [B];linarith only [x]
  have reserve:=leafMoney big wide top x room
  change 1≤K ∧ _ at reserve
  rcases reserve with ⟨k1,ku,jump,eprice,rail,cCap,fee,pc,uc,bc⟩
  obtain ⟨S⟩:=source v1 (zero_le_one.trans x) bn (by dsimp only [B];linarith : u+1≤B) (J:=levels Z) (by
    have bd:2≤B:=by linarith only [bn]
    have higher: (2:ℝ)^(levels Z)≤B^(levels Z+1):=
      (pow_le_pow_left₀ (by norm_num) bd _).trans (pow_le_pow_right₀ (by linarith only [bn]) (Nat.le_succ _))
    exact (lt_of_lt_of_le (by nlinarith only [mul_pos (by linarith only [x]:0<u+1) (zero_lt_one.trans_le v1)] :
      3*((u+1)*V)<6*((u+1)*V)) (va.trans higher)))
  let N:=S.core.N
  let p:=fun i=>2*DoubleAtoms.twin S.core.f N B i
  let W:=8*(B+1)*S.F
  let j:=levels Z
  let bits:=3*j+6
  have Fp:0<S.F:=(zero_lt_one.trans_le v1).trans_le S.lower
  have source:=DoubleAtoms.doubled S (zero_le_one.trans x)
  change tests p _ 0 (2*N+1) (u+9) ∧ _ at source
  rcases source with ⟨cert,raw,rise,mass,last,length,count⟩
  have mEq:roll p 0 (2*N+1)=W:=mass
  have a11:A^11≤Z:=(pow_le_pow_right₀ a1 (by decide:11≤550)).trans wide
  have widths:=sourceWidth big z0 zp x (by linarith only [bc]:u+17≤Z^2) S.upper Fp va k1 ku a11
  rcases widths with ⟨two,logW,logs,ticks⟩
  have sup (i:ℕ):2*p i≤(2:ℝ)^bits:=by
    apply le_trans _ two
    dsimp only [p,DoubleAtoms.twin]
    split_ifs with pre par
    · nlinarith only [S.core.high (i/2),mul_nonneg (show 0≤B by linarith only [bn]) Fp.le]
    · nlinarith only [mul_le_mul_of_nonneg_left (S.core.high (i/2)) (show 0≤B by linarith only [bn]),Fp.le]
    · nlinarith only [mul_le_mul_of_nonneg_left (S.core.high N) (show 0≤B+1 by linarith only [bn])]
  have all:tests p (fun i=>p i^2) 0 (2*N+1) (C-A^440):=by
    intro i hi t tp tm;have old:=cert i hi t tp tm;dsimp only [C,D];linarith only [old]
  have mp:0<2*N+1:=by omega
  have pos i:=zero_lt_one.trans_le (raw i)
  obtain ⟨T,m,paid,lo,hi,retain,upper,pulses,edge,rad,floor⟩:=run p (2*N) bits C (4*B) raw
    (le_of_not_gt low) cCap (by linarith only [bn]) rise sup all last (by rw [mEq];exact logs)
    (energyLog a1 zp mp pos (by rw [mEq];exact logW))
  have gp:0<g:=by unfold g;positivity
  have gB:g*(B+1)=1/2:=by dsimp only [g];field_simp
  have wt:g*roll p 0 (2*N+1)=4*S.F:=by rw [mEq];dsimp only [W];nlinarith only [congrArg (fun y:ℝ=>y*S.F) gB]
  have endp:2*S.F≤g*p (2*N):=by
    dsimp only [p];rw [show DoubleAtoms.twin S.core.f N B (2*N)=(B+1)*S.core.f N by simp [DoubleAtoms.twin]]
    nlinarith only [congrArg (fun y:ℝ=>y*S.core.f N) gB,S.core.major]
  have dur:(m:ℝ)≤Z^3:=pulses.trans (by rw [mEq];exact ticks)
  obtain ⟨E,cost⟩:=supplyPiece (B:=T) z0 v1 (zero_le_one.trans x) uc gp k1 S.lower S.upper wt endp rfl lo hi
    length retain count upper (leafDays z0 (index zi).2 dur) jump eprice edge rad floor rail
    (by linarith only [paid]) (by linarith only [one_le_pow₀ (n:=440) a1,x,show C=u+10+A^440 from rfl]:0≤C+2^85*A^440+1024+1) pc
  exact ⟨E,by linarith only [cost,fee]⟩
end
end LogisticRenewal.PilotLedger.Snapshot
