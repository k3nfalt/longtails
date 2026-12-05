import LongTails.Proofs.SeparableLogisticIsotonic.SuffixCredit
import LongTails.Proofs.SeparableLogisticIsotonic.LadderRestoration

namespace LogisticRenewal.PilotFrontier
open Motif Seal
noncomputable section

structure Sizes where
  steps : ℕ
  base : ℝ
  ratio : ℝ
  jump : ℝ

structure Output (p : ℕ → ℝ) (s n : ℕ) (W : List (ℝ × ℝ)) (b : Sizes) : Prop where
  edges : Edges W b.jump (p s) (p (s+(n-1))/b.ratio) (b.ratio*p (s+(n-1)))
  length_min : n ≤ W.length
  length_max : W.length ≤ n*b.steps
  dose : ∀ x ∈ W, b.base ≤ x.1 ∧ 0 < x.2 ∧ x.2 ≤ 1

lemma edgesJoin {W V : List (ℝ×ℝ)} {R a b c u l h : ℝ}
    (rn : 0 ≤ R) (room : u ≤ R*b) (left : Edges W R a b c) (right : Edges V R u l h) :
    Edges (W++V) R a l h := by
  obtain ⟨i,hi,ip⟩ := left.first
  obtain ⟨j,hj,j0,_⟩ := left.last
  obtain ⟨k,hk,kp⟩ := right.first
  obtain ⟨m,hm,m0,m1⟩ := right.last
  change W.head?=some i at hi
  change W.getLast?=some j at hj
  change V.head?=some k at hk
  change V.getLast?=some m at hm
  refine ⟨?_,⟨i,by simp [hi],ip⟩,⟨m,by simp [hm],m0,m1⟩⟩
  apply List.isChain_append.mpr
  refine ⟨left.chain,right.chain,?_⟩
  intro x hx y hy
  simp only [hj, Option.mem_some_iff] at hx
  simp only [hk, Option.mem_some_iff] at hy
  subst x; subst y
  exact (kp.trans room).trans (mul_le_mul_of_nonneg_left j0 rn)

lemma Output.append {p : ℕ → ℝ} {s k n : ℕ} {W V : List (ℝ×ℝ)} {b : Sizes}
    (np : 0 < n) (rn : 0 ≤ b.jump) (link : p (s+k) ≤ b.jump*(p (s+(k-1))/b.ratio))
    (left : Output p s k W b) (right : Output p (s+k) n V b) :
    Output p s (k+n) (W++V) b := by
  have last : s+(k+n-1) = s+k+(n-1) := by omega
  refine ⟨by rw [last]; exact edgesJoin rn link left.edges right.edges, ?_, ?_, ?_⟩
  · simpa using Nat.add_le_add left.length_min right.length_min
  · rw [List.length_append,Nat.add_mul]
    exact Nat.add_le_add left.length_max right.length_max
  · intro x hx
    exact (List.mem_append.mp hx).elim (left.dose x) (right.dose x)

structure Prepared (p e : ℕ → ℝ) (s n : ℕ) (Q : ℝ) (b : Sizes) where
  parts : List Block
  span : Span p e s parts n
  decreasing : ordered parts
  price : funded parts Q
  output : Output p s n (word parts) b

lemma Prepared.regular {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i)
    {s k n : ℕ} {Q C : ℝ} {b : Sizes} (kp : 0 < k) (np : 0 < n) (jq : 0 ≤ b.jump)
    (boundary : p (s+k) ≤ b.jump*(p (s+(k-1))/b.ratio))
    (cap : tests p e s (k+1) C) (afford : C ≤ Q)
    (height : Ceiling p e s k (Motif.height p e s k))
    (total : roll p s (k+n) ≤ Q*Motif.height p e s k)
    (left : Prepared p e s k Q b)
    (right : Prepared p e (s+k) n (Q-(roll p s k)^2/roll e s k) b) :
    Nonempty (Prepared p e s (k+n) Q b) := by
  obtain ⟨A,aw,af,aspan⟩ := sealBlock pp ep left.span kp left.decreasing cap afford left.price height
    (div_mul_cancel₀ _ (roll_pos p pp s kp).ne')
  have ah : A.tree.height = Motif.height p e s k := by rw [A.attained,aspan.energy,aspan.mass];rfl
  have ar : A.rent = (roll p s k)^2/roll e s k := by rw [Block.rent,aspan.mass,aspan.energy]
  obtain ⟨T,ord,fee,eq,span,_,_⟩ := prepend (fun i => (pp i).le) A aspan right.span
    right.decreasing af (by rw [ar];exact right.price) (by rw [ah];exact total)
  exact ⟨⟨T,span,ord,fee,by rw [eq,aw];exact left.output.append np jq boundary right.output⟩⟩

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.PilotFrontier
open Motif Seal PilotLedger
noncomputable section

lemma fallbackFee {r D Q : ℝ} (r2 : 2 ≤ r) (d0 : 1024*r^2 ≤ D)
    (dq : D ≤ Q) (low : Q ≤ r^3) :
    (Q-D+2)/(Ladder.cut r)^2 + 512*r^2+6 ≤ Q := by
  have rp : 0 < r := by linarith only [r2]
  have h : 0 < r-1 := by linarith only [r2]
  have cg : Ladder.cut r = (r-1)/r := by unfold Ladder.cut;field_simp
  have feeMult : 1/(Ladder.cut r)^2 ≤ 1+8/r := by
    rw [cg,div_pow,one_div_div,div_le_iff₀ (sq_pos_of_pos h)]
    apply le_of_mul_le_mul_right (a:=r) _ rp
    have id : (1+8/r)*(r-1)^2*r=(r+8)*(r-1)^2 := by field_simp
    rw [id]
    nlinarith only [sq_nonneg (r-2),r2,mul_nonneg (sub_nonneg.mpr r2) rp.le]
  have balance : (Q-D+2)*(8/r) ≤ 8*r^2+8 := by
    apply le_of_mul_le_mul_right (a:=r) _ rp
    rw [mul_assoc,div_mul_cancel₀ _ rp.ne']
    nlinarith only [low,mul_nonneg rp.le (sq_nonneg r),d0,r2]
  have step := mul_le_mul_of_nonneg_left feeMult (show 0 ≤ Q-D+2 by linarith only [dq])
  rw [mul_add, mul_one] at step
  rw [div_eq_mul_one_div (Q-D+2)]
  nlinarith only [step,balance,d0,pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)) r2 2]

lemma attainedHard {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (en : ∀ i, 0 ≤ e i)
    (e4 : ∀ i, (p i)^2 ≤ 4*e i) {s m : ℕ} {Q D H : ℝ} (hp : 0 < H)
    (d16 : 16 ≤ D) (room : 16*Q ≤ D^2) (before : Ceiling p e s m H)
    (old : roll p s m ≤ (Q-D)*H) (hard : Q*H < roll p s m + p (s+m)) :
    Ceiling p e s (m+1) (height p e s (m+1)) := by
  have a := pp (s+m)
  have jump : D*H < p (s+m) := by linarith only [old,hard]
  have hn : H ≤ p (s+m)/16 := by nlinarith only [jump,mul_le_mul_of_nonneg_right d16 hp.le]
  have ss := pow_le_pow_left₀ (mul_nonneg (by linarith only [d16]) hp.le) jump.le 2
  have price : H*(roll p s m + p (s+m)) ≤ e (s+m) := by
    nlinarith only [ss,mul_le_mul_of_nonneg_right room (sq_nonneg H),
      mul_le_mul_of_nonneg_left old hp.le,mul_le_mul_of_nonneg_right hn a.le,e4 (s+m),
      mul_nonneg (show 0 ≤ D by linarith only [d16]) (sq_nonneg H)]
  have mfull : roll p s (m+1)=roll p s m+p (s+m) := Finset.sum_range_succ ..
  have efull : roll e s (m+1)=roll e s m+e (s+m) := Finset.sum_range_succ ..
  have whole := roll_pos p pp s (Nat.zero_lt_succ m)
  have ge : H ≤ height p e s (m+1) := by
    rw [height,le_div_iff₀ whole,mfull,efull]
    exact price.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => en _))
  intro j hj
  by_cases past : j ≤ m
  · exact (before.weaken (fun i => (pp i).le) ge) j past
  · have eq : j = m+1 := by omega
    rw [eq,height,div_mul_cancel₀ _ whole.ne']

lemma singletonPrepared {p e : ℕ → ℝ} {s n : ℕ} {Q : ℝ} {b : Sizes}
    (B : Block) (seg : Segment p e s n B) (fee : B.tree.fee ≤ Q)
    (out : Output p s n B.tree.word b) : Nonempty (Prepared p e s n Q b) := by
  exact ⟨⟨[B],by simpa using (Span.add (s:=s) (m:=0) .empty (by simpa using seg) : Span p e s [B] (0+n)),
    ⟨trivial,by simp⟩,⟨trivial,by simpa [rent] using fee⟩,by simpa [word] using out⟩⟩

lemma lowBlock (p d : ℕ → ℝ) {s n J : ℕ} {base U r D Q R : ℝ}
    (bp : 0 < base) (np : 0 < n) (r2 : 2 ≤ r) (costD : 1024*r^2 ≤ D) (dq : D ≤ Q)
    (low : Q ≤ r^3) (raw : ∀ i<n, base ≤ p (s+i) ∧ p (s+i) ≤ U)
    (rd : ∀ i<n, 1/2 ≤ d (s+i) ∧ d (s+i) ≤ 1 ∧ (1:ℝ)/2 ≤ (d (s+i))^2)
    (rn : 0 ≤ R) (rise : ∀ i, i+1<n → p (s+(i+1)) ≤ R*p (s+i))
    (cap : U<base*r^(J+1)) (src : tests p (pulseEnergy p d) s n (Q-D))
    (ceil : Ceiling p (pulseEnergy p d) s n (height p (pulseEnergy p d) s n))
    {b : Sizes} (sz : J+2 ≤ b.steps) (minRaw : b.base ≤ base/40)
    (jr : 2*r+80*(Q-D+2+R) ≤ b.jump) (jr0 : 2*(Q-D+2) ≤ b.ratio) :
    Nonempty (Prepared p (pulseEnergy p d) s n Q b) := by
  obtain ⟨B,bm,be,bh,bf,edges,l1,l2,rows⟩ := localFallback p d bp np (sub_nonneg.mpr dq)
    r2 raw rd rn rise cap src ceil
  apply singletonPrepared B ⟨np,bm,be,bh ▸ ceil⟩ (bf.trans (fallbackFee r2 costD dq low))
  have tn : 0 < 2*(Q-D+2) := by linarith only [dq]
  have pos := (raw (n-1) (by omega)).1
  obtain ⟨last,t,hl,hh⟩ := edges.last
  refine ⟨⟨edges.chain.imp_of_mem_imp (fun x y hx _ v => v.trans (mul_le_mul_of_nonneg_right jr
      ((by positivity : 0 ≤ base/40).trans (rows x hx).1))),edges.first,
      ⟨last,t,(div_le_div_of_nonneg_left (bp.le.trans pos) tn jr0).trans hl,?_⟩⟩,l1,?_,?_⟩
  · exact hh.trans (mul_le_mul_of_nonneg_right ((by linarith only [dq] : Q-D+2≤2*(Q-D+2)).trans jr0) (bp.le.trans pos))
  · exact l2.trans ((show n*(J+1)+1 ≤ n*(J+2) by simpa only [Nat.mul_succ n (J+1)] using Nat.add_le_add_left np _).trans
      (Nat.mul_le_mul_left _ sz))
  · intro x hx
    exact ⟨minRaw.trans (rows x hx).1,(rows x hx).2.2⟩

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.PilotFrontier
open Motif Weighted
noncomputable section

lemma roll_eq {p a : ℕ → ℝ} {s k : ℕ} (same : ∀ i < k, p (s+i) = a (s+i)) :
    roll p s k = roll a s k :=
  Finset.sum_congr rfl fun i hi => same i (Finset.mem_range.mp hi)

lemma Segment.changeSource {p e a v : ℕ → ℝ} {s n : ℕ} {B : Block} (seg : Segment p e s n B)
    (raw : ∀ j < n, p (s+j) = a (s+j)) (ener : ∀ j < n, e (s+j) = v (s+j)) :
    Segment a v s n B := by
  refine ⟨seg.length_pos,seg.mass.trans (roll_eq raw),seg.energy.trans (roll_eq ener),?_⟩
  intro j hj
  rw [←roll_eq (fun i hi => ener i (hi.trans_le hj)),←roll_eq (fun i hi => raw i (hi.trans_le hj))]
  exact seg.above j hj

lemma Span.changeSource {p e a v : ℕ → ℝ} {s n : ℕ} {L : List Block} (span : Span p e s L n)
    (raw : ∀ j < n, p (s+j) = a (s+j)) (ener : ∀ j < n, e (s+j) = v (s+j)) :
    Span a v s L n := by
  induction span with
  | empty => exact .empty
  | @add L m k A prev seg ih =>
    exact .add (ih (fun i hi => raw i (by omega)) (fun i hi => ener i (by omega)))
      (seg.changeSource (fun j hj => by simpa only [Nat.add_assoc] using raw (m+j) (by omega))
        (fun j hj => by simpa only [Nat.add_assoc] using ener (m+j) (by omega)))

def unitBlock (a : ℝ) (hp : 0 < a) : Block where
  tree := .mark a 1 .empty
  valid := ⟨hp,zero_lt_one,trivial⟩
  mass_pos := by simpa [Recipe.mass] using hp
  energy_pos := by simpa [Recipe.energy] using sq_pos_of_pos hp
  attained := by simp [Recipe.height,Recipe.mass,Recipe.energy,div_nonneg (sq_nonneg _) hp.le]
  one := by simp [Recipe.fee]

lemma unitSeg {p e : ℕ → ℝ} {i : ℕ} (pos : 0 < p i) (sq : e i = (p i)^2) :
    Segment p e i 1 (unitBlock (p i) pos) := by
  let B := unitBlock (p i) pos
  have m : B.tree.mass = roll p i 1 := by simp [B,unitBlock,roll,Recipe.mass]
  have v : B.tree.energy = roll e i 1 := by simp [B,unitBlock,roll,Recipe.energy,sq]
  refine ⟨by decide,m,v,?_⟩
  intro j hj
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · simp [roll]
  · change roll e i 1 ≤ B.tree.height*roll p i 1
    rw [←m,←v,height_mass]

lemma ramp {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i) (e4 : ∀ i, (p i)^2 ≤ 4*e i)
    {s m t : ℕ} {L : List Block} (span : Span p e s L m) (o : ordered L)
    {Q D : ℝ} (funOld : funded L Q) (large : 512 ≤ D)
    (cert : tests p e s (m+t+1) (Q-D)) (rungs : ∀ j<t, e (s+m+j) = (p (s+m+j))^2)
    (rise : ∀ j<t, 0<m+j → p (s+m+j) ≤ 2*p (s+m+j-1)) :
    ∃ R, ordered R ∧ funded R Q ∧ word R = word L ++ Motif.word p (fun _ => 1) (s+m) t ∧
      Span p e s R (m+t) := by
  induction t with
  | zero =>
    exact ⟨L,o,funOld,by simp [Motif.word],by simpa using span⟩
  | succ t ih =>
    obtain ⟨T,ot,ft,wt,st⟩ := ih (fun i hi => cert i (by omega))
      (fun i hi => rungs i (by omega)) (fun i hi => rise i (by omega))
    let i := s+(m+t)
    let A := unitBlock (p i) (pp i)
    have sq : e i = (p i)^2 := by simpa only [i,Nat.add_assoc] using rungs t (by omega)
    have fee : A.tree.fee ≤ D := by
      change (Recipe.mark (p i) 1 .empty).fee ≤ _
      simpa [Recipe.fee] using (show (1:ℝ) ≤ D by linarith only [large])
    obtain ⟨R,orr,frr,wrr,srr⟩ := advance pp ep e4 st ot (C:=Q-D) (D:=D)
      (by simpa using ft) (fun j hj => cert j (by omega)) (r:=(2:ℝ)) (by norm_num)
      (by norm_num;exact large) (by simpa only [Nat.add_assoc] using rise t (by omega)) A (unitSeg _ sq) fee
    refine ⟨R,orr,by simpa using frr,?_,by simpa only [Nat.add_assoc] using srr⟩
    rw [wrr,wt,word_add]
    simp [A,unitBlock,Recipe.word,Motif.word,List.append_assoc,i,Nat.add_assoc]

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.PilotFrontier
open Motif Weighted
noncomputable section

def lastBlock (a d : ℝ) (ap : 0 < a) (dp : 0 < d) (du : d ≤ 1) : Block where
  tree := .mark a d .empty
  valid := ⟨ap,dp,trivial⟩
  mass_pos := by simpa [Recipe.mass] using ap
  energy_pos := by simpa [Recipe.energy] using sq_pos_of_pos (mul_pos ap dp)
  attained := by simp [Recipe.height,Recipe.mass,Recipe.energy,div_nonneg (sq_nonneg _) ap.le]
  one := by
    simp only [Recipe.fee,zero_add]
    exact one_le_pow₀ (n:=2) ((le_div_iff₀ dp).mpr (by simpa using du))

lemma closeBlock {p e a v : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i)
    {s m t : ℕ} {L : List Block} (span : Span p e s L m) (mp : 0 < m)
    (o : ordered L) {Q C x d H : ℝ} (fund : funded L Q) (cert : tests p e s (m+1) C)
    (room : C+2 ≤ Q) (hfit : Ceiling p e s m H) (eq : H*roll p s m = roll e s m)
    (xp : 0 < x) (dp : 0 < d) (du : d ≤ 1) (dl : (1:ℝ)/2 ≤ d^2)
    (rises : H ≤ x*d^2) (splice : roll p s m+x ≤ Q*H)
    (tpos : 0 < t) (mass : roll p s m+x=roll a s t)
    (energy : roll e s m+(x*d)^2=roll v s t)
    (original : Ceiling a v s t (height a v s t)) :
    ∃ B : Block, B.tree.word = word L ++ [(x,d)] ∧ B.tree.fee ≤ Q ∧ Segment a v s t B := by
  obtain ⟨A,aw,af,seg⟩ := sealBlock pp ep span mp o cert (by linarith) fund hfit eq
  have ah : A.tree.height = H := by
    rw [A.attained, seg.energy, seg.mass, div_eq_iff (roll_pos p pp s mp).ne',eq]
  have afixed := RampGrain.square p e pp ep cert (Nat.lt_succ_self m)
  have ac : A.rent ≤ C := by
    rw [Block.rent,seg.mass,seg.energy,div_le_iff₀ (roll_pos e ep s mp)]
    exact afixed
  let B := lastBlock x d xp dp du
  have bm : B.tree.mass = x := by simp [B,lastBlock,Recipe.mass]
  have be : B.tree.energy = (x*d)^2 := by simp [B,lastBlock,Recipe.energy]
  have bh : B.tree.height = x*d^2 := by rw [B.attained,bm,be];field_simp
  have bc : B.tree.fee ≤ 2 := by
    change (Recipe.mark x d .empty).fee ≤ _
    simp only [Recipe.fee,zero_add,div_pow,one_pow]
    rw [div_le_iff₀ (sq_pos_of_pos dp)]
    linarith only [dl]
  have higher : A.tree.height ≤ B.tree.height := by rwa [ah,bh]
  have charge := glue_funded A B higher (x:=0) (by simpa using af)
    (by linarith only [bc,ac,room]) (by rw [zero_add,div_le_iff₀ A.height_pos,ah,seg.mass,bm];exact splice)
  let G := glue A B higher
  have gm : G.tree.mass = roll a s t := by
    change A.tree.mass+B.tree.mass=_
    rw [seg.mass,bm,mass]
  have ge : G.tree.energy = roll v s t := by
    change A.tree.energy+B.tree.energy=_
    rw [seg.energy,be,energy]
  refine ⟨G,?_,by simpa only [zero_add] using charge, ⟨tpos,gm,ge,?_⟩⟩
  · change A.tree.word++((Recipe.mark x d .empty).word) = _
    simp [aw,Recipe.word]
  · simpa only [Ceiling,G.attained,ge,gm,height] using original

end
end LogisticRenewal.PilotFrontier
