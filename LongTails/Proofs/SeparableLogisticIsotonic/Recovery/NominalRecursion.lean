import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SnapshotChronology
import LongTails.Proofs.SeparableLogisticIsotonic.PoolBudget
import LongTails.Proofs.SeparableLogisticIsotonic.PilotPairedMoments

namespace LogisticRenewal.PilotLedger.Snapshot
open LogisticRenewal.Motif
noncomputable section

def span (s n : ℕ) (q : ℝ) : Span := ⟨s,s+n,q⟩

lemma followsShort {a e : ℕ → ℝ} {s j k : ℕ} {q : ℝ} (less : j ≤ k) :
    follows a e (span s k q) (span s j q) :=
  ⟨0,by simp [span],Route.start ..,by dsimp [span];omega⟩

lemma followsRight {a e : ℕ → ℝ} {s k l : ℕ} {q : ℝ} (pos : 0 < roll e s k) :
    follows a e (span s (k+l) q) (span (s+k) l (q-(roll a s k)^2/roll e s k)) := by
  refine ⟨k,rfl,?_,by dsimp [span];omega⟩
  have r := Route.right (k:=k) (Route.start (a:=a) (e:=e) s q)
    (by simpa using pos) (r':=q-(roll a s k)^2/roll e s k) (by simp)
  simpa [span] using r

structure Snap (a e : ℕ → ℝ) {v : Span} (T : Layout a e v) (cut ideal : ℕ) : Prop where
  afterStart : v.s ≤ cut
  beforeEnd : cut ≤ v.stop
  outside : ∀ L ∈ T.terminalCells, ¬(L.s < cut ∧ cut < L.stop)
  take : 3*roll a v.s (v.stop-v.s)/16 ≤ roll a v.s (ideal-v.s)
  short : roll a v.s (cut-v.s) ≤ roll a v.s (v.stop-v.s)/3

lemma terminalDisjoint {a e : ℕ → ℝ} {v : Span} (T : Layout a e v)
    (sep : T.disjoint) {B F : Span} (inB : B ∈ T.terminalCells) (inF : F ∈ T.terminalCells) :
    B=F ∨ B.stop ≤ F.s ∨ F.stop ≤ B.s := by
  induction T with
  | leaf => simp [Layout.terminalCells] at inB inF;exact Or.inl (inB.trans inF.symm)
  | quiet _ _ ih => exact ih sep inB inF
  | risky _ _ _ ih => exact ih sep inB inF
  | @divide v x y l r k L R iL iR =>
    change _ ∈ L.terminalCells ++ R.terminalCells at inB inF
    rcases List.mem_append.mp inB with h|h <;> rcases List.mem_append.mp inF with w|w
    · exact iL sep.2.2.1 h w
    · exact Or.inr (Or.inl ((follows_start (terminal_member L _ h)).2.2.trans
        (sep.1.trans (sep.2.1.trans (follows_start (terminal_member R _ w)).1))))
    · exact Or.inr (Or.inr ((follows_start (terminal_member L _ w)).2.2.trans
        (sep.1.trans (sep.2.1.trans (follows_start (terminal_member R _ h)).1))))
    · exact iR sep.2.2.2 h w

def hazard (S a q h H : ℝ) : ℝ :=
  (2*a*MixedPilot.demand S (2*a) h q/(2*a-H))/(min S a/128)

lemma nominalRisk {a e : ℕ → ℝ} {s m : ℕ} {q h H A : ℝ}
    (T : Layout a e (span s m q)) (sep : T.disjoint)
    (paid : T.Paid (1+A^330) (A^880)) (big : 2^20 ≤ A)
    (pos : ∀ i, 0 < a i) (unit : ∀ i, e i=(a i)^2) (mp : 0 < m)
    (hp : 0 < h) (lim : ∀i≤m, roll e s i ≤ h*roll a s i)
    (low : A^880 ≤ q) (qfit : q*h ≤ roll a s m+2*a (s+m))
    (lo : a (s+m) ≤ A^32*roll a s m) (up : roll a s m ≤ A^330*a (s+m))
    (under : H ≤ a (s+m)) :
    ∃ w : Entry, ∃ _eq : w.toSpan=span s (m+1) q,
      w.h=h ∧ w.p=hazard (roll a s m) (a (s+m)) q h H ∧
      Snap a e T w.cut w.ideal ∧
      Funded a e (1+A^330) (A^880) w ∧
      (∀i,w.active i → i<w.ideal → T.hits i=[]) := by
  classical
  let S := roll a s m
  let z := a (s+m)
  let b := MixedPilot.demand S (2*z) h q
  let p := hazard S z q h H
  have sp : 0 < S := roll_pos a pos s mp
  have zp : 0 < z := pos _
  have one : 1 ≤ A := by linarith only [big]
  have Ap := zero_lt_one.trans_le one
  have qp := (pow_pos Ap 880).trans_le low
  have bp : 0 < b := lt_of_lt_of_le (by positivity : 0 < 256*h) (le_max_left ..)
  have dose := MixedPilot.dose (b:=b) sp (by positivity : 0 < 2*z) qp qfit
    (le_refl _) (show b ≤ 2*b by linarith only [bp])
  have ⟨p1,p2,ss⟩ := reserve big sp zp hp bp.le low lo up qfit dose
  have num : p ≤ 512*b/(min S z) := by
    change (2*z*b/(2*z-H))/(min S z/128) ≤ _
    have mn := lt_min sp zp
    have den : 0 < 2*z-H := by linarith only [under,zp]
    field_simp
    linarith only [under,zp]
  have small : 144*h ≤ S := by
    have k : 1 ≤ 1+A^330 := by linarith only [pow_nonneg Ap.le 330]
    have l := pow_le_pow_left₀ zero_le_one k 2
    nlinarith only [ss,mul_le_mul_of_nonneg_right l hp.le,hp.le]
  have atoms i (im : i<m) : (a (s+i))^2 ≤ S*h := by
    have part := Finset.single_le_sum (s:=Finset.range m) (f:=fun j=>e (s+j))
      (fun j _=>unit _ ▸ sq_nonneg _) (Finset.mem_range.mpr im)
    change e (s+i) ≤ roll e s m at part
    nlinarith only [part,lim m le_rfl,unit (s+i)]
  obtain ⟨k,km,quarter,third⟩ := prefix_between a (s:=s) (m:=m) (h:=h) rfl sp small atoms
  let entry (c i:ℕ) : Entry := ⟨span s (m+1) q,c,i,p,h⟩
  have funded (c i:ℕ) (take : 3*S/16 ≤ roll a s (i-s)) :
      Funded a e (1+A^330) (A^880) (entry c i) := by
    have es : (entry c i).S a = S := by simp [entry,Entry.S,span,S]
    have em : (entry c i).M a = S+z := by
      simp [entry,Entry.M,span,roll,S,z,Finset.sum_range_succ]
    have eb : (entry c i).B a = z := by simp [entry,Entry.B,z,span]
    refine ⟨low,by change s < s+(m+1);omega,es ▸ sp,hp,es ▸ ss,?_,?_,?_,es ▸ take,?_⟩
    · rw [em,eb];dsimp only [S,z] at *;nlinarith only [up]
    · apply (num.trans p1).trans
      apply (div_le_iff₀ (by positivity : 0 < 32*A^32)).mpr
      nlinarith only [one_le_pow₀ one (n:=32)]
    · rw [es];exact num.trans (p1.trans p2)
    · intro j hj;exact lim j (by change s+j < s+(m+1) at hj;omega)
  have endp c i j (v : Entry) (hv : v ∈ T.hits j) : v.stop < (entry c i).stop := by
    have := (follows_start (route_mem T j v hv).1).2.2
    change v.stop ≤ s+m at this;change v.stop<s+(m+1);omega
  have coord : s+k-s=k := by omega
  have ordinary : 3*S/16 ≤ roll a s (s+k-s) := by rw [coord];linarith only [quarter,sp.le]
  by_cases crosses : ∃ L ∈ T.terminalCells, L.s < s+k ∧ s+k < L.stop
  · obtain ⟨L,hL,left,right⟩ := crosses
    have origin := (follows_start (terminal_member T _ hL)).1
    change s ≤ L.s at origin
    have legal : ∀ F ∈ T.terminalCells, ¬(F.s < L.s ∧ L.s < F.stop) := by
      intro F hf ⟨x,y⟩
      rcases terminalDisjoint T sep hL hf with rfl|o|o <;> omega
    have maxcut : roll a s (L.s-s) ≤ S/3 := (sum_mono_length (fun j=>(pos j).le) s (by omega : L.s-s≤k)).trans third
    by_cases good : 3*S/16 ≤ roll a s (L.s-s)
    · exact ⟨entry L.s L.s,rfl,rfl,rfl,⟨origin,by change L.s≤s+m;omega,legal,
        by simpa [span,S] using good,by simpa [span,S] using maxcut⟩,funded _ _ good,
        fun i act early=>by have z:=act.2.1;dsimp [entry] at z early;omega⟩
    · let w := entry L.s (s+k)
      have fr := funded L.s (s+k) ordinary
      have edge : follows a e w.toSpan (span s m q) := followsShort (Nat.le_succ m)
      have except := early_terminal T (fun j=>(pos j).le) unit fr paid sep edge
        (endp L.s (s+k)) hL rfl right.le
        (by simpa [w,entry,Entry.S,span,S] using quarter)
        (by simpa [w,entry,Entry.S,span,S] using lt_of_not_ge good)
      exact ⟨w,rfl,rfl,rfl,⟨origin,by change L.s≤s+m;omega,legal,
        by simpa [w,entry,span,S] using ordinary,by simpa [span,S] using maxcut⟩,fr,except⟩
  · refine ⟨entry (s+k) (s+k),rfl,rfl,rfl,⟨by change s≤s+k;omega,
        by change s+k≤s+m;omega,?_,by simpa [entry,span,S] using ordinary,by simpa [entry,span,S] using third⟩,
      funded _ _ ordinary,?_⟩
    · exact fun L hL overlap => crosses ⟨L,hL,overlap⟩
    · intro i hi earlier;exact (Nat.not_lt_of_ge hi.2.1 earlier).elim

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open LogisticRenewal.Motif
noncomputable section

structure AtLast (a e : ℕ → ℝ) (s m : ℕ) (q h : ℝ) : Prop where
  nonempty : 0 < m
  positive : 0 < h
  prior : ∀ j ≤ m, roll e s j ≤ h*roll a s j
  attained : ∃ k, 0 < k ∧ k ≤ m ∧ h=height a e s k
  hard : q*h < roll a s m+2*a (s+m)

def marked (a : ℕ → ℝ) (A : ℝ) (s m : ℕ) : Prop :=
  a (s+m) ≤ A^32*roll a s m ∧ roll a s m ≤ A^330*a (s+m)

inductive Exact (a e top : ℕ → ℝ) (A : ℝ) : {v : Span} → Layout a e v → Prop
  | single (s q) : Exact a e top A (.leaf (span s 1 q))
  | low {s m q h} (localData : AtLast a e s m q h) (qsmall : q<A^880) :
      Exact a e top A (.leaf (span s (m+1) q))
  | split {s k l q} (kp : 0 < k) (lp : 0 < l)
      (heightMax : ∀ j < k+l, roll e s j ≤ height a e s k * roll a s j)
      (trueRoom : roll a s (k+l-1)+2*a (s+(k+l-1)) ≤ q*height a e s k)
      (ep : 0 < roll e s k) {L : Layout a e (span s k q)}
      {R : Layout a e (span (s+k) l (q-(roll a s k)^2/roll e s k))}
      (left : Exact a e top A L) (right : Exact a e top A R) :
      Exact a e top A (Layout.divide (followsShort (Nat.le_add_right k l)) (followsRight ep) (s+k) L R)
  | quiet {s m q h} (localData : AtLast a e s m q h) (qbig : A^880 ≤ q)
      (ordinary : ¬marked a A s m) {T : Layout a e (span s m q)} (sub : Exact a e top A T) :
      Exact a e top A (.quiet (followsShort (Nat.le_succ m)) T)
  | choice {s m q h cut ideal} (localData : AtLast a e s m q h) (qbig : A^880 ≤ q)
      (active : marked a A s m) {T : Layout a e (span s m q)} (sub : Exact a e top A T)
      (save : Snap a e T cut ideal) :
      Exact a e top A (.risky ⟨span s (m+1) q,cut,ideal,hazard (roll a s m) (a (s+m)) q h (top (s+m)),h⟩
        (followsShort (Nat.le_succ m)) T)

lemma compile (a e top : ℕ → ℝ) {A D : ℝ} (big : 2^20 ≤ A)
    (pos : ∀ i, 0 < a i) (unit : ∀ i,e i=(a i)^2) (under : ∀i,top i ≤ a i)
    (n : ℕ) : ∀ {s q}, 0<n → tests a e s n (q-D) →
      ∃ T : Layout a e (span s n q), Exact a e top A T ∧ T.Paid (1+A^330) (A^880) ∧ T.disjoint := by
  classical
  have ep i : 0 < e i := unit i ▸ sq_pos_of_pos (pos i)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s q np cert
    by_cases one : n=1
    · subst n;exact ⟨.leaf _,Exact.single ..,trivial,trivial⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
    have mp : 0 < m := by omega
    obtain ⟨k,kp,km,hp,heightMax,tail⟩ := first_pool a e pos ep s mp
    let h := height a e s k
    by_cases fit : roll a s m+2*a (s+m) ≤ q*h
    · let l := m-k
      have lens : k+(l+1)=m+1 := by dsimp [l];omega
      obtain ⟨L,lx,lp,ls⟩ := ih k (by omega) (s:=s) (q:=q) kp (fun j hj=>cert j (by omega))
      have child := (strict_split a e pos ep s k l kp (q-D) (by rw [Nat.add_assoc,lens];exact cert) tail).1
      have c2 : q-D-(roll a s k)^2/roll e s k=(q-(roll a s k)^2/roll e s k)-D := by ring
      rw [c2] at child
      obtain ⟨R,rx,rp,rs⟩ := ih (l+1) (by omega) (Nat.zero_lt_succ _) child
      have diff : k+(l+1)-1=m := by omega
      have hmax j (jle : j<k+(l+1)) := heightMax j (by omega)
      have newRoom : roll a s (k+(l+1)-1)+2*a (s+(k+(l+1)-1))≤q*height a e s k := by rwa [diff]
      have x := Exact.split kp (Nat.zero_lt_succ l) hmax newRoom (roll_pos e ep s kp) lx rx
      let existsAt (len : ℕ) := ∃ T : Layout a e (span s len q),
        Exact a e top A T ∧ T.Paid (1+A^330) (A^880) ∧ T.disjoint
      have built : existsAt (k+(l+1)) := ⟨_,x,⟨lp,rp⟩,le_rfl,le_rfl,ls,rs⟩
      exact Eq.mp (congrArg existsAt lens) built
    · have g : AtLast a e s m q h := ⟨mp,hp,heightMax,⟨k,kp,km,rfl⟩,lt_of_not_ge fit⟩
      by_cases cheap : q<A^880
      · exact ⟨.leaf _,Exact.low g cheap,trivial,trivial⟩
      have high := le_of_not_gt cheap
      obtain ⟨T,exactT,pay,sep⟩ := ih m (Nat.lt_succ_self _) (s:=s) (q:=q) mp (fun j hj=>cert j (by omega))
      by_cases active : marked a A s m
      · obtain ⟨w,base,h1,p1,save,fr,ex⟩ := nominalRisk (H:=top (s+m)) T sep pay big pos unit mp hp
          heightMax high g.hard.le active.1 active.2 (under _)
        obtain ⟨v,c,i,p,wH⟩ := w
        change v=span s (m+1) q at base
        subst v
        change wH=h at h1
        change p=hazard _ _ _ _ _ at p1
        subst wH;subst p
        refine ⟨_,Exact.choice g high active exactT save,⟨fr,pay,ex,?_⟩,sep⟩
        intro j z hz
        have lim := (follows_start (route_mem T j z hz).1).2.2
        change z.stop ≤ s+m at lim
        change z.stop < s+(m+1)
        omega
      · exact ⟨_,Exact.quiet g high active exactT,pay,sep⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif PilotFrontier.Frozen
noncomputable section

def Layout.allSites {a e : ℕ → ℝ} {v : Span} (T : Layout a e v) (P : Span → Prop) : Prop :=
  match T with
  | .leaf v => P v
  | .divide _ _ _ l r => l.allSites P ∧ r.allSites P
  | .quiet (v:=v) _ t => t.allSites P ∧ P v
  | .risky w _ t => t.allSites P ∧ P w.toSpan

structure Ready (a : ℕ → ℝ) (pos : ∀i,0<a i) (C D : ℝ) (v : Span) : Prop where
  positive : v.s<v.stop
  source : tests a (fun i=>a i^2) v.s (v.stop-v.s) (v.q-D)
  range : Scope a pos v.s (v.stop-v.s) v.q C
  prices : LastGuards a pos v.s (v.stop-v.s) C

lemma Ready.shorten {a : ℕ → ℝ} {pos : ∀i,0<a i} {C D q : ℝ} {s n k : ℕ}
    (h : Ready a pos C D (span s n q)) (kp : 0<k) (kn : k≤n) :
    Ready a pos C D (span s k q) := by
  obtain ⟨_,src,scope,prices⟩ := h
  simp only [span,Nat.add_sub_cancel_left] at src scope prices ⊢
  refine ⟨by dsimp [span];omega,?_,?_,?_⟩
  · simpa [span] using (show tests a (fun i=>a i^2) s k (q-D) from fun j hj=>src j (hj.trans_le kn))
  · simpa [span] using scope.shorten kn
  · simpa [span] using (show LastGuards a pos s k C from fun j hj=>prices j (hj.trans_le kn))

lemma Ready.right {a : ℕ → ℝ} {pos : ∀i,0<a i} {C D q : ℝ} {s k l : ℕ}
    (h : Ready a pos C D (span s (k+l) q)) (kp : 0<k) (lp : 0<l)
    (bound : ∀j<k+l,roll (fun i=>a i^2) s j ≤ height a (fun i=>a i^2) s k*roll a s j)
    (room : roll a s (k+l-1)+2*a (s+(k+l-1)) ≤ q*height a (fun i=>a i^2) s k) :
    Ready a pos C D (span (s+k) l (q-(roll a s k)^2/roll (fun i=>a i^2) s k)) := by
  let e := fun i=>a i^2
  let h0 := height a e s k
  have m := roll_pos a pos s kp
  have endp : h0*roll a s k=roll e s k := div_mul_cancel₀ _ m.ne'
  have tail (j : ℕ) (jl : j<l) : roll e (s+k) j ≤ h0*roll a (s+k) j := by
    have z := bound (k+j) (by omega)
    change roll e s (k+j) ≤ h0*roll a s (k+j) at z
    rw [roll_add e,roll_add a] at z
    nlinarith only [z,endp]
  obtain ⟨_,src,scope,prices⟩ := h
  simp only [span,Nat.add_sub_cancel_left] at src scope prices
  refine ⟨by dsimp [span];omega,?_,?_,?_⟩
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lp.ne'
    have go := (strict_split a e pos (fun i=>sq_pos_of_pos (pos i)) s k b kp (q-D) (by
      simpa only [Nat.add_assoc] using src) (fun j hj=>tail j (by omega))).1
    simpa only [span,Nat.add_sub_cancel_left,sub_right_comm] using go
  · simpa only [span,Nat.add_sub_cancel_left] using scope.right kp lp (fun j hj=>bound j (by omega)) tail
  · simpa only [span,Nat.add_sub_cancel_left] using rightGuards scope prices kp lp bound room

lemma checkedSites {a top : ℕ → ℝ} {A C D : ℝ} {v : Span} {T : Layout a (fun i=>a i^2) v}
    {pos : ∀i,0<a i} (x : Exact a (fun i=>a i^2) top A T) :
    Ready a pos C D v → T.allSites (Ready a pos C D) := by
  induction x with
  | single => exact id
  | low => exact id
  | split kp lp bound room _ _ _ left right =>
    intro r
    exact ⟨left (r.shorten kp (by omega)),right (r.right kp lp bound room)⟩
  | quiet ld _ _ _ child =>
    intro r;exact ⟨child (r.shorten ld.nonempty (by omega)),r⟩
  | choice ld _ _ _ _ child =>
    intro r;exact ⟨child (r.shorten ld.nonempty (by omega)),r⟩

lemma checkedWhole (a : ℕ → ℝ) (pos : ∀i,0<a i) {n : ℕ} {A D C : ℝ} (np : 0<n)
    (big : 2^20≤A) (cert : tests a (fun i=>a i^2) 0 n (C-D)) :
    ∃ T : Layout a (fun i=>a i^2) (span 0 n C),
      Exact a (fun i=>a i^2) (stateHeight a pos) A T ∧
      T.Paid (1+A^330) (A^880) ∧ T.disjoint ∧ T.allSites (Ready a pos C D) := by
  obtain ⟨T,X,pay,sep⟩ := compile a (fun i=>a i^2) (stateHeight a pos) big pos (fun _=>rfl)
    (fun i=>(stateBounds a pos i).2) n np cert
  exact ⟨T,X,pay,sep,checkedSites X ⟨by simpa [span] using np,by simpa [span] using cert,
    by simpa [span] using wholeScope a pos n C,fun _ _=>trivial⟩⟩

end
end LogisticRenewal.PilotLedger.Snapshot
