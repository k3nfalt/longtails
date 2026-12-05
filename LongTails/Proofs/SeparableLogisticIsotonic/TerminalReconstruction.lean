import LongTails.Proofs.SeparableLogisticIsotonic.FundedInterval
import LongTails.Proofs.SeparableLogisticIsotonic.TerminalDose

namespace LogisticRenewal.PilotFrontier
open Motif MixedPilot
noncomputable section

def paste (p f : ℕ → ℝ) (i j : ℕ) := if j < i then p j else f (j-i)

lemma leftPaste (p f : ℕ → ℝ) (s m k : ℕ) (hk : k ≤ m) :
    roll (paste p f (s+m)) s k = roll p s k :=
  roll_eq (fun j hj => ite_eq_left (by omega))

lemma rightPaste (p f : ℕ → ℝ) (s m k : ℕ) :
    roll (paste p f (s+m)) (s+m) k = roll f 0 k := by simp [roll,paste]

lemma fullPaste (p f : ℕ → ℝ) (s m k : ℕ) :
    roll (paste p f (s+m)) s (m+k) = roll p s m + roll f 0 k := by
  rw [roll_add,leftPaste _ _ _ _ _ le_rfl,rightPaste]

lemma inclusive {p e : ℕ → ℝ} (ep : ∀ i, 0 < e i) (e4 : ∀ i, (p i)^2 ≤ 4*e i)
    {s m : ℕ} (mp : 0 < m) {Q : ℝ} (cert : tests p e s m Q) : tests p e s (m+1) (Q+4) := by
  intro j hj v vp vm
  by_cases lt : j < m
  · linarith only [cert j lt v vp vm]
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
    have eq : j=t+1 := by omega
    rw [eq,Finset.sum_range_succ]
    exact add_le_add (cert t (by omega) v vp vm) (one_charge (ep _) (e4 _) _)

lemma dyadBill {p e : ℕ → ℝ} {s m : ℕ} {Q x : ℝ} (xp : 0 < x) (cert : tests p e s (m+1) Q)
    (t : ℕ) : tests (paste p (raw x) (s+m)) (paste e (fun i => (raw x i)^2) (s+m))
      s (m+t+1) (Q+4) := by
  intro j hj v vp vm
  have early (k : ℕ) (hk : k ≤ m) :
      (∑ i ∈ Finset.range k, value (paste p (raw x) (s+m) (s+i))
      (paste e (fun z => (raw x z)^2) (s+m) (s+i)) (v i)) ≤ Q := by
    convert cert k (by omega) v vp vm using 1
    apply Finset.sum_congr rfl
    intro i hi
    have lt : s+i<s+m := by have := Finset.mem_range.mp hi;omega
    simp [paste,lt]
  by_cases small : j ≤ m
  · linarith only [early j small]
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (by omega : m≤j)
  subst j
  cases k with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_add]
    have after := partial_test xp (fun i => v (m+i)) (fun i => (vp _).le)
      (fun i j h => vm (Nat.add_le_add_left h m)) k
    apply add_le_add (early m le_rfl)
    simpa only [←Nat.add_assoc,paste,Nat.not_lt.mpr (Nat.le_add_right _ _),ite_false,
      Nat.add_sub_cancel_left,value] using after

lemma ladderHeight {p e : ℕ → ℝ} {s m t : ℕ} {H x : ℝ} (xp : 0 < x) (tp : 0 < t)
    (before : Ceiling p e s m H) (full : roll e s m+work x t ≤ H*(roll p s m+mass x t)) :
    Ceiling (paste p (raw x) (s+m)) (paste e (fun i => (raw x i)^2) (s+m)) s (m+t) H := by
  intro j hj
  by_cases old : j ≤ m
  · rw [leftPaste _ _ _ _ _ old,leftPaste _ _ _ _ _ old]
    exact before j old
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ j)
  have kt : k ≤ t := by omega
  rw [fullPaste,fullPaste]
  simp only [roll, Nat.zero_add] at ⊢
  change roll e s m + work x k ≤ H*(roll p s m + mass x k)
  obtain ⟨mp,_,_,slope⟩ := prices xp kt tp
  have kn := nonnegative xp.le k
  have le := mono xp.le kt
  apply le_of_mul_le_mul_left (a:=mass x t) _ mp
  nlinarith only [slope,mul_le_mul_of_nonneg_left full kn,
    mul_le_mul_of_nonneg_left (before m le_rfl) (sub_nonneg.mpr le)]

lemma pastedRamp {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i) (e4 : ∀ i, (p i)^2 ≤ 4*e i)
    {s m t : ℕ} {L : List Block} (span : Span p e s L m) (o : ordered L) {Q D x : ℝ}
    (fund : funded L Q) (mp : 0 < m) (xp : 0 < x) (large : 520 ≤ D)
    (cert : tests p e s m (Q-D)) (first : x ≤ 2*p (s+m-1)) :
    let a := paste p (raw x) (s+m)
    let v := paste e (fun i => (raw x i)^2) (s+m)
    ∃ R, ordered R ∧ funded R Q ∧ word R = word L ++ Motif.word (raw x) (fun _ => 1) 0 t ∧
      Span a v s R (m+t) ∧ tests a v s (m+t+1) (Q-D+8) := by
  intro a v
  have rp i : 0 < raw x i := mul_pos xp (by positivity)
  have ap i : 0 < a i := by dsimp [a,paste]; split <;> first | exact pp _ | exact rp _
  have vp i : 0 < v i := by dsimp [v,paste];split <;> first | exact ep _ | exact sq_pos_of_pos (rp _)
  have r4 i : (a i)^2 ≤ 4*v i := by
    dsimp [a,v,paste]
    split <;> first | exact e4 _ | nlinarith only [sq_nonneg (raw x (i-(s+m)))]
  have bs : Span a v s L m := span.changeSource (fun i hi => (ite_eq_left (by omega)).symm)
    (fun i hi => (ite_eq_left (by omega)).symm)
  have full := dyadBill xp (inclusive ep e4 mp cert) t
  obtain ⟨R,ho,hf,hw,hs⟩ := ramp ap vp r4 bs o fund (D:=D-8) (by linarith only [large])
    (by convert full using 1; ring)
    (fun j _ => by simp [a,v,paste]) (by
      intro j _ _
      cases j with
      | zero =>
        have h : s+m-1 < s+m := by omega
        simpa [a,paste,h,raw] using first
      | succ j =>
        rw [show s+m+(j+1)-1=s+m+j by omega]
        simp [a,paste,raw,pow_succ]
        ring_nf;exact le_rfl)
  refine ⟨R,ho,hf,?_,hs,by convert full using 1;ring⟩
  rw [hw]
  simp [a,Motif.word,paste]

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.PilotLedger
open Motif PilotFrontier
noncomputable section

lemma attenuatedLeft (p : ℕ → ℝ) (s k j : ℕ) (r : ℝ) (hj : j ≤ k) :
    roll (fun i => cut (s+k) r i*p i) s j = roll p s j :=
  roll_eq fun i hi => by simp [cut,show ¬s+k ≤ s+i by omega]

lemma attenuatedRight (p : ℕ → ℝ) (s k l : ℕ) (r : ℝ) :
    roll (fun i => cut (s+k) r i*p i) (s+k) l = r*roll p (s+k) l := by
  simp [roll,cut,Finset.mul_sum]

lemma attenuated (p : ℕ → ℝ) (s k l : ℕ) (r : ℝ) :
    roll (fun i => cut (s+k) r i*p i) s (k+l) = roll p s k+r*roll p (s+k) l := by
  rw [roll_add,attenuatedLeft _ _ _ _ _ le_rfl,attenuatedRight]

lemma energyCut (i j : ℕ) (r : ℝ) : (cut j r i)^2 = cut j (r^2) i := by
  unfold cut
  split <;> simp

lemma attenuatedHeight {p e : ℕ → ℝ} (pn : ∀ i, 0 ≤ p i) {s n k : ℕ} {H r : ℝ}
    (hn : 0 ≤ H) (rn : 0 ≤ r) (ru : r ≤ 1) (old : Ceiling p e s n H) :
    Ceiling (fun i => cut (s+k) r i*p i) (fun i => (cut (s+k) r i)^2*e i) s n H := by
  intro j hj
  simp only [energyCut]
  by_cases short : j ≤ k
  · rw [attenuatedLeft _ _ _ _ _ short,attenuatedLeft _ _ _ _ _ short]
    exact old j hj
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ j)
  rw [attenuated,attenuated]
  have start := old k (by omega)
  have last := old (k+i) hj
  rw [roll_add,roll_add] at last
  have small : r^2 ≤ r := by nlinarith only [mul_nonneg rn (sub_nonneg.mpr ru)]
  have dose : 0 ≤ roll p (s+k) i := Finset.sum_nonneg fun _ _ => pn _
  nlinarith only [mul_le_mul_of_nonneg_left last (sq_nonneg r),
    mul_le_mul_of_nonneg_left start (sub_nonneg.mpr (small.trans ru)),
    mul_nonneg (mul_nonneg hn dose) (sub_nonneg.mpr small)]

lemma donorEndpoint {p e : ℕ → ℝ} {s k l : ℕ} {a h x : ℝ} {t : ℕ}
    (Y : MixedPilot.Repaired (roll p (s+k) l) (roll e (s+k) l) a h (MixedPilot.mass x t) (MixedPilot.work x t)) :
    let w i := cut (s+k) Y.factor i*p i
    let v i := (cut (s+k) Y.factor i)^2*e i
    let Δ := Y.factor^2*roll e (s+k) l+MixedPilot.work x t-roll e (s+k) l
    (roll w s (k+l)+MixedPilot.mass x t=roll p s (k+l)+Y.cut) ∧
    (roll v s (k+l)+MixedPilot.work x t=roll e s (k+l)+Δ) ∧
    (roll v s (k+l)+MixedPilot.work x t+((a-Y.cut)*Y.radius)^2=roll e s (k+l)+a^2*h) := by
  intro w v Δ
  dsimp only [w,v,Δ]
  simp only [energyCut,attenuated]
  simp only [roll_add]
  constructor
  · linarith only [Y.mass,mul_comm Y.factor (roll p (s+k) l)]
  constructor
  · ring
  · linarith only [Y.energy]

end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotFrontier
open Motif Seal MixedPilot
noncomputable section

lemma dyadEdges {x : ℝ} (xp : 0 < x) {t : ℕ} (tp : 0 < t) {R : ℝ} (rp : 2 ≤ R) :
    Edges (Motif.word (raw x) (fun _ => 1) 0 t) R x (mass x t/2) (mass x t) := by
  let W := Motif.word (raw x) (fun _ => 1) 0 t
  have len : W.length = t := by simp [W,Motif.word]
  have id (i : ℕ) (hi : i < t) : W[i]'(len ▸ hi) = (raw x i,1) := by simp [W,Motif.word]
  have d0 i : 0 < raw x i := mul_pos xp (by positivity)
  have last := (totals x (t-1)).1
  have plus : t-1+1=t := by omega
  have sum : mass x t = mass x (t-1)+raw x (t-1) := plus ▸ Finset.sum_range_succ ..
  change Edges W _ _ _ _
  refine ⟨List.isChain_iff_getElem.mpr ?_,⟨(raw x 0,1),?_,by simp [raw]⟩,⟨(raw x (t-1),1),?_,?_,?_⟩⟩
  · intro i hi
    have hs : i+1<t := by rwa [len] at hi
    rw [id i (by omega),id (i+1) hs]
    change raw x (i+1) ≤ R*raw x i
    have eq : raw x (i+1)=2*raw x i := by simp [raw,pow_succ];ring
    exact eq.trans_le (mul_le_mul_of_nonneg_right rp (d0 _).le)
  · change W.head?=some _
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (len ▸ tp),id _ tp]
  · change W.getLast?=some _
    rw [List.getLast?_eq_getElem?,len,List.getElem?_eq_getElem (len ▸ (by omega : t-1 < t)),id _ (by omega)]
  · change mass x t/2 ≤ raw x (t-1)
    linarith only [sum,last,xp]
  · change raw x (t-1) ≤ mass x t
    rw [sum];exact le_add_of_nonneg_left (nonnegative xp.le _)

lemma hardWord {p w : ℕ → ℝ} {W : List (ℝ×ℝ)} {b : Sizes} {s m t : ℕ} {x a d : ℝ}
    (src : Output w s m W b) (tp : 0 < t) (xp : 0 < x) (r2 : 2 ≤ b.jump) (bp : 0 ≤ b.base)
    (head : w s ≤ p s) (inStep : x ≤ b.jump * (w (s+(m-1))/b.ratio))
    (outStep : a ≤ b.jump*(mass x t/2)) (last : p (s+m)/b.ratio ≤ a ∧ a ≤ b.ratio*p (s+m))
    (count : t+1 ≤ b.steps) (rawLow : b.base ≤ x) (majorLow : b.base ≤ a)
    (dp : 0 < d) (du : d ≤ 1) :
    Output p s (m+1) ((W++Motif.word (raw x) (fun _ => 1) 0 t)++[(a,d)]) b := by
  have rn : 0 ≤ b.jump := by linarith only [r2]
  have rhs := dyadEdges xp tp r2
  have all := edgesJoin rn inStep src.edges rhs
  have lower (z) (hz : z ∈ Motif.word (raw x) (fun _ => 1) 0 t) :
      b.base ≤ z.1 ∧ 0 < z.2 ∧ z.2 ≤ 1 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    change b.base ≤ raw x (0+i.val) ∧ 0<(1:ℝ) ∧ (1:ℝ) ≤ 1
    refine ⟨rawLow.trans ?_,zero_lt_one,le_rfl⟩
    exact le_mul_of_one_le_right xp.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have rail := last_edges rn le_rfl (fun z hz => ((List.mem_append.mp hz).elim
    (fun h => bp.trans (src.dose z h).1) (fun h => bp.trans (lower z h).1))) head outStep all (d:=d)
  obtain ⟨l,hl,lo,hi⟩ := rail.last
  refine ⟨⟨rail.chain,rail.first,⟨l,hl,by simpa using last.1.trans lo,by simpa using hi.trans last.2⟩⟩,
    ?_,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,Motif.word,List.length_ofFn]
    have lowerCount := src.length_min
    omega
  · simp only [List.length_append,List.length_cons,List.length_nil,Motif.word,List.length_ofFn,Nat.add_mul,one_mul]
    have size := src.length_max
    omega
  · intro z hz
    rcases List.mem_append.mp hz with iz|iz
    · exact (List.mem_append.mp iz).elim (src.dose z) (lower z)
    · simp only [List.mem_singleton] at iz
      subst z
      exact ⟨majorLow,dp,du⟩

end
end LogisticRenewal.PilotFrontier

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma chooseDyad {target previous : ℝ} {J : ℕ} (tp : 0 < target) (pp : 0 < previous)
    (limit : target ≤ previous*((2:ℝ)^(J+1)-1)) :
    ∃ x : ℝ, ∃ t : ℕ, 0 < t ∧ t ≤ J+1 ∧ 0 < x ∧ x ≤ previous ∧
      min previous target/3 ≤ x ∧ mass x t = target := by
  classical
  have ex : ∃ t : ℕ, target ≤ previous*((2:ℝ)^t-1) := ⟨J+1,limit⟩
  let t := Nat.find ex
  have enough := Nat.find_spec ex
  change target ≤ previous*((2:ℝ)^t-1) at enough
  have tpos : 0<t := by
    by_contra! none
    have t0 : t=0 := by omega
    simp [t0] at enough
    exact tp.not_ge enough
  have top : t≤J+1 := Nat.find_min' ex limit
  let M := (2:ℝ)^t-1
  have M1 : 1≤M := by
    have grown := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ t by omega)
    dsimp [M]; norm_num at grown;linarith only [grown]
  have mp := zero_lt_one.trans_le M1
  let x := target/M
  have eqn : x*M=target := div_mul_cancel₀ _ mp.ne'
  refine ⟨x,t,tpos,top,div_pos tp mp,(div_le_iff₀ mp).mpr enough,?_,?_⟩
  · by_cases one : t=1
    · have id : M=1 := by norm_num [M,one]
      dsimp only [x]; rw [id,div_one]
      linarith only [min_le_right previous target,tp]
    let k := t-1
    have kt : k+1=t := by dsimp [k];omega
    have before := lt_of_not_ge (Nat.find_min ex (show k<t by omega))
    have big : (2:ℝ) ≤ 2^k := by
      have grown := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤k by omega)
      simpa using grown
    have denom : M≤3*((2:ℝ)^k-1) := by dsimp [M];rw [←kt,pow_succ]; linarith only [big]
    have comp : previous*M ≤ 3*target := by
      nlinarith only [mul_le_mul_of_nonneg_left denom pp.le,before]
    apply le_of_mul_le_mul_right (a:=M) _ mp
    nlinarith only [eqn,comp,mul_le_mul_of_nonneg_right (min_le_left previous target) mp.le]
  · have m := (totals x t).1
    dsimp only [raw] at m
    dsimp only [M] at eqn
    linarith only [m,eqn]

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.PilotFrontier
open Motif MixedPilot PilotLedger
noncomputable section

lemma hardAfter {p e : ℕ → ℝ} (pp : ∀ i, 0 < p i) (ep : ∀ i, 0 < e i)
    (e4 : ∀ i, (p i)^2 ≤ 4*e i) {s k l t m : ℕ} {x Q D H h b0 : ℝ} {b : Sizes}
    (split : k+l=m) (dose : mass x t=b0) (mp : 0 < m) (tp : 0 < t) (xp : 0 < x) (large : 520 ≤ D) (hn : 0 ≤ H)
    (before : Ceiling p e s (m) H)
    (ceil : Ceiling p e s (m+1) (height p e s (m+1)))
    (hlo : (1:ℝ)/2 ≤ h) (final : e (s+(m))=(p (s+(m)))^2*h)
    (Y : Repaired (roll p (s+k) l) (roll e (s+k) l) (p (s+(m))) h b0 (work x t))
    (rp : 0 < Y.factor) (less : 2*Y.cut ≤ p (s+(m)))
    (gain : let S := roll p s (m)
            let a := p (s+(m))
            let V := roll e s (m)+(Y.factor^2*roll e (s+k) l+work x t-roll e (s+k) l)
            (S+Y.cut)*(S+a) ≤ Q*V ∧ H*(S+Y.cut) ≤ V ∧ V ≤ (S+Y.cut)*(a/4))
    (r2 : 2 ≤ b.jump) (bn : 0 ≤ b.base) (count : t+1 ≤ b.steps) (xlow : b.base ≤ x)
    (aLow : 2*b.base ≤ p (s+(m))) (ratio : 2 ≤ b.ratio)
    (finalJump : p (s+(m)) ≤ b.jump*(b0/2)) :
    let w i := cut (s+k) Y.factor i*p i
    let v i := (cut (s+k) Y.factor i)^2*e i
    tests w v s m (Q-D) →
    x ≤ 2*w (s+m-1) → x ≤ b.jump*(w (s+(m-1))/b.ratio) →
    Prepared w v s m Q b → Nonempty (Prepared p e s (m+1) Q b) := by
  subst b0
  subst m
  let m := k+l
  intro w v cert init edge pre
  have cp i : 0 < cut (s+k) Y.factor i := by unfold cut;split <;> positivity
  have wp i : 0 < w i := mul_pos (cp i) (pp i)
  have vp i : 0 < v i := mul_pos (sq_pos_of_pos (cp i)) (ep i)
  have w4 i : (w i)^2 ≤ 4*v i := by
    dsimp only [w,v];rw [mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (e4 i) (sq_nonneg (cut (s+k) Y.factor i))]
  obtain ⟨R,ho,hf,hw,hs,full⟩ := pastedRamp wp vp w4 pre.span pre.decreasing (t:=t)
    pre.price mp xp large cert init
  let a := p (s+m)
  let preM := roll w s m+mass x t
  let preE := roll v s m+work x t
  let T := preE/preM
  have a0 : 0<a := pp _
  have endp := donorEndpoint Y
  obtain ⟨mf,ef,allE⟩ := endp
  change preM = roll p s m+Y.cut at mf
  change preE = roll e s m+_ at ef
  change preE+((a-Y.cut)*Y.radius)^2 = roll e s m+a^2*h at allE
  have pm : 0 < preM := add_pos (roll_pos w wp s mp) (prices xp le_rfl tp).1
  have line : T*preM=preE := div_mul_cancel₀ _ pm.ne'
  change (roll p s m+Y.cut)*(roll p s m+a) ≤ Q*_ ∧ _ at gain
  rw [←mf,←ef] at gain
  have gh : H ≤ T := (le_div_iff₀ pm).mpr gain.2.1
  have lim : T ≤ a/4 := (div_le_iff₀ pm).mpr (by linarith only [gain.2.2,mul_comm preM (a/4)])
  have enough : roll p s m+a ≤ Q*T := by
    apply le_of_mul_le_mul_right (a:=preM) _ pm
    nlinarith only [gain.1,congrArg (fun z : ℝ => Q*z) line]
  let pa := paste w (raw x) (s+m)
  let pe := paste v (fun i => (raw x i)^2) (s+m)
  have amp i : 0 < pa i := by unfold pa paste;split <;> first | exact wp _ | exact mul_pos xp (by positivity)
  have ener i : 0 < pe i := by unfold pe paste;split <;> first | exact vp _ | exact sq_pos_of_pos (mul_pos xp (by positivity))
  have mass' : roll pa s (m+t)=preM := by dsimp only [pa,preM]; rw [fullPaste]; simp [roll,mass]
  have en' : roll pe s (m+t)=preE := by dsimp only [pe,preE]; rw [fullPaste]; simp [roll,work]
  have short := attenuatedHeight (fun i => (pp i).le) hn Y.factor0 Y.factor1 before (k:=k)
  have incl : Ceiling pa pe s (m+t) T := ladderHeight xp tp (short.weaken (fun i => (wp i).le) gh) line.ge
  have last0 : 0<a-Y.cut := sub_pos.mpr Y.mark
  have lastUp : T ≤ (a-Y.cut)*Y.radius^2 := by
    have cap := hlo.trans Y.lower
    change 2*Y.cut ≤ a at less
    nlinarith only [lim,less,mul_le_mul_of_nonneg_left cap last0.le]
  have MT : roll p s (m+1) = roll p s m+a := Finset.sum_range_succ ..
  have ET : roll e s (m+1) = roll e s m+a^2*h := by rw [show roll e s (m+1)=roll e s m+e (s+m) from Finset.sum_range_succ ..,final]
  obtain ⟨B,bw,bf,bs⟩ := closeBlock amp ener hs (by omega) ho hf full (by linarith only [large])
    incl (by rw [mass',en',line]) last0 Y.positive Y.unit (hlo.trans Y.lower) lastUp
    (by rw [mass',mf];linarith only [enough]) (Nat.zero_lt_succ m) (by rw [mass',mf,MT];ring)
    (by rw [en',ET,allE]) ceil
  apply singletonPrepared B bs bf
  rw [bw,hw]
  apply hardWord pre.output tp xp r2 bn _ edge _ _ count xlow _ Y.positive Y.unit
  · change cut (s+k) Y.factor s*p s ≤ p s
    have cut1 : cut (s+k) Y.factor s ≤ 1 := by unfold cut;split <;> first | exact Y.factor1 | exact le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right cut1 (pp s).le
  · linarith only [Y.cut0,finalJump]
  · have rat : 0 < b.ratio := by linarith only [ratio]
    change a/b.ratio ≤ a-Y.cut ∧ a-Y.cut ≤ b.ratio*a
    constructor
    · apply (div_le_iff₀ rat).mpr
      nlinarith only [mul_le_mul_of_nonneg_left ratio last0.le,less]
    · nlinarith only [Y.cut0,mul_le_mul_of_nonneg_right ratio a0.le,a0]
  · linarith only [aLow,less]

end
end LogisticRenewal.PilotFrontier
