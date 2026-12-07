import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnRun
import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBridge

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack
open LongTails.Proofs.SeparableLogisticExtremeMargin.PairedClock
open LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBridge

structure Machine where
  h : ℝ
  P : ℝ
  B : ℝ
  s : ℝ
  hlarge : 2^52≤h
  Pbox : P ∈ Set.Icc (1/64:ℝ) (1/16)
  Bbox : B ∈ Set.Icc (1/2048:ℝ) (1/512)
  sbox : s ∈ Set.Icc (0:ℝ) (1/2^24)
  cold : h*P*Real.exp (-h/4096)≤1/2

structure Input (f : Machine) where
  U : ℝ
  H : ℝ
  L : ℝ
  Ub : U∈Set.Icc (f.h*f.s) (f.h/2^22)
  Hb : |H|≤1
  Lb : |L|≤1

noncomputable def endState (f : Machine) (z : Positions) (hz : ∀ j,|z j|≤1) : States f.h where
  H := z true
  L := z false
  highBounds := ⟨(abs_le.mp (hz true)).1,by linarith only [f.hlarge,(abs_le.mp (hz true)).2]⟩
  lowBounds := ⟨by linarith only [f.hlarge,(abs_le.mp (hz false)).1],by linarith only [(abs_le.mp (hz false)).2]⟩

noncomputable def trajectory (f : Machine) (X : ℕ→Input f) (z : States f.h) : ℕ→States f.h :=
  Classical.choose (path f.hlarge f.Pbox f.Bbox f.sbox f.cold (fun t => (X t).U) (fun t => (X t).H) (fun t => (X t).L)
    (fun t => (X t).Ub) (fun t => (X t).Hb) (fun t => (X t).Lb) z)

lemma trajectory_spec (f : Machine) (X : ℕ→Input f) (z : States f.h) :
    trajectory f X z 0=z ∧ ∀ t,Edge f.h f.P f.B f.s (X t).U (X t).H (X t).L
      (trajectory f X z t) (trajectory f X z (t+1)) :=
  Classical.choose_spec (path f.hlarge f.Pbox f.Bbox f.sbox f.cold (fun t => (X t).U) (fun t => (X t).H) (fun t => (X t).L)
    (fun t => (X t).Ub) (fun t => (X t).Hb) (fun t => (X t).Lb) z)

noncomputable def separation {h : ℝ} (x y : States h) := max |x.H-y.H| (4*|x.L-y.L|)

lemma path_lip (f : Machine) (X Y : ℕ→Input f) (z u : States f.h) (T : ℕ) {K : ℝ} (hk : 0≤K)
    (dU : ∀ t<T,|(X t).U-(Y t).U|≤K) (dH : ∀ t<T,|(X t).H-(Y t).H|≤K) (dL : ∀ t<T,|(X t).L-(Y t).L|≤K) :
    ∀ t≤T,separation (trajectory f X z t) (trajectory f Y u t)≤separation z u+192*K := by
  have sp := trajectory_spec f X z
  have sq := trajectory_spec f Y u
  let R := fun t => separation (trajectory f X z t) (trajectory f Y u t)
  have ex (A : ℕ→Input f) (q : States f.h) (i : ℕ) :
      0≤(A i).U+4*f.s*((trajectory f A q (i+1)).H+(trajectory f A q (i+1)).L) := by
    have ed := (trajectory_spec f A q).2 i
    have m := ed.sumBand.1
    have b := mul_le_mul_of_nonneg_left f.Bbox.1 (show 0≤f.h by linarith only [f.hlarge])
    have s : 0≤(trajectory f A q (i+1)).H+(trajectory f A q (i+1)).L := by linarith only [m,b,f.hlarge]
    exact add_nonneg ((mul_nonneg (by linarith only [f.hlarge]) f.sbox.1).trans (A i).Ub.1)
      (mul_nonneg (by linarith only [f.sbox.1]) s)
  have step t (ht : t<T) := edge_response f.hlarge f.Pbox f.sbox f.cold (ex X z t) (ex Y u t) (sp.2 t) (sq.2 t)
  have zs : 0≤separation z u := (abs_nonneg _).trans (le_max_left ..)
  intro t ht
  induction t with
  | zero => simpa only [sp.1,sq.1] using (show separation z u≤separation z u+192*K by linarith)
  | succ t ih =>
    have ls : t<T := by omega
    have a := step t ls
    change R (t+1)≤(3/4)*R t+16*(_+_+_) at a
    have i := ih (by omega)
    change R t≤_ at i
    change R (t+1)≤_
    linarith only [a,i,dU t ls,dL t ls,dH t ls,zs]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack
open LongTails.Proofs.SeparableLogisticExtremeMargin.PairedClock LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBridge

structure Interface (f : Machine) where
  Q : ℝ
  U : ℝ
  terminal : Bool→Positions
  kick : Positions
  target : ∀ j b,|terminal j b|≤1/4
  residual : ∀ b,|kick b|≤1/4
  Ufloor : Q+1+8*f.s≤U
  cold : f.h*f.P*Real.exp (-Q)*(1+8*f.s)≤1/4

lemma Interface.range {f : Machine} (I : Interface f) (b : Bool) :
    |I.terminal false b-I.kick b|≤1/2 :=
  (abs_sub ..).trans (by linarith only [I.target false b,I.residual b])

noncomputable def coldStart (f : Machine) (I : Interface f) : Positions :=
  Classical.choose (solve f.sbox.1 (mul_nonneg (by linarith only [f.hlarge]) (by linarith only [f.Pbox.1]))
    I.Ufloor I.cold (fun b => I.terminal false b-I.kick b) I.range)

lemma coldStart_spec (f : Machine) (I : Interface f) : (∀ b,|coldStart f I b|≤1) ∧
    ∀ b,coldStart f I b+f.h*f.P*Real.sigmoid (-raw I.U f.s (coldStart f I) b)=I.terminal false b-I.kick b :=
  Classical.choose_spec (solve f.sbox.1 (mul_nonneg (by linarith only [f.hlarge]) (by linarith only [f.Pbox.1]))
    I.Ufloor I.cold (fun b => I.terminal false b-I.kick b) I.range)

noncomputable def anchor (f : Machine) (I : Interface f) (b : Bool) : States f.h :=
  if b then endState f (I.terminal true) (fun j => (I.target true j).trans (by norm_num))
  else endState f (coldStart f I) (coldStart_spec f I).1

noncomputable def banks (f : Machine) (I : Interface f) (X : Bool→ℕ→Input f) (b : Bool) : ℕ→States f.h :=
  trajectory f (X b) (anchor f I b)

lemma coldFloor (f : Machine) (I : Interface f) (b : Bool) :
    I.Q≤raw I.U f.s (coldStart f I) b := by
  have H (j) := (abs_le.mp ((coldStart_spec f I).1 j)).1
  unfold raw
  nlinarith only [I.Ufloor,H b,mul_le_mul_of_nonneg_left (add_le_add (H true) (H false)) f.sbox.1]

lemma anchor_response (f : Machine) (I J : Interface f) (same : I.Q=J.Q) {K : ℝ}
    (hK : 0≤K) (ht : ∀ j b,|I.terminal j b-J.terminal j b|≤K) (he : ∀ b,|I.kick b-J.kick b|≤K) (hu : |I.U-J.U|≤K) :
    ∀ b,separation (anchor f I b) (anchor f J b)≤24*K := by
  let f₁ := fun b => I.terminal false b-I.kick b
  let f₂ := fun b => J.terminal false b-J.kick b
  have distF : dist f₁ f₂≤2*K := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro b
    change |(I.terminal false b-I.kick b)-(J.terminal false b-J.kick b)|≤_
    rw [show (I.terminal false b-I.kick b)-(J.terminal false b-J.kick b)=
      (I.terminal false b-J.terminal false b)-(I.kick b-J.kick b) by ring]
    exact (abs_sub ..).trans (by linarith only [ht false b,he b])
  have ha : 0≤f.h*f.P := mul_nonneg (by linarith only [f.hlarge]) (by linarith only [f.Pbox.1])
  have h := response f.sbox.1 ha I.cold (coldStart f I) (coldStart f J) f₁ f₂ (coldFloor f I) (fun b => same ▸ coldFloor f J b)
    (coldStart_spec f I).2 (coldStart_spec f J).2
  have small := (le_mul_of_one_le_right (mul_nonneg ha (Real.exp_pos _).le) (by linarith only [f.sbox.1] : 1≤1+8*f.s)).trans I.cold
  have D : dist (coldStart f I) (coldStart f J)≤6*K := by
    have c := mul_le_mul small hu (abs_nonneg _) (by norm_num)
    linarith only [h,distF,c,hK]
  have d (b) : |coldStart f I b-coldStart f J b|≤6*K :=
    (show |coldStart f I b-coldStart f J b|≤dist (coldStart f I) (coldStart f J) by simpa only [Real.dist_eq] using dist_le_pi_dist (coldStart f I) (coldStart f J) b).trans D
  intro b
  cases b
  · change max |coldStart f I true-coldStart f J true| (4*|coldStart f I false-coldStart f J false|)≤_
    exact max_le (by linarith only [d true,hK]) (by linarith only [d false])
  · change max |I.terminal true true-J.terminal true true| (4*|I.terminal true false-J.terminal true false|)≤_
    exact max_le (by linarith only [ht true true,hK]) (by linarith only [ht true false,hK])

end LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack
open LongTails.Proofs.SeparableLogisticExtremeMargin.PairedClock LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBridge

def upperSlot : ℕ→Bool := Nat.rec true (fun _ b => !b)
lemma upperSlot_succ (t : ℕ) : upperSlot (t+1)= !(upperSlot t) := rfl

noncomputable def position {h : ℝ} (t : ℕ) (z : States h) (b : Bool) :=
  if b=upperSlot t then z.H else z.L

lemma position_sum {h : ℝ} (t : ℕ) (z : States h) :
    position t z true+position t z false=z.H+z.L := by
  cases eq : upperSlot t <;> simp [position,eq,add_comm]

lemma position_bound (f : Machine) (z : States f.h) (t : ℕ) (b : Bool) : |position t z b|≤f.h/256 := by
  unfold position
  split
  · exact abs_le.mpr ⟨by linarith only [z.highBounds.1,f.hlarge],z.highBounds.2⟩
  · exact abs_le.mpr ⟨by linarith only [z.lowBounds.1,f.hlarge],by linarith only [z.lowBounds.2,f.hlarge]⟩

lemma position_lip {h : ℝ} (z u : States h) (t : ℕ) (b : Bool) : |position t z b-position t u b|≤separation z u := by
  unfold position separation
  split
  · exact le_max_left ..
  · exact (show |z.L-u.L|≤4*|z.L-u.L| by linarith only [abs_nonneg (z.L-u.L)]).trans (le_max_right ..)

structure ClockDatum (f : Machine) where
  U : ℝ
  e : Positions
  Ubox : U∈Set.Icc (f.h*f.s) (f.h/2^22)
  ebox : ∀ j,|e j|≤1

noncomputable def reverseInput (f : Machine) (N : ℕ) (D : ℕ→ClockDatum f) (t : ℕ) : Input f :=
  let d := D (N-(t+1))
  ⟨d.U,d.e (upperSlot (t+1)),d.e (!(upperSlot (t+1))),d.Ubox,d.ebox _,d.ebox _⟩

noncomputable def chron (f : Machine) (N : ℕ) (D : ℕ→ClockDatum f) (z : States f.h) (t : ℕ) :=
  let n := N-t
  position n (trajectory f (reverseInput f N D) z n)

lemma last_position (f : Machine) (N : ℕ) (D : ℕ→ClockDatum f) (z : States f.h) :
    chron f N D z N=position 0 z := by
  simp only [chron,tsub_self,(trajectory_spec f _ z).1]

lemma regular_clock (f : Machine) (N : ℕ) (D : ℕ→ClockDatum f) (z : States f.h) (t : ℕ) (ht : t<N) :
    let x := chron f N D z t
    (∀ b,x b+f.h*(f.P*Real.sigmoid (-raw (D t).U f.s x b)-f.B)+(D t).e b=chron f N D z (t+1) b) ∧
    (∀ b,|x b|≤f.h/256) ∧ |x true+x false-f.h*f.B|≤f.h*f.B/32 ∧
    ∃ b,-raw (D t).U f.s x b∈Set.Icc (-16:ℝ) 8 := by
  let i := N-(t+1)
  have idx : N-t=i+1 := by dsimp only [i];omega
  have at_t : N-(i+1)=t := by dsimp only [i];omega
  let X := trajectory f (reverseInput f N D) z
  let y := X i
  let x := X (i+1)
  have edge := (trajectory_spec f (reverseInput f N D) z).2 i
  change Edge f.h f.P f.B f.s (reverseInput f N D i).U (reverseInput f N D i).H (reverseInput f N D i).L y x at edge
  dsimp only [reverseInput] at edge
  rw [at_t] at edge
  have H := edge.highEq
  have L := edge.lowEq
  unfold LongTails.Proofs.SeparableLogisticExtremeMargin.HighClock.high at H L
  change _ ∧ _ ∧ _ ∧ _
  dsimp only [chron]
  rw [idx]
  change (∀ b,position (i+1) x b+_+_=position i y b) ∧ _ ∧ _ ∧ _
  have calcRaw (b) : raw (D t).U f.s (position (i+1) x) b=(D t).U+4*f.s*(x.H+x.L)+position (i+1) x b := by
    unfold raw;rw [position_sum]
  constructor
  · intro b
    rw [calcRaw,neg_add']
    cases q : upperSlot i <;> cases b <;> simp [position,upperSlot_succ,q] at H L ⊢ <;> first | exact H | exact L
  constructor
  · intro b;apply position_bound
  rw [position_sum]
  constructor
  · change |x.H+x.L-f.h*f.B|≤f.h*f.B/32
    have P := mul_le_mul_of_nonneg_left f.Bbox.1 (show 0≤f.h by linarith only [f.hlarge])
    exact abs_le.mpr ⟨by linarith only [edge.sumBand.1,P,f.hlarge],by linarith only [edge.sumBand.2,P,f.hlarge]⟩
  · refine ⟨!(upperSlot (i+1)),?_⟩
    rw [calcRaw,neg_add']
    simpa [position] using edge.zBand

lemma chron_lip (f : Machine) (N : ℕ) (D R : ℕ→ClockDatum f) (z u : States f.h) {K : ℝ}
    (hk : 0≤K) (hu : ∀ t<N,|(D t).U-(R t).U|≤K) (he : ∀ t<N,∀ b,|(D t).e b-(R t).e b|≤K)
    (t : ℕ) (b : Bool) : |chron f N D z t b-chron f N R u t b|≤separation z u+192*K := by
  have q (i) (hi : i<N) : N-(i+1)<N := by omega
  have H := path_lip f (reverseInput f N D) (reverseInput f N R) z u N hk (fun i hi => hu _ (q i hi))
    (fun i hi => he _ (q i hi) _) (fun i hi => he _ (q i hi) _) (N-t) (Nat.sub_le ..)
  exact (position_lip _ _ _ _).trans H

end LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack
open LongTails.Proofs.SeparableLogisticExtremeMargin.PairedClock LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBridge

noncomputable def fast (f : Machine) (I : Interface f) (D : Bool→ℕ→ClockDatum f) (T : ℕ) (j : Bool) (t : ℕ) : Positions :=
  if j then chron f (T+1) (D true) (anchor f I true) t
  else if t≤T then chron f T (D false) (anchor f I false) t else I.terminal false

lemma identity_end (f : Machine) (z : Positions) (hz : ∀ j,|z j|≤1) :
    position 0 (endState f z hz)=z := by funext b;cases b <;> rfl

lemma anchor_id (f : Machine) (I : Interface f) : position 0 (anchor f I true)=I.terminal true ∧
    position 0 (anchor f I false)=coldStart f I := ⟨identity_end f _ (fun b => (I.target true b).trans (by norm_num)),identity_end f _ (coldStart_spec f I).1⟩

lemma fast_end (f : Machine) (I : Interface f) (D : Bool→ℕ→ClockDatum f) (T : ℕ) (j : Bool) :
    fast f I D T j (T+1)=I.terminal j := by
  cases j
  · simp only [fast,Bool.false_eq_true,ite_false,Nat.not_succ_le_self]
  · simp only [fast,ite_true,last_position,(anchor_id f I).1]

lemma middle (f : Machine) (I : Interface f) (D : Bool→ℕ→ClockDatum f) (T : ℕ) :
    fast f I D T false T=coldStart f I := by
  simp only [fast,Bool.false_eq_true,ite_false,le_rfl,ite_true,last_position,(anchor_id f I).2]

lemma fast_cap (f : Machine) (I : Interface f) (D : Bool→ℕ→ClockDatum f) (T t : ℕ) (j b : Bool) :
    |fast f I D T j t b|≤f.h/256 := by
  cases j
  · simp only [fast,Bool.false_eq_true,ite_false]
    split
    · exact position_bound ..
    · linarith only [I.target false b,f.hlarge]
  · exact position_bound ..

lemma regular_step (f : Machine) (I : Interface f) (D : Bool→ℕ→ClockDatum f) (T t : ℕ) (j : Bool)
    (live : t<T ∨ (j=true ∧ t=T)) :
    let x := fast f I D T j t
    (∀ b,x b+f.h*(f.P*Real.sigmoid (-raw (D j t).U f.s x b)-f.B)+(D j t).e b=fast f I D T j (t+1) b) ∧
    |x true+x false-f.h*f.B|≤f.h*f.B/32 ∧ ∃ b,-raw (D j t).U f.s x b∈Set.Icc (-16:ℝ) 8 := by
  cases j
  · have ht : t<T := by simp only [Bool.false_eq_true,false_and,or_false] at live;exact live
    have v := regular_clock f T (D false) (anchor f I false) t ht
    simpa only [fast,Bool.false_eq_true,ite_false,ite_eq_left ht.le,ite_eq_left (show t+1≤T by omega)] using And.intro v.1 v.2.2
  · have ht : t<T+1 := by grind
    have v := regular_clock f (T+1) (D true) (anchor f I true) t ht
    exact ⟨v.1,v.2.2⟩

lemma cold_step (f : Machine) (I : Interface f) (D : Bool→ℕ→ClockDatum f) (T : ℕ) :
    let x := fast f I D T false T
    (∀ b,|x b|≤1) ∧ (∀ b,I.Q≤raw I.U f.s x b) ∧
    ∀ b,x b+f.h*f.P*Real.sigmoid (-raw I.U f.s x b)+I.kick b=fast f I D T false (T+1) b := by
  dsimp only
  rw [middle,fast_end]
  refine ⟨(coldStart_spec f I).1,coldFloor f I,fun b => ?_⟩
  linarith only [(coldStart_spec f I).2 b]

lemma fast_lip (f : Machine) (I J : Interface f) (D R : Bool→ℕ→ClockDatum f) (T : ℕ) {K : ℝ} (hK : 0≤K)
    (same : I.Q=J.Q) (ht : ∀ a b,|I.terminal a b-J.terminal a b|≤K)
    (hk : ∀ b,|I.kick b-J.kick b|≤K) (hs : |I.U-J.U|≤K)
    (hu : ∀ j t,t<T+1 → |(D j t).U-(R j t).U|≤K) (he : ∀ j t,t<T+1 → ∀ b,|(D j t).e b-(R j t).e b|≤K)
    (j : Bool) (t : ℕ) (b : Bool) : |fast f I D T j t b-fast f J R T j t b|≤216*K := by
  have h0 := anchor_response f I J same hK ht hk hs
  cases j
  · simp only [fast,Bool.false_eq_true,ite_false]
    split
    · have v := chron_lip f T (D false) (R false) (anchor f I false) (anchor f J false) hK
        (fun r hr => hu false r (by omega)) (fun r hr => he false r (by omega)) t b
      linarith only [h0 false,v]
    · linarith only [ht false b,hK]
  · have v := chron_lip f (T+1) (D true) (R true) (anchor f I true) (anchor f J true) hK (hu true) (he true) t b
    change |chron f (T+1) _ _ t b-chron f (T+1) _ _ t b|≤_
    linarith only [h0 true,v]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ClockTrack
