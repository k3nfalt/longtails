import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SequentialSelection
import LongTails.Proofs.SeparableLogisticIsotonic.PoolExtraction

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section

lemma reserve_raw {A S a q h b : ℝ} (big : 2^20≤A) (sp : 0<S) (ap : 0<a)
    (hp : 0<h) (bn : 0≤b) (low : A^880≤q) (lo : a≤A^32*S)
    (pressure : q*h≤S+2*a)
    (bnd : A^275*b≤16384*a) :
    512*b/(min S a)≤1/(32*A^32) ∧
    1/(32*A^32)≤S/(8*q*h) ∧ 256*(1+A^330)^2*h≤S := by
  have one : 1≤A := by linarith only [big]
  have pos := zero_lt_one.trans_le one
  have qp := (pow_pos pos 880).trans_le low
  have m : a≤A^32*min S a := by
    rcases le_total S a with le|le
    · simpa [min_eq_left le] using lo
    · rw [min_eq_right le]; exact le_mul_of_one_le_left ap.le (one_le_pow₀ one)
  have mpos := lt_min sp ap
  have p32 : 1≤A^32 := one_le_pow₀ one
  have qh : q*h≤3*(A^32*S) := by
    nlinarith only [pressure,lo,mul_le_mul_of_nonneg_right p32 sp.le]
  constructor
  · rw [div_le_div_iff₀ mpos (by positivity)]
    have p : (512*32*16384:ℝ)*A^64≤A^275 := by
      have h := pow_le_pow_left₀ (by norm_num : 0≤(2:ℝ)^20) big 2
      have w := mul_le_mul_of_nonneg_right (show (512*32*16384:ℝ)≤A^2 by norm_num at h ⊢;linarith only [h]) (pow_nonneg pos.le 64)
      have g : A^66≤A^275 := pow_le_pow_right₀ one (by decide:66≤275)
      nlinarith only [w,g]
    have x := mul_le_mul_of_nonneg_right p bn
    have z : A^32*(512*b*(32*A^32))≤A^32*(min S a) := by nlinarith only [x,bnd,mul_le_mul_of_nonneg_left m (by norm_num:(0:ℝ)≤16384)]
    simpa only [one_mul] using (le_of_mul_le_mul_left z (pow_pos pos 32))
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [qh,mul_nonneg (pow_nonneg pos.le 32) sp.le]
  · have p : 4096*A^692≤q := by
      have g := mul_le_mul_of_nonneg_right (show (4096:ℝ)≤A by linarith only [big]) (pow_nonneg pos.le 692)
      have e : A^693≤A^880 := pow_le_pow_right₀ one (by decide:693≤880)
      nlinarith only [g,e,low]
    have h0 := mul_le_mul_of_nonneg_right p hp.le
    have hh : (1+A^330)^2≤4*A^660 := by
      have k : 1+A^330≤2*A^330 := by linarith only [one_le_pow₀ one (n:=330)]
      have v := pow_le_pow_left₀ (by positivity : 0≤1+A^330) k 2
      nlinarith only [v]
    have h1 := mul_le_mul_of_nonneg_right hh hp.le
    have w : A^32*(256*((1+A^330)^2)*h)≤A^32*S := by
      nlinarith only [mul_le_mul_of_nonneg_left h1 (pow_nonneg pos.le 32),h0,qh,mul_nonneg (pow_nonneg pos.le 692) hp.le]
    exact le_of_mul_le_mul_left w (pow_pos pos _)

lemma reserve {A S a q h b : ℝ} (big : 2^20≤A) (sp : 0<S) (ap : 0<a)
    (hp : 0<h) (bn : 0≤b) (low : A^880≤q) (lo : a≤A^32*S)
    (up : S≤A^330*a) (pressure : q*h≤S+2*a)
    (dose : MixedPilot.Dose S (2*a) h q b) :
    512*b/(min S a)≤1/(32*A^32) ∧
    1/(32*A^32)≤S/(8*q*h) ∧ 256*(1+A^330)^2*h≤S := by
  apply reserve_raw big sp ap hp bn low lo pressure
  have aps : 0<2*a := by linarith only [ap]
  have upp : S≤A^330*(2*a) := by nlinarith only [up,sp]
  have bnd := MixedPilot.dose_power big aps bn low upp dose
  linarith only [bnd,ap]

lemma starts_late {S h K a m x before : ℝ}
    (sp : 0<S)
    (small : 256*K^2*h≤S) (energy : a^2≤S*h)
    (bound : m≤K*a) (inChild : x≤before+m) (outside : 3*S/16≤x) :
    S/8≤before := by
  have g := mul_le_mul_of_nonneg_left energy (mul_nonneg (by norm_num : 0≤(256:ℝ)) (sq_nonneg K))
  have k := mul_le_mul_of_nonneg_left small sp.le
  have adv : 16*(K*a)≤S := le_of_sq_le_sq (by nlinarith only [g,k]) sp.le
  linarith only [bound,adv,inChild,outside,sp]

lemma next_gate {p q q' S h P R : ℝ} (qp : 0<q) (hp : 0<h)
    (hazard : p≤S/(8*q*h)) (start : S/8≤P)
    (price : P≤R*h) (remaining : q'≤q-R) : q'≤(1-p)*q := by
  have cost := (le_div_iff₀ (show 0<8*q*h by positivity)).mp hazard
  apply (le_of_mul_le_mul_right _ hp)
  nlinarith only [cost,start,price,mul_le_mul_of_nonneg_right remaining hp.le]

def gates : List (ℝ × ℝ) → ℝ
  | [] => 1
  | (_,p)::t => (1-p)*gates t

inductive Chain (floor : ℝ) : ℝ → List (ℝ×ℝ) → Prop
  | nil {q : ℝ} (low : floor≤q) : Chain floor q []
  | last {q p : ℝ} (low : floor≤q) (bound : p≤1/2) : Chain floor q [(q,p)]
  | cons {q p r b : ℝ} {t : List (ℝ×ℝ)}
      (pos : 0≤1-p) (price : r≤(1-p)*q)
      (next : Chain floor r ((r,b)::t)) :
      Chain floor q ((q,p)::(r,b)::t)

lemma survival {q floor : ℝ} {xs : List (ℝ×ℝ)}
    (fp : 0<floor) (chain : Chain floor q xs) : 0≤gates xs ∧ floor/2≤q*gates xs := by
  induction chain with
  | nil low => simp [gates];linarith only [fp,low]
  | last low bound =>
    simp only [gates,mul_one]
    constructor
    · linarith only [bound]
    · nlinarith only [mul_le_mul_of_nonneg_left bound (fp.le.trans low),low]
  | cons pos price next ih =>
    obtain ⟨nn,paid⟩ := ih
    exact ⟨mul_nonneg pos nn,by
      simp only [gates] at paid nn ⊢
      nlinarith only [paid,mul_le_mul_of_nonneg_right price nn]⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open LogisticRenewal.Motif
noncomputable section

inductive Route (a e : ℕ→ℝ) : ℕ→ℝ→ℕ→ℝ→Prop
  | start (s : ℕ) (q : ℝ) : Route a e s q 0 q
  | right {s n k : ℕ} {q r r' : ℝ} (before : Route a e s q n r)
      (ep : 0<roll e (s+n) k)
      (charge : r'≤r-(roll a (s+n) k)^2/roll e (s+n) k) :
      Route a e s q (n+k) r'

lemma block_payment {a e h r r' : ℝ} (ep : 0<e)
    (charge : r'≤r-a^2/e) :
    2*a*h-e≤(r-r')*h^2 := by
  have price := (div_le_iff₀ ep).mp (show a^2/e≤r-r' by linarith only [charge])
  apply le_of_mul_le_mul_right (a:=e) _ ep
  nlinarith only [sq_nonneg (a*h-e),mul_le_mul_of_nonneg_right price (sq_nonneg h)]

lemma elapsed_payment {a e : ℕ→ℝ} {s n : ℕ} {q r : ℝ}
    (route : Route a e s q n r) (h : ℝ) :
    2*roll a s n*h-roll e s n≤(q-r)*h^2 := by
  induction route with
  | start => simp [roll]
  | right before ep charge ih =>
    rw [roll_add,roll_add]
    nlinarith only [ih,block_payment (h:=h) ep charge]

lemma physical_gate {a e : ℕ→ℝ} {s n : ℕ} {q r p S h : ℝ}
    (route : Route a e s q n r) (qp : 0<q) (hp : 0<h)
    (hazard : p≤S/(8*q*h)) (late : S/8≤roll a s n)
    (ceiling : roll e s n≤h*roll a s n) : r≤(1-p)*q := by
  apply next_gate qp hp hazard late (R:=q-r) _ (by simp)
  apply le_of_mul_le_mul_right (a:=h) _ hp
  nlinarith only [elapsed_payment route h,ceiling]

structure Lottery where
  start : ℕ
  snapshot : ℕ
  stop : ℕ
  chance : ℝ
  price : ℝ

def Lottery.offends (v : Lottery) (i : ℕ) : Prop := (v.start ≤ i) ∧ (v.snapshot ≤ i) ∧ (i < v.stop)
instance (v : Lottery) (i : ℕ) : Decidable (v.offends i) := by unfold Lottery.offends; infer_instance
def Lottery.keep (v : Lottery) (i : ℕ) : ℝ := if v.offends i then 1-v.chance else 1
def risks (vs : List Lottery) (i : ℕ) :=
    (vs.filter (fun v=>decide (v.offends i))).map fun v=>(v.price,v.chance)

lemma all_gates (vs : List Lottery) (i : ℕ) :
    (vs.map (fun v=>v.keep i)).prod=gates (risks vs i) := by
  induction vs with
  | nil => simp [gates,risks]
  | cons v vs ih =>
    simp only [risks,Lottery.keep] at ih
    by_cases eligible : v.offends i <;> simp [Lottery.keep,risks,eligible,gates,ih]

lemma line_survives {vs : List Lottery} {i : ℕ} {q floor cap : ℝ}
    (fp : 0<floor) (qp : 0<q) (qc : q≤cap)
    (chain : Chain floor q (risks vs i)) :
    floor/(2*cap)≤(vs.map (fun v=>v.keep i)).prod := by
  rw [all_gates,div_le_iff₀ (by linarith only [qp,qc] : 0<2*cap)]
  obtain ⟨nn,paid⟩ := survival fp chain
  nlinarith only [paid,mul_le_mul_of_nonneg_right qc nn]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open LogisticRenewal.Motif
noncomputable section

lemma prefix_between (a : ℕ→ℝ) {s m : ℕ} {S h : ℝ} (mass : roll a s m=S)
    (sp : 0<S) (small : 144*h≤S)
    (atoms : ∀j<m,(a (s+j))^2≤S*h) :
    ∃k≤m,S/4≤roll a s k ∧ roll a s k≤S/3 := by
  have ex : ∃k,k≤m ∧ S/4≤roll a s k := ⟨m,le_rfl,by rw [mass];linarith only [sp]⟩
  let k := Nat.find ex
  have good : k≤m ∧ S/4≤roll a s k := Nat.find_spec ex
  refine ⟨k,good.1,good.2,?_⟩
  have kp : 0<k := by
    by_contra! hn
    have z := Nat.eq_zero_of_le_zero hn
    have g := good.2
    rw [z] at g
    simp [roll] at g
    linarith only [sp,g]
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
  have ii : i<k := by omega
  have il : i<m := lt_of_lt_of_le ii good.1
  have no : ¬ (i≤m ∧ S/4≤roll a s i) := Nat.find_min ex ii
  have le : roll a s i<S/4 := lt_of_not_ge (fun g=>no ⟨il.le,g⟩)
  have bnd : 12*a (s+i)≤S := by
    apply le_of_sq_le_sq _ sp.le
    nlinarith only [atoms i il,mul_le_mul_of_nonneg_left small sp.le]
  rw [e,roll,Finset.sum_range_succ]
  change roll a s i + a (s+i)≤S/3
  linarith only [le,bnd]

inductive Edit
  | step
  | rewind (k : ℕ)

def Edit.preserves (e : Edit) (i j : ℕ) : Prop :=
  match e with
  | .step => True
  | .rewind k => (j < i) ∨ (i < k)

def Edit.correct (e : Edit) (history : ℕ→List ℕ) (j : ℕ) : Prop :=
  match e with
  | .step => j∈history (j+1) ∧ ∀i∈history j,i∈history (j+1)
  | .rewind k => k≤j ∧ ∀i∈history k,i∈history (j+1)

lemma retained_id (history : ℕ→List ℕ) (edits : ℕ→Edit) {i n : ℕ} (inside : i<n)
    (correct : ∀j<n,(edits j).correct history j)
    (safe : ∀j<n,(edits j).preserves i j) : i∈history n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ j =>
      have keep := safe j (Nat.lt_add_one j)
      have cs := correct j (Nat.lt_add_one j)
      cases eq : edits j with
      | step =>
        rw [eq] at cs
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ inside) with ij|rfl
        · exact cs.2 i (ih j (by omega) ij (fun k hk=> correct k (by omega))
            (fun k hk=>safe k (by omega)))
        · exact cs.1
      | rewind k =>
        rw [eq] at cs keep
        rcases cs with ⟨kj,rest⟩
        rcases keep with ji|ik
        · omega
        · exact rest i (ih k (by omega) ik (fun t ht=>correct t (by omega))
            (fun t ht=>safe t (by omega)))

lemma retained_count (history : ℕ→List ℕ) (edits : ℕ→Edit) (n : ℕ)
    (labels : Finset ℕ) (inside : ∀i∈labels,i<n)
    (correct : ∀j<n,(edits j).correct history j)
    (safe : ∀i∈labels,∀j<n,(edits j).preserves i j) :
    labels.card≤(history n).length := by
  have incl : labels⊆(history n).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (retained_id history edits (inside i hi) correct (safe i hi))
  exact (Finset.card_le_card incl).trans (List.toFinset_card_le ..)

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open LogisticRenewal.Motif
noncomputable section

structure Span where
  s : ℕ
  stop : ℕ
  q : ℝ

structure Entry extends Span where
  cut : ℕ
  ideal : ℕ
  p : ℝ
  h : ℝ

def Entry.active (v : Entry) (i : ℕ) : Prop :=
    (v.s  ≤  i) ∧ (v.cut  ≤  i) ∧ (i < v.stop)
instance (v : Entry) (i : ℕ) : Decidable (v.active i) := by unfold Entry.active;infer_instance

def follows (a e : ℕ → ℝ) (v w : Span) : Prop :=
  ∃n,v.s+n=w.s ∧ Route a e v.s v.q n w.q ∧ w.stop ≤ v.stop

lemma Route.compose {a e : ℕ → ℝ} {s n k : ℕ} {q r z : ℝ}
    (x : Route a e s q n r) (y : Route a e (s+n) r k z) :
    Route a e s q (n+k) z := by
  induction y with
  | start => simpa using x
  | right before ep charge ih =>
    rw [←Nat.add_assoc]
    apply Route.right (ih x)
    · simpa only [Nat.add_assoc] using ep
    · simpa only [Nat.add_assoc] using charge

lemma follows_refl (a e : ℕ → ℝ) (v : Span) : follows a e v v :=
  ⟨0,by simp,Route.start ..,le_rfl⟩

lemma follows_trans {a e : ℕ → ℝ} {v w z : Span}
    (x : follows a e v w) (y : follows a e w z) : follows a e v z := by
  obtain ⟨k,hk,X,xe⟩ := x
  obtain ⟨l,hl,Y,ye⟩ := y
  rw [←hk] at Y
  exact ⟨k+l,by omega,X.compose Y,ye.trans xe⟩

inductive Layout (a e : ℕ → ℝ) : Span → Type
  | leaf (v : Span) : Layout a e v
  | divide {v x y : Span} (left : follows a e v x) (right : follows a e v y)
      (cut : ℕ) (l : Layout a e x) (r : Layout a e y) : Layout a e v
  | quiet {v x : Span} (inner : follows a e v x) (sub : Layout a e x) : Layout a e v
  | risky (v : Entry) {x : Span} (inner : follows a e v.toSpan x)
      (sub : Layout a e x) : Layout a e v.toSpan

def Layout.hits {a e : ℕ → ℝ} {v : Span} (T : Layout a e v) (i : ℕ) : List Entry :=
  match T with
  | .leaf _ => []
  | .divide _ _ k l r => if i<k then l.hits i else r.hits i
  | .quiet _ child => child.hits i
  | .risky w _ child => if w.active i then w::child.hits i else child.hits i

lemma route_mem {a e : ℕ → ℝ} {v : Span} (T : Layout a e v) (i : ℕ) :
    ∀w∈T.hits i,follows a e v w.toSpan ∧ w.active i := by
  induction T with
  | leaf => simp [Layout.hits]
  | divide xl xr k l r il ir =>
    intro w hw
    simp only [Layout.hits] at hw
    split at hw
    · obtain ⟨reach,active⟩ := il w hw
      exact ⟨follows_trans xl reach,active⟩
    · obtain ⟨reach,active⟩ := ir w hw
      exact ⟨follows_trans xr reach,active⟩
  | quiet xc child ih =>
    intro w hw
    obtain ⟨reach,active⟩ := ih w hw
    exact ⟨follows_trans xc reach,active⟩
  | risky w xc child ih =>
    intro z hz
    simp only [Layout.hits] at hz
    by_cases yes : w.active i
    · simp only [yes,ite_true,List.mem_cons] at hz
      rcases hz with rfl|hz
      · exact ⟨follows_refl ..,yes⟩
      · obtain ⟨reach,active⟩ := ih z hz
        exact ⟨follows_trans xc reach,active⟩
    · simp only [yes,ite_false] at hz
      obtain ⟨reach,active⟩ := ih z hz
      exact ⟨follows_trans xc reach,active⟩

def Entry.S (a : ℕ → ℝ) (v : Entry) := roll a v.s (v.stop-1-v.s)
def Entry.M (a : ℕ → ℝ) (v : Entry) := roll a v.s (v.stop-v.s)
def Entry.B (a : ℕ → ℝ) (v : Entry) := a (v.stop-1)

structure Funded (a e : ℕ → ℝ) (K floor : ℝ) (v : Entry) : Prop where
  floor_le : floor ≤ v.q
  nonempty : v.s<v.stop
  pos : 0<v.S a
  hp : 0<v.h
  small : 256*K^2*v.h ≤ v.S a
  size : v.M a ≤ K*v.B a
  chance : v.p ≤ 1/2
  fee : v.p ≤ v.S a/(8*v.q*v.h)
  take : 3*v.S a/16 ≤ roll a v.s (v.ideal-v.s)
  cap : ∀k,v.s+k<v.stop → roll e v.s k ≤ v.h*roll a v.s k

def Layout.Paid {a e : ℕ → ℝ} (K floor : ℝ) {v : Span} : Layout a e v → Prop
  | .leaf _ => True
  | .divide _ _ _ l r => l.Paid K floor ∧ r.Paid K floor
  | .quiet _ child => child.Paid K floor
  | .risky w _ child => Funded a e K floor w ∧ child.Paid K floor ∧
      (∀i,w.active i → i<w.ideal → child.hits i=[]) ∧
      (∀i,∀z∈child.hits i,z.stop<w.stop)

lemma paid_mem {a e : ℕ → ℝ} {v : Span} (T : Layout a e v) {K floor : ℝ}
    (ok : T.Paid K floor) (i : ℕ) : ∀w∈T.hits i,Funded a e K floor w := by
  induction T with
  | leaf => simp [Layout.hits]
  | divide xl xr k l r il ir =>
    intro w hw
    simp only [Layout.hits] at hw
    split at hw
    · exact il ok.1 _ hw
    · exact ir ok.2 _ hw
  | quiet xc child ih => exact ih ok
  | risky w xc child ih =>
    intro z hz
    simp only [Layout.hits] at hz
    split at hz
    · rcases List.mem_cons.mp hz with rfl|hz
      · exact ok.1
      · exact ih ok.2.1 _ hz
    · exact ih ok.2.1 _ hz

lemma sum_mono_length {a : ℕ → ℝ} (nn : ∀i,0 ≤ a i) (s : ℕ) {k l : ℕ}
    (len : k ≤ l) : roll a s k ≤ roll a s l := by
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le len
  rw [e,roll_add]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>nn _))

lemma descendant_small {a e : ℕ → ℝ} (unit : ∀i,e i=(a i)^2)
    {w z : Entry} {K floor : ℝ}
    (fw : Funded a e K floor w) (fz : Funded a e K floor z)
    (cross : follows a e w.toSpan z.toSpan)
    (proper : z.stop<w.stop)  :
    16*z.M a ≤ w.S a := by
  obtain ⟨k,hk,route,_⟩ := cross
  change w.s+k=z.s at hk
  have limit : z.stop-1+1=z.stop := by have := fz.nonempty;omega
  have idx : z.stop-1-w.s<w.stop-1-w.s := by
    have := fz.nonempty;have := fw.nonempty;omega
  have en (i:ℕ) : 0 ≤ e i := unit i ▸ sq_nonneg _
  have val : (z.B a)^2 ≤ roll e w.s (w.stop-1-w.s) := by
    unfold Entry.B roll
    have ix := Finset.mem_range.mpr idx
    have bnd := Finset.single_le_sum (f:=fun i=>e (w.s+i)) (fun i _=>en _) ix
    rw [show w.s+(z.stop-1-w.s)=z.stop-1 by have := fz.nonempty;omega,unit] at bnd
    exact bnd
  have total := fw.cap (w.stop-1-w.s) (by have := fw.nonempty;omega)
  have energy : (z.B a)^2 ≤ w.S a*w.h := by
    simpa only [Entry.S,mul_comm w.h] using val.trans total
  have t : 16*(K*z.B a)≤w.S a := by
    apply le_of_sq_le_sq _ fw.pos.le
    have g := mul_le_mul_of_nonneg_left energy (mul_nonneg (by norm_num : 0≤(256:ℝ)) (sq_nonneg K))
    have d := mul_le_mul_of_nonneg_left fw.small fw.pos.le
    nlinarith only [g,d]
  linarith only [fz.size,t]

lemma nested_gate {a e : ℕ → ℝ} (an : ∀i,0 ≤ a i) (unit : ∀i,e i=(a i)^2)
    {w z : Entry} {K floor : ℝ} (fp : 0<floor)
    (fw : Funded a e K floor w) (fz : Funded a e K floor z)
    (cross : follows a e w.toSpan z.toSpan)
    (proper : z.stop<w.stop) (later : w.ideal ≤ z.stop) :
    z.q ≤ (1-w.p)*w.q := by
  obtain ⟨k,hk,route,_⟩ := cross
  change w.s+k=z.s at hk
  have piece : roll a w.s (z.stop-w.s)=roll a w.s k+z.M a := by
    rw [show z.stop-w.s=k+(z.stop-z.s) by have := fz.nonempty;omega,roll_add,hk]
    rfl
  have before := fw.take.trans (sum_mono_length an w.s (Nat.sub_le_sub_right later w.s))
  rw [piece] at before
  have size := descendant_small unit fw fz ⟨k,hk,route,proper.le⟩ proper
  have start : w.S a/8≤roll a w.s k := by linarith only [size,before]
  exact physical_gate route (fp.trans_le fw.floor_le) fw.hp fw.fee start
    (fw.cap k (by have := fz.nonempty;omega))

def charges (xs : List Entry) := xs.map fun x=>(x.q,x.p)

lemma guaranteed {a e : ℕ → ℝ} (an : ∀i,0 ≤ a i) (unit : ∀i,e i=(a i)^2)
    {v : Span} (T : Layout a e v) {K floor : ℝ} (fp : 0<floor)
    (ok : T.Paid K floor) (i : ℕ) :
    ∀z tail,T.hits i=z::tail → Chain floor z.q (charges (z::tail)) := by
  induction T with
  | leaf => simp [Layout.hits]
  | divide xl xr k l r il ir =>
    intro z tl eq
    simp only [Layout.hits] at eq
    split at eq
    · exact il ok.1 _ _ eq
    · exact ir ok.2 _ _ eq
  | quiet xc child ih => exact ih ok
  | risky w xc child ih =>
    intro z tl eq
    simp only [Layout.hits] at eq
    split at eq
    · rename_i live
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      have wh := ok.1
      cases ct : child.hits i with
      | nil => exact .last wh.floor_le wh.chance
      | cons b bs =>
        have mem : b∈child.hits i := ct ▸ List.mem_cons_self ..
        have down := (route_mem child i b mem).1
        have take : w.ideal ≤ i := by
          by_contra! before
          have eq := ok.2.2.1 i live before
          simp [ct] at eq
        have yes := (route_mem child i b mem).2
        have nxt := nested_gate an unit fp wh (paid_mem child ok.2.1 i b mem)
          (follows_trans xc down) (ok.2.2.2 i b mem) (take.trans yes.2.2.le)
        exact .cons (by linarith only [wh.chance]) nxt (ih ok.2.1 b bs ct)
    · exact ih ok.2.1 z tl eq

end
end LogisticRenewal.PilotLedger.Snapshot
