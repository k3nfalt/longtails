import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.NominalRecursion
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.FrozenReadout
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.MajorityDuration

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif
noncomputable section

structure Eligibility (a top : ℕ → ℝ) (A : ℝ) (w : Entry) : Prop where
  before : w.s<w.stop-1
  hp : 0<w.h
  floor : A^880≤w.q
  hard : w.q*w.h≤w.S a+2*w.B a
  small : w.B a≤A^32*w.S a
  large : w.S a≤A^330*w.B a
  prob : w.p=hazard (w.S a) (w.B a) w.q w.h (top (w.stop-1))

lemma eligible {a e top : ℕ → ℝ} {A : ℝ} {v : Span} {T : Layout a e v}
    (exactT : Exact a e top A T) : ∀w∈T.chronology,Eligibility a top A w := by
  induction exactT with
  | single => simp [Layout.chronology]
  | low => simp [Layout.chronology]
  | split _ _ _ _ _ _ _ il ir =>
    intro w mem;rcases List.mem_append.mp mem with l|r
    · exact il w l
    · exact ir w r
  | quiet _ _ _ _ ih => exact ih
  | @choice s m q h cut ideal data high active sub xt snap ih =>
    intro w mem
    rcases List.mem_append.mp mem with c|c
    · exact ih w c
    · obtain rfl := List.mem_singleton.mp c
      have mp := data.nonempty
      constructor <;> simp only [Entry.S,Entry.B,span,Nat.add_succ_sub_one,Nat.add_sub_cancel_left]
      · omega
      · exact data.positive
      · exact high
      · exact data.hard.le
      · exact active.1
      · exact active.2

def Entry.debit (a : ℕ → ℝ) (w : Entry) := min (w.S a) (w.B a)/128

lemma Eligibility.odds {a top : ℕ → ℝ} {A : ℝ} {w : Entry} (g : Eligibility a top A w)
    (big : 2^20 ≤ A) (pos : ∀i,0<a i) (under : ∀i,top i≤a i) :
    0<w.p ∧ w.p≤1 ∧ 0<w.debit a ∧ w.debit a≤w.B a ∧
      A^275*(w.p*w.debit a)≤32768*w.B a ∧ w.p≤2^23/A^243 := by
  let S := w.S a
  let z := w.B a
  let H := top (w.stop-1)
  let b := MixedPilot.demand S (2*z) w.h w.q
  have sp : 0<S := roll_pos a pos w.s (Nat.sub_pos_of_lt g.before)
  have zp : 0<z := pos _
  have ha : H≤z := under _
  have den : 0<2*z-H := by linarith only [ha,zp]
  have bp : 0<b := (mul_pos (by norm_num : (0:ℝ)<256) g.hp) |> fun h=>h.trans_le (le_max_left ..)
  have one : 1≤A := by linarith only [big]
  have Ap := zero_lt_one.trans_le one
  have d := MixedPilot.dose (b:=b) sp (by linarith only [zp] : 0<2*z)
    ((pow_pos Ap 880).trans_le g.floor) g.hard le_rfl (by linarith only [bp])
  have peak : A^275*b≤16384*z := by
    have lim : S≤A^330*(2*z) := by
      have mz := g.large
      nlinarith only [mz,mul_nonneg (pow_nonneg Ap.le 330) zp.le]
    have v := MixedPilot.dose_power big (by linarith only [zp]:0<2*z) bp.le g.floor lim d
    linarith only [v,zp]
  have mn := lt_min sp zp
  have dp : 0<w.debit a := div_pos mn (by norm_num)
  have dpz : w.debit a≤z := by
    dsimp only [Entry.debit];linarith only [min_le_right S z,zp]
  have id : w.p*w.debit a=2*z*b/(2*z-H) := by
    rw [g.prob];change (_/w.debit a)*w.debit a=_;exact div_mul_cancel₀ _ dp.ne'
  have ppos : 0<w.p := pos_of_mul_pos_left (id ▸ (div_pos (by positivity) den)) dp.le
  have cash : w.p*w.debit a ≤ 2*b := by
    rw [id,div_le_iff₀ den];nlinarith only [mul_le_mul_of_nonneg_right ha bp.le]
  have bound : w.p≤512*b/(min S z) := by
    apply (le_div_iff₀ mn).mpr
    change w.p*(min S z/128)≤2*b at cash
    linarith only [cash,bp]
  have small := (reserve big sp zp g.hp bp.le g.floor g.small g.large g.hard d).1
  have pu : w.p≤1 := by
    have l := bound.trans small
    have m := one_le_pow₀ one (n:=32)
    exact l.trans ((div_le_one (by positivity : 0<32*A^32)).mpr (by linarith only [m]))
  refine ⟨ppos,pu,dp,dpz,?_,?_⟩
  · nlinarith only [peak,mul_le_mul_of_nonneg_left cash (pow_nonneg Ap.le 275)]
  · exact (le_div_iff₀ (pow_pos Ap 243)).mpr (by rw [mul_comm];exact rare_donor big sp zp peak g.small bound)

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Motif
noncomputable section

structure Draws (n : ℕ) where
  book : Fin n → ℝ
  donors : Finset ℕ
  mask : Finset ℕ

def blank (n : ℕ) : Draws n := ⟨fun _=>0,∅,∅⟩

def clockId {n : ℕ} (np : 0<n) (w : Entry) : Fin n :=
  ⟨min (w.stop-1) (n-1),lt_of_le_of_lt (min_le_right ..) (by omega)⟩

def clipped (p : ℝ) := min 1 (max 0 p)

def lottery (a : ℕ → ℝ) {n : ℕ} (np : 0<n) (w : Entry) : Switch (Draws n) where
  chance := fun _=>clipped w.p
  no := fun s=>⟨Function.update s.book (clockId np w) (s.book (clockId np w)+clipped w.p*w.debit a),s.donors,s.mask⟩
  yes := fun s=>⟨Function.update s.book (clockId np w)
    (s.book (clockId np w)-(1-clipped w.p)*w.debit a),
    insert w.stop s.donors,s.mask∪Finset.Ico (max w.cut w.s) w.stop⟩
  zero := fun _=>le_min zero_le_one (le_max_left ..)
  one := fun _=>min_le_left ..

lemma lotteryRecords (a : ℕ → ℝ) {n : ℕ} (np : 0<n) (w : Entry) :
    Switch.Records (lottery a np w) (clockId np w) Draws.book (fun _=>w.debit a) :=
  ⟨fun _=>rfl,fun _=>rfl⟩

lemma lotteryMask (a : ℕ → ℝ) {n : ℕ} (np : 0<n) (w : Entry) (s : Draws n) (i : ℕ)
    (safe : i∉s.mask) : i∉((lottery a np w).no s).mask ∧
      (¬w.active i → i∉((lottery a np w).yes s).mask) := by
  refine ⟨safe,?_⟩
  intro no m
  change i∈s.mask∪Finset.Ico _ _ at m
  have mem := Finset.mem_Ico.mp ((Finset.mem_union.mp m).resolve_left safe)
  exact no ⟨(le_max_right ..).trans mem.1,(le_max_left ..).trans mem.1,mem.2⟩

lemma exactTime {a e top : ℕ → ℝ} {A : ℝ} {v : Span} {T : Layout a e v} (t : Exact a e top A T) :
    Frozen.proper T := by
  induction t with
  | single => trivial
  | low => trivial
  | split _ _ _ _ _ _ _ l r => exact ⟨l,r⟩
  | quiet _ _ _ _ child => exact child
  | choice _ _ _ _ _ child => exact ⟨by dsimp [span];omega,child⟩

lemma clockValue {a e : ℕ → ℝ} {C : ℝ} {n : ℕ} {T : Layout a e (span 0 n C)}
    {w : Entry} (np : 0<n) (mem : w∈T.chronology) :
    (clockId np w : ℕ)=w.stop-1 := by
  have d := (follows_start (chrono_mem T _ mem)).2.2
  change w.stop≤0+n at d
  exact min_eq_left (by omega)

lemma clockUnique {a e top : ℕ → ℝ} {A C : ℝ} {n : ℕ} {T : Layout a e (span 0 n C)}
    (np : 0<n) (x : Exact a e top A T) (pay : T.Paid (1+A^330) (A^880)) (sep : T.disjoint) :
    (T.chronology.map (clockId np)).Nodup := by
  have order := Frozen.ordered T pay sep (exactTime x)
  have compare : ∀u∈T.chronology,∀v∈T.chronology,u.stop<v.stop → clockId np u≠clockId np v := by
    intro u hu v hv lt eq
    have en := eligible x _ hu
    have yes := (congrArg Fin.val eq)
    rw [clockValue np hu,clockValue np hv] at yes
    have := en.before;omega
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (l:=T.chronology) _ order
  exact fun hu hv h=>compare _ hu _ hv h

lemma priceLaw {a top : ℕ → ℝ} {A C : ℝ} {n : ℕ} {T : Layout a (fun i=>a i^2) (span 0 n C)}
    (np : 0<n) (big : 2^20≤A) (cap : C≤2^85*A^894) (x : Exact a (fun i=>a i^2) top A T)
    (pay : T.Paid (1+A^330) (A^880)) (sep : T.disjoint) (pos : ∀i,0<a i) (under : ∀i,top i≤a i)
    (weight : Fin n → ℝ) (wn : ∀j,0≤weight j) (energy : Frozen.square weight (fun i=>a i) ≤ 3*C) :
    let key := clockId np
    let move := lottery a np
    let t := Frozen.angular T.chronology key move Draws.book weight (fun i=>a i)
      (by linarith only [big] : 0<A)
    (∀e∈T.chronology,Switch.VarianceBound t.scale t.score (move e) (t.variance (move e))) ∧
    t.cost (T.chronology.map move) ≤ Real.exp (-(2*A^240)) := by
  intro key move t
  have odds w (hw:w∈T.chronology) := (eligible x _ hw).odds big pos under
  have chance w (hw:w∈T.chronology) (s:Draws n) : (move w).chance s=w.p := by
    change clipped w.p=w.p
    rw [clipped,max_eq_right (odds w hw).1.le,min_eq_right (odds w hw).2.1]
  have id w (hw:w∈T.chronology) : a (key w : ℕ)=w.B a := by
    rw [show (key w:ℕ)=w.stop-1 from clockValue np hw];rfl
  apply Frozen.tape (d:=fun w _=>w.debit a) big cap wn (fun i=>(pos _).le) energy
    (fun w _=>lotteryRecords ..) _ _ _ (clockUnique np x pay sep)
  · intro w hw s
    rw [id w hw];exact ⟨(odds w hw).2.2.1.le,(odds w hw).2.2.2.1⟩
  · intro w hw s
    rw [chance w hw,id w hw];exact (odds w hw).2.2.2.2.1
  · apply Frozen.distinct_key (blank n) (d:=fun w _=>w.debit a) (book:=Draws.book)
      (fun w _=>lotteryRecords ..)
    intro w hw
    rw [chance w hw]
    exact mul_pos (odds w hw).1 (odds w hw).2.2.1

end
end LogisticRenewal.PilotLedger.Snapshot
