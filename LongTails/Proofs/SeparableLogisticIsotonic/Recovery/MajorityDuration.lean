import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.FrozenReadout
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SnapshotEdges

namespace LogisticRenewal.PilotLedger.Snapshot
open LogisticRenewal.Motif
noncomputable section

lemma rare_donor {A S a b p : ℝ} (large : 2^20 ≤ A) (sp : 0<S) (ap : 0<a)
    (effective : A^275*b ≤ 16384*a) (small : a ≤ A^32*S)
    (chance : p ≤ 512*b/min S a) : A^243*p ≤ 2^23 := by
  have one : 1 ≤ A := by linarith only [large]
  have pos := zero_lt_one.trans_le one
  have mpos := lt_min sp ap
  have m : a ≤ A^32*min S a := by
    rcases le_total S a with le|le
    · simpa [min_eq_left le] using small
    · rw [min_eq_right le];exact le_mul_of_one_le_left ap.le (one_le_pow₀ one)
  have cost := (le_div_iff₀ mpos).mp chance
  apply le_of_mul_le_mul_right (a:=A^32*min S a) _ (mul_pos (pow_pos pos _) mpos)
  nlinarith only [mul_le_mul_of_nonneg_left cost (pow_nonneg pos.le 275),effective,m]

lemma rent_step {A S q h a : ℝ} (large : 2^20 ≤ A) (sp : 0<S) (hp : 0<h)
    (low : A^880 ≤ q) (small : a ≤ A^32*S) (hard : q*h ≤ S+2*a) :
    (A^848/24)*h ≤ S/8 := by
  have one : 1 ≤ A := by linarith only [large]
  have pos := zero_lt_one.trans_le one
  have le := mul_le_mul_of_nonneg_right low hp.le
  have tiny := mul_le_mul_of_nonneg_right (one_le_pow₀ one (n:=32)) sp.le
  apply le_of_mul_le_mul_left (a:=A^32) _ (pow_pos pos 32)
  nlinarith only [le,small,hard,tiny]

lemma pair_fee {a e : ℕ → ℝ} (an : ∀i,0 ≤ a i) (unit : ∀i,e i=(a i)^2)
    {w z : Entry} {K floor gap : ℝ} (wh : Funded a e K floor w)
    (zh : Funded a e K floor z) (cross : follows a e w.toSpan z.toSpan)
    (strict : z.stop<w.stop) (after : w.ideal ≤ z.stop)
    (charge : gap*w.h ≤ w.S a/8) : gap+z.q ≤ w.q := by
  have tiny := descendant_small unit wh zh cross strict
  obtain ⟨k,hk,route,_⟩ := cross
  change w.s+k=z.s at hk
  have stopped : roll a w.s (z.stop-w.s)=roll a w.s k+z.M a := by
    rw [show z.stop-w.s=k+(z.stop-z.s) by have := zh.nonempty;omega,roll_add,hk];rfl
  have must := wh.take.trans (sum_mono_length an w.s (Nat.sub_le_sub_right after w.s))
  rw [stopped] at must
  have near : gap*w.h ≤ roll a w.s k := by linarith only [tiny,must,charge]
  have pooled := elapsed_payment route w.h
  have cap := wh.cap k (by have := zh.nonempty;omega)
  apply le_of_mul_le_mul_right (a:=w.h) _ wh.hp
  apply le_of_mul_le_mul_right (a:=w.h) _ wh.hp
  nlinarith only [pooled,cap,mul_le_mul_of_nonneg_right near wh.hp.le]

def Layout.robust {a e : ℕ → ℝ} {v : Span} (T : Layout a e v) (floor K gap : ℝ) :=
    T.Paid K floor ∧ ∀w∈T.chronology,gap*w.h ≤ w.S a/8

lemma sparse_hits {a e : ℕ → ℝ} (an : ∀i,0 ≤ a i) (unit : ∀i,e i=(a i)^2)
    {v : Span} (T : Layout a e v) {K floor gap : ℝ} (ok : T.robust floor K gap) (i : ℕ) :
    ∀z tail,T.hits i=z::tail  →  gap*tail.length+floor ≤ z.q := by
  induction T with
  | leaf => simp [Layout.hits]
  | divide xl xr k l r il ir =>
    intro z tl eq
    simp only [Layout.hits] at eq
    split at eq
    · exact il ⟨ok.1.1,fun x hx=>ok.2 x (List.mem_append_left _ hx)⟩ _ _ eq
    · exact ir ⟨ok.1.2,fun x hx=>ok.2 x (List.mem_append_right _ hx)⟩ _ _ eq
  | quiet xc t ih => exact ih ok
  | risky w xc t ih =>
    intro z tl eq
    have good : t.robust floor K gap := ⟨ok.1.2.1,fun x hx=>ok.2 x (List.mem_append_left _ hx)⟩
    simp only [Layout.hits] at eq
    split at eq
    · rename_i live
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      cases eq : t.hits i with
      | nil => simpa using ok.1.1.floor_le
      | cons b bs =>
        have mem : b∈t.hits i := eq ▸ List.mem_cons_self ..
        have before : w.ideal ≤ i := by
          by_contra! h
          have no := ok.1.2.2.1 i live h
          simp [eq] at no
        obtain ⟨reach,atT⟩ := route_mem t i b mem
        have fee := pair_fee an unit ok.1.1 (paid_mem t good.1 i b mem)
          (follows_trans xc reach) (ok.1.2.2.2 i b mem) (before.trans atT.2.2.le)
          (ok.2 w (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
        have rest := ih good b bs eq
        simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith only [fee,rest]
    · exact ih good _ _ eq

lemma charge_prod (xs : List Entry) (p : ℝ) (pn : 0 ≤ p)
    (each : ∀w∈xs,0 ≤ w.p ∧ w.p ≤ p ∧ w.p ≤ 1) :
    1-xs.length*p ≤ gates (charges xs) := by
  induction xs with
  | nil => simp [gates,charges]
  | cons w t ih =>
    have h := each w (List.mem_cons_self ..)
    have rest := ih (fun z hz=>each z (List.mem_cons_of_mem _ hz))
    have mult := mul_le_mul_of_nonneg_left rest (by linarith only [h.2.2] : 0 ≤ 1-w.p)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,charges,List.map_cons,gates]
    change _ ≤ (1-w.p)*gates (charges t)
    nlinarith only [mult,h.2.1,mul_nonneg (mul_nonneg (Nat.cast_nonneg t.length) pn) h.1]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open Frozen
noncomputable section

lemma in_chronology {a e : ℕ → ℝ} {v : Span} (T : Layout a e v) (i : ℕ) :
    ∀w∈T.hits i,w∈T.chronology := by
  induction T with
  | leaf => simp [Layout.hits]
  | divide xl xr k l r il ir =>
    intro w hw;simp only [Layout.hits] at hw
    split at hw
    · exact List.mem_append_left _ (il _ hw)
    · exact List.mem_append_right _ (ir _ hw)
  | quiet xc t ih => exact ih
  | risky x xc t ih =>
    intro w hw;simp only [Layout.hits] at hw
    split at hw
    · rcases List.mem_cons.mp hw with rfl|hw
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · exact List.mem_append_left _ (ih _ hw)
    · exact List.mem_append_left _ (ih _ hw)

lemma plenty {a e : ℕ → ℝ} (an : ∀i,0 ≤ a i) (unit : ∀i,e i=(a i)^2)
    {v : Span} (T : Layout a e v) {K A : ℝ} (big : 2^20 ≤ A)
    (ok : T.robust (A^880) K (A^848/24)) (sep : T.disjoint)
    (cost : v.q ≤ 2^85*A^894)
    (chance : ∀w∈T.chronology,0 ≤ w.p ∧ A^243*w.p ≤ 2^23) (i : ℕ) :
    3/4 ≤ (T.chronology.map (fun w=>actualGate w i)).prod := by
  have one : 1 ≤ A := by linarith only [big]
  have ap := zero_lt_one.trans_le one
  let P := 2^23/A^243
  have pos : 0 ≤ P := by dsimp [P];positivity
  have freq : ∀w∈T.hits i,0 ≤ w.p ∧ w.p ≤ P ∧ w.p ≤ 1 := by
    intro w hw
    have valid:=paid_mem T ok.1 i w hw
    have source := in_chronology T i w hw
    have step := chance w source
    exact ⟨step.1,(le_div_iff₀ (pow_pos ap _)).mpr (by linarith only [step.2,mul_comm (A^243) w.p]),by linarith only [valid.chance]⟩
  have low := charge_prod (T.hits i) P pos freq
  rw [all_ancestors T i sep]
  apply le_trans _ low
  cases eq : T.hits i with
  | nil => norm_num
  | cons w tail =>
    have mem : w∈T.hits i := eq ▸ List.mem_cons_self ..
    have r := (follows_start (route_mem T i w mem).1).2.1.trans cost
    have gap := sparse_hits an unit T ok i w tail eq
    have mass : A^848*tail.length ≤ 24*(2^85*A^894) := by
      nlinarith only [gap,r,pow_nonneg ap.le 880]
    have ratio : (tail.length:ℝ) ≤ 24*2^85*A^46 := by
      apply le_of_mul_le_mul_left (a:=A^848) _ (pow_pos ap _)
      nlinarith only [mass]
    have a : (2^23:ℝ)*(1+24*2^85) ≤ A^10 := by
      have pow:=pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)^20) big 10
      norm_num at pow ⊢;linarith only [pow]
    have upper := mul_le_mul_of_nonneg_right a (pow_nonneg ap.le 46)
    have slack : 4*A^56 ≤ A^243 := by
      have w:=mul_le_mul_of_nonneg_right (show 4 ≤ A by linarith only [big]) (pow_nonneg ap.le 56)
      have up:A^57 ≤ A^243:=pow_le_pow_right₀ one (by decide)
      nlinarith only [w,up]
    have result : (tail.length+1:ℝ)*P ≤ 1/4 := by
      dsimp [P];rw [←mul_div_assoc,div_le_iff₀ (pow_pos ap _)]
      nlinarith only [ratio,upper,slack,one_le_pow₀ one (n:=46)]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [result]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open Switch

lemma fractionDuration {S J : Type*} {a e : ℕ → ℝ} {v : Span} (T : Layout a e v)
    {share loss : ℝ}
    (keep : ∀i,share+loss≤(T.chronology.map (fun w=>actualGate w i)).prod)
    (initial : S) (move : Entry → Switch S) (mask : S → Finset ℕ) (empty : mask initial=∅)
    (fixed : ∀x∈T.chronology,∀s,(move x).chance s=x.p)
    (reject : ∀x∈T.chronology,∀i s,i∉mask s → i∉mask ((move x).no s))
    (accept : ∀x∈T.chronology,∀i s,i∉mask s → ¬x.active i → i∉mask ((move x).yes s))
    (n : ℕ) (hist : S → ℕ → List ℕ) (edits : S → ℕ → Edit)
    (cuts : ℕ → Finset J) (test : J → Switch.Query S)
    (var : ∀i<n,∀j∈cuts i,∀x∈T.chronology,
      Switch.VarianceBound (test j).scale (test j).score (move x) ((test j).variance (move x)))
    (rare : ∀i<n,(∑j∈cuts i,(test j).cost (T.chronology.map move)) ≤
      loss)
    (correct : ∀y,Switch.Realized (T.chronology.map move) initial y →
      ∀j<n,(edits y j).correct (hist y) j)
    (except : ∀y,Switch.Realized (T.chronology.map move) initial y →
      ∀i<n,i∉mask y → (∀j∈cuts i,(test j).hit initial y=0) → ∀j<n,(edits y j).preserves i j) :
    ∃y,Switch.Realized (T.chronology.map move) initial y ∧
      (n:ℝ)*share ≤ ((hist y n).length:ℝ) := by
  classical
  let ks := T.chronology.map move
  let debt (i:ℕ) (y:S) := ∑j∈cuts i,(test j).hit initial y
  let f (y:S) := ∑i∈Finset.range n,(unbanned (mask y) i-debt i y)
  have term (i:ℕ) (hi:i<n) :
      share ≤ Switch.execute ks (fun y=>unbanned (mask y) i-debt i y) initial := by
    have dn := dated T.chronology move i (fun y=>unbanned (mask y) i)
      (fun w hw=>by
        by_cases act : w.active i
        · simp [actualGate,act,←fixed w hw initial,(move w).one initial]
        · simp [actualGate,act])
      (fun w hw=> mark_gate (move w) mask (fixed w hw) (reject w hw i) (accept w hw i)) initial
    simp [empty,unbanned] at dn
    have hard := (keep i).trans dn
    have prob : Switch.execute ks (debt i) initial ≤ ∑j∈cuts i,(test j).cost ks := by
      unfold debt
      rw [Switch.run_sum]
      apply Finset.sum_le_sum
      intro j hj
      apply Switch.Query.rare
      intro k hk
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      exact var i hi j hj x hx
    change share+loss≤ Switch.execute ks (fun y=>unbanned (mask y) i) initial at hard
    have loss' := prob.trans (rare i hi)
    have bound : share ≤ Switch.execute ks (fun y=>unbanned (mask y) i) initial-Switch.execute ks (debt i) initial := by linarith only [hard,loss']
    have eq : (fun y=>unbanned (mask y) i-debt i y)=
        (fun y=>unbanned (mask y) i+(-1:ℝ)*debt i y) := by funext y;ring
    rw [eq,Switch.run_add,Switch.run_scale]
    simpa only [ks,unbanned,neg_one_mul,sub_eq_add_neg] using bound
  have total : (n:ℝ)*share ≤ Switch.execute ks f initial := by
    unfold f
    rw [Switch.run_sum]
    simpa [Finset.sum_const,div_eq_mul_inv] using
      Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>term i (Finset.mem_range.mp hi))
  obtain ⟨y,real,price⟩ := Switch.run_witness ks f initial
  refine ⟨y,real,(total.trans price).trans ?_⟩
  let kept := (Finset.range n).filter (fun i=>i∈hist y n)
  have incl : kept⊆(hist y n).toFinset := by intro i hi;exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  have len := (Finset.card_le_card incl).trans (List.toFinset_card_le ..)
  apply le_trans _ (Nat.cast_le.mpr len)
  have hitnn (j:J) : 0 ≤ (test j).hit initial y := by unfold Switch.Query.hit;split <;> norm_num
  have cover (i:ℕ) (hi:i<n) :
      unbanned (mask y) i-debt i y  ≤  if i∈hist y n then (1:ℝ) else 0 := by
    have nn : 0 ≤ debt i y := Finset.sum_nonneg (fun j _=>hitnn j)
    by_cases bad : i∈mask y
    · simp only [unbanned,bad,ite_true,zero_sub];split <;> linarith only [nn]
    · simp only [unbanned,bad,ite_false]
      by_cases catastrophic : ∃j∈cuts i,(test j).hit initial y≠0
      · obtain ⟨j,hj,hit⟩ := catastrophic
        have ge : 1 ≤ (test j).hit initial y := by
          unfold Switch.Query.hit at hit ⊢
          split at hit <;> simp_all
        have high := ge.trans (Finset.single_le_sum (f:=fun j=>(test j).hit initial y) (fun j _=>hitnn j) hj)
        change 1 ≤ debt i y at high
        split <;> linarith only [high]
      · push Not at catastrophic
        have haveid := retained_id _ _ hi (correct y real) (except y real i hi bad catastrophic)
        simp [haveid,nn]
  have b := Finset.sum_le_sum (s:=Finset.range n) (fun i hi=>cover i (Finset.mem_range.mp hi))
  simpa [f,kept,Finset.sum_boole] using b


lemma majorityDuration {S J : Type*} {a e : ℕ → ℝ} {v : Span} (T : Layout a e v)
    {K A : ℝ} (big : 2^20 ≤ A) (cap : v.q≤2^85*A^894)
    (raw : ∀i,0≤a i) (unit : ∀i,e i=(a i)^2)
    (fund : T.robust (A^880) K (A^848/24)) (sep : T.disjoint)
    (chance : ∀w∈T.chronology,0≤w.p ∧ A^243*w.p≤2^23)
    (initial : S) (move : Entry → Switch S) (mask : S → Finset ℕ) (empty : mask initial=∅)
    (fixed : ∀x∈T.chronology,∀s,(move x).chance s=x.p)
    (reject : ∀x∈T.chronology,∀i s,i∉mask s → i∉mask ((move x).no s))
    (accept : ∀x∈T.chronology,∀i s,i∉mask s → ¬x.active i → i∉mask ((move x).yes s))
    (n : ℕ) (hist : S → ℕ → List ℕ) (edits : S → ℕ → Edit)
    (cuts : ℕ → Finset J) (test : J → Switch.Query S)
    (var : ∀i<n,∀j∈cuts i,∀x∈T.chronology,
      Switch.VarianceBound (test j).scale (test j).score (move x) ((test j).variance (move x)))
    (rare : ∀i<n,(∑j∈cuts i,(test j).cost (T.chronology.map move)) ≤
      A^3000*Real.exp (-(A^240)))
    (correct : ∀y,Switch.Realized (T.chronology.map move) initial y →
      ∀j<n,(edits y j).correct (hist y) j)
    (except : ∀y,Switch.Realized (T.chronology.map move) initial y →
      ∀i<n,i∉mask y → (∀j∈cuts i,(test j).hit initial y=0) → ∀j<n,(edits y j).preserves i j) :
    ∃y,Switch.Realized (T.chronology.map move) initial y ∧
      (n:ℝ)* (1/2:ℝ) ≤ ((hist y n).length:ℝ) := by
  apply fractionDuration T _ initial move mask empty fixed reject accept n hist edits cuts test var rare correct except
  intro i
  have h := plenty raw unit T big fund sep cap chance i
  have pos : 0<A := by linarith only [big]
  have a64 : 4≤A^64 := by
    have b:=pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) (show (2:ℝ)≤A by linarith only [big]) 64
    linarith only [b]
  have rem := (log_suppression big).trans ((div_le_iff₀ (pow_pos pos _)).mpr (by linarith only [a64]) : 1/A^64≤1/4)
  linarith only [h,rem]

end
end LogisticRenewal.PilotLedger.Snapshot
