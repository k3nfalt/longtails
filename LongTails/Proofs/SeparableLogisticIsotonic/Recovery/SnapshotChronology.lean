import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SnapshotTree

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section

lemma Route.weaker {a e : ℕ → ℝ} {s n : ℕ} {q r : ℝ}
    (x : Route a e s q n r) : r  ≤  q := by
  induction x with
  | start => rfl
  | right pre ep cost ih =>
    exact (cost.trans (sub_le_self _ (div_nonneg (sq_nonneg _) ep.le))).trans ih

lemma follows_start {a e : ℕ → ℝ} {v w : Span} (u : follows a e v w) :
    v.s  ≤  w.s ∧ w.q  ≤  v.q ∧ w.stop  ≤  v.stop := by
  obtain ⟨k,start,route,stop⟩ := u
  exact ⟨by omega,route.weaker,stop⟩

def Layout.chronology {a e : ℕ → ℝ} {v : Span} : Layout a e v → List Entry
  | .leaf _ => []
  | .divide _ _ _ l r => l.chronology ++ r.chronology
  | .quiet _ t => t.chronology
  | .risky w _ t => t.chronology ++ [w]

def Layout.disjoint {a e : ℕ → ℝ} {v : Span} : Layout a e v → Prop
  | .leaf _ => True
  | @Layout.divide _ _ _ x y _ _ k l r => x.stop  ≤  k ∧ k  ≤  y.s ∧ l.disjoint ∧ r.disjoint
  | .quiet _ t => t.disjoint
  | .risky _ _ t => t.disjoint

lemma chrono_mem {a e : ℕ → ℝ} {v : Span} (T : Layout a e v) :
    ∀u∈T.chronology, follows a e v u.toSpan := by
  induction T with
  | leaf => simp [Layout.chronology]
  | divide xl xr k l r il ir =>
    intro u hu
    rcases List.mem_append.mp hu with hl|hr
    · exact follows_trans xl (il _ hl)
    · exact follows_trans xr (ir _ hr)
  | quiet xc t ih =>
    intro u hu
    exact follows_trans xc (ih _ hu)
  | risky w xc t ih =>
    intro u hu
    rcases List.mem_append.mp hu with ht|hw
    · exact follows_trans xc (ih _ ht)
    · obtain rfl := List.mem_singleton.mp hw
      exact follows_refl ..

def actualGate (w : Entry) (i : ℕ) : ℝ := if w.active i then 1-w.p else 1

lemma no_risk {a e : ℕ → ℝ} {v : Span} (T : Layout a e v) (i : ℕ)
    (outside : (i<v.s) ∨ (v.stop ≤ i)) :
    (T.chronology.map (fun w=>actualGate w i)).prod=1 := by
  apply List.prod_eq_one
  intro f hf
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
  have facts := follows_start (chrono_mem T _ hw)
  change v.s ≤ w.s ∧ w.q ≤ v.q ∧ w.stop ≤ v.stop at facts
  have no : ¬w.active i := by
    intro h
    obtain ⟨ls,_,st⟩ := h
    rcases outside with o|o <;> omega
  simp [actualGate,no]

lemma all_ancestors {a e : ℕ → ℝ} {v : Span} (T : Layout a e v) (i : ℕ)
    (sep : T.disjoint) :
    (T.chronology.map (fun w=>actualGate w i)).prod = gates (charges (T.hits i)) := by
  induction T with
  | leaf => rfl
  | divide xl xr k l r il ir =>
    simp only [Layout.chronology,List.map_append,List.prod_append,Layout.hits]
    split
    · rename_i before
      rw [no_risk r i (Or.inl (before.trans_le sep.2.1)),mul_one]
      exact il sep.2.2.1
    · rename_i past
      rw [no_risk l i (Or.inr (sep.1.trans (le_of_not_gt past))),one_mul]
      exact ir sep.2.2.2
  | quiet xc t ih => exact ih sep
  | risky w xc t ih =>
    simp only [Layout.chronology,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,Layout.hits,ih sep]
    by_cases active : w.active i <;> simp [active,charges,gates,mul_comm,actualGate]

lemma fraction {a e : ℕ → ℝ} (an : ∀i,0  ≤  a i) (unit : ∀i,e i=(a i)^2)
    {v : Span} (T : Layout a e v) {K floor C : ℝ} (fp : 0<floor)
    (cap : v.q  ≤  C) (root : floor  ≤  v.q) (ok : T.Paid K floor) (sep : T.disjoint)
    (i : ℕ) :
    floor/(2*C)  ≤  (T.chronology.map (fun w=>actualGate w i)).prod := by
  have cp := fp.trans_le (root.trans cap)
  rw [all_ancestors T i sep,div_le_iff₀ (by positivity)]
  cases eq : T.hits i with
  | nil => simp [charges,gates];linarith only [root,cap,fp]
  | cons w ws =>
    obtain ⟨nn,room⟩ := survival fp (guaranteed an unit T fp ok i w ws eq)
    have src := (route_mem T i w (eq ▸ List.mem_cons_self ..)).1
    have under := (follows_start src).2.1.trans cap
    nlinarith only [room,mul_le_mul_of_nonneg_right under nn]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
open LogisticRenewal.Motif
noncomputable section

def Layout.terminalCells {a e : ℕ  →  ℝ} {v : Span} : Layout a e v  →  List Span
  | .leaf w => [w]
  | .divide _ _ _ l r => l.terminalCells ++ r.terminalCells
  | .quiet _ t => t.terminalCells
  | .risky _ _ t => t.terminalCells

lemma terminal_member {a e : ℕ  →  ℝ} {v : Span} (T : Layout a e v) :
    ∀w∈T.terminalCells,follows a e v w := by
  induction T with
  | leaf => simpa only [Layout.terminalCells,List.mem_singleton,forall_eq] using follows_refl ..
  | divide xl xr k l r il ir =>
    intro w hw
    rcases List.mem_append.mp hw with hl|hr
    · exact follows_trans xl (il _ hl)
    · exact follows_trans xr (ir _ hr)
  | quiet xc t ih => intro u hu;exact follows_trans xc (ih _ hu)
  | risky w xc t ih => intro u hu;exact follows_trans xc (ih _ hu)

lemma around {a e : ℕ  →  ℝ} {v : Span} (T : Layout a e v) (sep : T.disjoint)
    {L : Span} (leaf : L∈T.terminalCells) {i : ℕ} (origin : L.s ≤ i) (stop : i<L.stop) :
    ∀z∈T.hits i,L.stop ≤ z.stop ∧ z.s ≤ L.s := by
  induction T with
  | leaf => simp [Layout.hits]
  | @divide v x y xl xr k l r il ir =>
    intro z hz
    rcases List.mem_append.mp leaf with hl|hr
    · have w := (follows_start (terminal_member l _ hl)).2.2
      have ik := stop.trans_le (w.trans sep.1)
      simp only [Layout.hits,ik,ite_true] at hz
      exact il sep.2.2.1 hl _ hz
    · have w := (follows_start (terminal_member r _ hr)).1
      have ik : ¬i<k := not_lt.mpr (sep.2.1.trans (w.trans origin))
      simp only [Layout.hits,ik,ite_false] at hz
      exact ir sep.2.2.2 hr _ hz
  | quiet xc t ih => exact ih sep leaf
  | risky w xc t ih =>
    intro z hz
    simp only [Layout.hits] at hz
    split at hz
    · rcases List.mem_cons.mp hz with rfl|ht
      · have g := follows_start (follows_trans xc (terminal_member t _ leaf))
        exact ⟨g.2.2,g.1⟩
      · exact ih sep leaf _ ht
    · exact ih sep leaf _ hz

lemma integral_inclusion {a : ℕ → ℝ} (an : ∀i,0 ≤ a i) {s k l t : ℕ}
    (start : s ≤ k) (endAt : l ≤ t) (span : k ≤ l) :
    roll a k (l-k) ≤ roll a s (t-s) := by
  have x := sum_mono_length an s (show (k-s)+(l-k) ≤ t-s by omega)
  rw [roll_add,show s+(k-s)=k by omega] at x
  have y : 0 ≤ roll a s (k-s) := Finset.sum_nonneg (fun j _=>an _)
  linarith only [x,y]

lemma early_terminal {a e : ℕ → ℝ} {w : Entry} {child : Span} (T : Layout a e child)
    {K floor : ℝ} (an : ∀i,0 ≤ a i) (unit : ∀i,e i=(a i)^2)
    (fw : Funded a e K floor w) (ok : T.Paid K floor) (sep : T.disjoint)
    (edge : follows a e w.toSpan child) (smaller : ∀i,∀z∈T.hits i,z.stop<w.stop)
    {L : Span} (saved : L∈T.terminalCells)
    (start : L.s=w.cut) (cross : w.ideal ≤ L.stop)
    (original : w.S a/4 ≤ roll a w.s (w.ideal-w.s))
    (small : roll a w.s (L.s-w.s)<3*w.S a/16) :
    ∀i,w.active i → i<w.ideal → T.hits i=[] := by
  have loc := follows_start (follows_trans edge (terminal_member T _ saved))
  change w.s ≤ L.s ∧ _ at loc
  intro i alive early
  have il : L.s ≤ i := start ▸ alive.2.1
  have ir := early.trans_le cross
  by_contra! hn
  obtain ⟨z,zmem⟩ := List.exists_mem_of_ne_nil _ hn
  have incl := around T sep saved il ir _ zmem
  have tiny := descendant_small unit fw (paid_mem T ok i _ zmem)
    (follows_trans edge (route_mem T i _ zmem).1) (smaller i _ zmem)
  have len : roll a L.s (L.stop-L.s) ≤ z.M a :=
    integral_inclusion an incl.2 incl.1 (il.trans ir.le)
  have all := sum_mono_length an w.s (Nat.sub_le_sub_right cross w.s)
  rw [show L.stop-w.s=(L.s-w.s)+(L.stop-L.s) by omega,roll_add,
    show w.s+(L.s-w.s)=L.s by omega] at all
  linarith only [all,original,small,tiny,len]

end
end LogisticRenewal.PilotLedger.Snapshot
