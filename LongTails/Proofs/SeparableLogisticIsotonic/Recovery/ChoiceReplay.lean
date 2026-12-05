import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.PhysicalDraws

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section

private lemma differentStop {n : ℕ} {np : 0<n} {v w : Entry}
    (ne : clockId np v ≠ clockId np w) : v.stop ≠ w.stop := by
  intro eq
  apply ne
  apply Fin.ext
  change min (v.stop-1) (n-1)=min (w.stop-1) (n-1)
  rw [eq]

lemma unspentStop (a : ℕ→ℝ) {n : ℕ} (np : 0<n) (ws : List Entry)
    (z : ℕ) {s y : Draws n} (absent : ∀v∈ws,z≠v.stop)
    (run : Switch.Realized (ws.map (lottery a np)) s y) :
    z∈y.donors ↔ z∈s.donors := by
  induction ws generalizing s y with
  | nil => cases run; rfl
  | cons v ws ih =>
    have skip := absent v List.mem_cons_self
    have rest : ∀u∈ws,z≠u.stop := fun u hu=>absent u (List.mem_cons_of_mem _ hu)
    cases run with
    | yes _ more =>
      rw [ih rest more]
      change z∈insert v.stop s.donors ↔ _
      simp [skip]
    | no _ more => exact ih (s:=(lottery a np v).no s) rest more

lemma unspentKey (a : ℕ→ℝ) {n : ℕ} (np : 0<n) (ws : List Entry)
    (k : Fin n) {s y : Draws n} (absent : ∀v∈ws,k≠clockId np v)
    (run : Switch.Realized (ws.map (lottery a np)) s y) :
    y.book k=s.book k := by
  induction ws generalizing s y with
  | nil => cases run; rfl
  | cons v ws ih =>
    have skip := absent v List.mem_cons_self
    have rest : ∀u∈ws,k≠clockId np u := fun u hu=>absent u (List.mem_cons_of_mem _ hu)
    cases run with
    | yes _ more => rw [ih rest more];exact Function.update_of_ne skip _ _
    | no _ more => rw [ih rest more];exact Function.update_of_ne skip _ _

lemma maskGrows (a : ℕ→ℝ) {n : ℕ} (np : 0<n) (ws : List Entry) {s y : Draws n}
    (run : Switch.Realized (ws.map (lottery a np)) s y) : s.mask⊆y.mask := by
  induction ws generalizing s y with
  | nil => cases run; exact fun _ h=>h
  | cons v ws ih =>
    cases run with
    | yes _ more => exact Finset.subset_union_left.trans (ih more)
    | no _ more => exact ih (s:=(lottery a np v).no s) more

lemma birthReadout (a : ℕ→ℝ) {n : ℕ} (np : 0<n) (ws : List Entry) {s y : Draws n}
    (keys : (ws.map (clockId np)).Nodup)
    (fresh : ∀v∈ws,v.stop∉s.donors)
    (run : Switch.Realized (ws.map (lottery a np)) s y) (w : Entry) (mem : w∈ws) :
    y.book (clockId np w)=s.book (clockId np w)+clipped w.p*w.debit a-
        (if w.stop∈y.donors then w.debit a else 0) ∧
      (w.stop∈y.donors → ∀i,w.active i → i∈y.mask) := by
  induction ws generalizing s y with
  | nil => simp at mem
  | cons v ws ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp keys
    have ne : ∀u∈ws,clockId np v≠clockId np u := by
      intro u hu eq
      exact head (List.mem_map.mpr ⟨u,hu,eq.symm⟩)
    have left : ∀u∈ws,v.stop≠u.stop := fun u hu=>differentStop (ne u hu)
    have freshTail : ∀u∈ws,u.stop∉s.donors := fun u hu=>fresh u (List.mem_cons_of_mem _ hu)
    rcases List.mem_cons.mp mem with eq|mem
    · subst w
      cases run with
      | yes _ more =>
        have k := unspentKey a np ws _ ne more
        have h := unspentStop a np ws _ left more
        have j : v.stop∈y.donors := h.mpr (Finset.mem_insert_self ..)
        have endk : y.book (clockId np v)=s.book (clockId np v)-(1-clipped v.p)*v.debit a := by
          rw [k]; exact Function.update_self ..
        refine ⟨by simp only [endk,j,ite_true];ring,?_⟩
        intro _ i hi
        apply maskGrows a np ws more
        apply Finset.mem_union_right
        exact Finset.mem_Ico.mpr ⟨max_le hi.2.1 hi.1,hi.2.2⟩
      | no _ more =>
        have k := unspentKey a np ws _ ne more
        have h := unspentStop a np ws _ left more
        have j : v.stop∉y.donors := fun bad=>fresh _ List.mem_cons_self (h.mp bad)
        refine ⟨?_,fun bad=>(j bad).elim⟩
        simp only [j,ite_false,sub_zero];rw [k];exact Function.update_self ..
    · have diff := (ne w mem).symm
      cases run with
      | yes _ more =>
        have ft : ∀u∈ws,u.stop∉((lottery a np v).yes s).donors := by
          intro u hu
          change u.stop∉insert v.stop s.donors
          simp [(left u hu).symm,freshTail u hu]
        obtain ⟨book,mask⟩ := ih tail ft more mem
        exact ⟨by rw [book];rw [show ((lottery a np v).yes s).book (clockId np w)=_ from
          Function.update_of_ne diff _ _],mask⟩
      | no _ more =>
        obtain ⟨book,mask⟩ := ih (s:=(lottery a np v).no s) tail freshTail more mem
        exact ⟨by rw [book];rw [show ((lottery a np v).no s).book (clockId np w)=_ from
          Function.update_of_ne diff _ _],mask⟩

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section

def readChoice (a : ℕ→ℝ) {n : ℕ} (np : 0<n) (D : Finset ℕ)
    (s : Draws n) (w : Entry) :=
  if w.stop∈D then (lottery a np w).yes s else (lottery a np w).no s

lemma replayChoices (a : ℕ→ℝ) {n : ℕ} (np : 0<n) (ws : List Entry) {s y : Draws n}
    (keys : (ws.map (clockId np)).Nodup) (fresh : ∀v∈ws,v.stop∉s.donors)
    (run : Switch.Realized (ws.map (lottery a np)) s y) :
    ws.foldl (readChoice a np y.donors) s=y := by
  induction ws generalizing s y with
  | nil => cases run;rfl
  | cons v ws ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp keys
    have skip : ∀u∈ws,v.stop≠u.stop := by
      intro u hu eq
      apply head
      apply List.mem_map.mpr
      refine ⟨u,hu,Fin.ext ?_⟩
      change min (u.stop-1) (n-1)=min (v.stop-1) (n-1)
      rw [eq]
    have ft : ∀u∈ws,u.stop∉s.donors := fun u hu=>fresh u (List.mem_cons_of_mem _ hu)
    cases run with
    | yes _ more =>
      have h := unspentStop a np ws _ skip more
      have used := h.mpr (Finset.mem_insert_self ..)
      have fty : ∀u∈ws,u.stop∉((lottery a np v).yes s).donors := by
        intro u hu;change u.stop∉insert v.stop s.donors;simp [(skip u hu).symm,ft u hu]
      simpa only [List.foldl_cons,readChoice,used,ite_true] using ih tail fty more
    | no _ more =>
      have h := unspentStop a np ws _ skip more
      have unused : v.stop∉y.donors := fun bad=>fresh _ List.mem_cons_self (h.mp bad)
      simpa only [List.foldl_cons,readChoice,unused,ite_false] using
        ih (s:=(lottery a np v).no s) tail ft more

lemma prefixChoices (a : ℕ→ℝ) {n : ℕ} (np : 0<n) (ws : List Entry) (s : Draws n)
    (D E : Finset ℕ) (past : ∀w∈ws,w.stop∈D ↔ w.stop∈E) :
    ws.foldl (readChoice a np D) s=ws.foldl (readChoice a np E) s := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    have step : readChoice a np D s w=readChoice a np E s w := by
      have iff := past w List.mem_cons_self
      by_cases h : w.stop∈D
      · simp [readChoice,h,iff.mp h]
      · have he : w.stop∉E := fun hv=>h (iff.mpr hv)
        simp [readChoice,h,he]
    simp only [List.foldl_cons,step]
    exact ih _ (fun w hw=>past w (List.mem_cons_of_mem _ hw))

lemma exactRegister {a top : ℕ→ℝ} {n : ℕ} {A C : ℝ}
    {T : Layout a (fun i=>a i^2) (span 0 n C)} (np : 0<n) (big : 2^20≤A)
    (x : Exact a (fun i=>a i^2) top A T) (pay : T.Paid (1+A^330) (A^880))
    (sep : T.disjoint) (pos : ∀i,0<a i) (under : ∀i,top i≤a i)
    {y : Draws n} (run : Switch.Realized (T.chronology.map (lottery a np)) (blank n) y) :
    (∀w∈T.chronology,y.book (clockId np w)=w.p*w.debit a-(if w.stop∈y.donors then w.debit a else 0) ∧
      (w.stop∈y.donors → ∀i,w.active i → i∈y.mask)) ∧
    (∀k, k∉T.chronology.map (clockId np) → y.book k=0) ∧
    T.chronology.foldl (readChoice a np y.donors) (blank n)=y := by
  have keys := clockUnique np x pay sep
  have fresh : ∀w∈T.chronology,w.stop∉(blank n).donors := by simp [blank]
  refine ⟨?_,?_,replayChoices a np T.chronology keys fresh run⟩
  · intro w hw
    have odds := (eligible x w hw).odds big pos under
    have p : clipped w.p=w.p := by unfold clipped;rw [max_eq_right odds.1.le,min_eq_right odds.2.1]
    simpa [blank,p] using birthReadout a np T.chronology keys fresh run w hw
  · intro k hk
    apply unspentKey a np T.chronology k _ run
    exact fun w hw eq=>hk (List.mem_map.mpr ⟨w,hw,eq.symm⟩)

end
end LogisticRenewal.PilotLedger.Snapshot
