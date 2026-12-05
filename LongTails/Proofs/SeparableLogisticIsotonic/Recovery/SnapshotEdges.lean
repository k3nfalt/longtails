import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SnapshotChronology

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section

lemma log_suppression {A : ℝ} (large : 2^20  ≤  A) :
    A^3000*Real.exp (-(A^240)) ≤ 1/A^64 := by
  have one : 1 ≤ A := by linarith only [large]
  have pos := zero_lt_one.trans_le one
  have log : 3064*Real.log A ≤ A^240 := by
    have z := Real.log_le_sub_one_of_pos pos
    have x := mul_le_mul_of_nonneg_right (show 3064 ≤ A by linarith only [large]) pos.le
    have v : A^2 ≤ A^240 := pow_le_pow_right₀ one (by decide:2 ≤ 240)
    nlinarith only [z,x,v]
  have exp : A^3064 ≤ Real.exp (A^240) := by
    have bound := Real.exp_le_exp.mpr log
    rw [show (3064:ℝ)=((3064:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log pos] at bound
    exact bound
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (pow_pos pos _)]
  convert exp using 1 <;> ring

lemma after_rollbacks {A C floor stay lost : ℝ} (large : 2^20 ≤ A)
    (cp : 0<C) (upper : C ≤ 2^85*A^894) (low : A^880 ≤ floor)
    (gate : floor/(2*C) ≤ stay) (tests : lost ≤ A^3000*Real.exp (-(A^240))) :
    1/A^20 ≤ stay-lost := by
  have one : 1 ≤ A := by linarith only [large]
  have pos := zero_lt_one.trans_le one
  have a5 : (2:ℝ)^86 ≤ A^5 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)^20) large 5
    norm_num at h ⊢
    linarith only [h]
  have c : 2*C ≤ A^899 := by
    have g := mul_le_mul_of_nonneg_right a5 (pow_nonneg pos.le 894)
    nlinarith only [upper,g]
  have stay1 : 1/A^19 ≤ stay := by
    apply le_trans _ gate
    rw [div_le_div_iff₀ (pow_pos pos _) (by positivity)]
    have g := mul_le_mul_of_nonneg_right low (pow_nonneg pos.le 19)
    nlinarith only [g,c]
  have lost1 : lost ≤ 1/A^64 := tests.trans (log_suppression large)
  have net : 1/A^20+1/A^64 ≤ 1/A^19 := by
    rw [one_div,one_div,one_div,←inv_pow,←inv_pow,←inv_pow]
    let x := A⁻¹
    have xp : 0<x := inv_pos.mpr pos
    have half : x ≤ 1/2 := (inv_le_comm₀ pos (by norm_num:(0:ℝ)<1/2)).mpr (by norm_num;linarith only [large])
    have bound : x^64 ≤ x^20 := pow_le_pow_of_le_one xp.le (by linarith only [half]) (by decide)
    have h := mul_le_mul_of_nonneg_right half (pow_nonneg xp.le 19)
    change x^20+x^64 ≤ x^19
    nlinarith only [h,bound]
  linarith only [stay1,lost1,net]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section

lemma proxy_edges {S a q x K P b m d : ℝ}
    (sp : 0<S) (ap : 0<a) (qp : 0<q)
    (dose : 64*(S+a) ≤ q*x) (small : x ≤ S/32) (kn : 0 ≤ K)
    (snapshot : K ≤ S/2) (pmin : 31*S ≤ 32*P) (pmax : P ≤ 2*S)
    (bn : 0 ≤ b) (bst : b ≤ S/32) (mtop : m ≤ 2*a) (terminal : 3*a ≤ 4*m)
    (dn : 0 ≤ d) (ds : d ≤ S/64) :
    let t:=P+b+m-d-K-x
    3*a/4+S/4 ≤ t ∧ t ≤ 3*(S+a) ∧ t ≤ q*(x/2) := by
  intro t
  have xp : 0<x := pos_of_mul_pos_right
    ((show 0<64*(S+a) by positivity).trans_le dose) qp.le
  have low : 3*a/4+S/4 ≤ t := by dsimp [t];linarith only [pmin,bn,terminal,ds,snapshot,small,sp]
  have up : t ≤ 3*(S+a) := by dsimp [t];linarith only [pmax,bst,mtop,dn,kn,xp,sp,ap]
  exact ⟨low,up,by nlinarith only [up,dose,sp,ap]⟩

lemma start_floor {a C x beta prev h : ℝ}
    (ap : 1 ≤ a) (cp : 1 ≤ C) (xp : 64*a ≤ C*x)
    (_bp : 0<beta) (old : beta ≤ prev) (hp : beta ≤ h)
    (room : beta ≤ 1/C) :
    beta ≤ min x (min prev h) := by
  apply le_min _ (le_min old hp)
  apply room.trans
  rw [div_le_iff₀ (by linarith only [cp] : 0<C)]
  nlinarith only [xp,ap]

end
end LogisticRenewal.PilotLedger.Snapshot

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open Switch

def unbanned (banned : Finset ℕ) (i : ℕ) : ℝ := if i∈banned then 0 else 1

lemma mark_gate {S : Type*} {w : Entry} (k : Switch S) (mask : S → Finset ℕ)
    (fixed : ∀s,k.chance s=w.p) (reject : ∀s,i∉mask s → i∉mask (k.no s))
    (accept : ∀s,i∉mask s → ¬w.active i → i∉mask (k.yes s)) (s : S) :
    actualGate w i*unbanned (mask s) i  ≤  k.mean (fun y=>unbanned (mask y) i) s := by
  have nn : ∀l:Finset ℕ,0 ≤ unbanned l i := by intro l;simp [unbanned];split <;> norm_num
  by_cases bad : i∈mask s
  · simp only [unbanned,bad,ite_true,mul_zero,Switch.mean]
    exact add_nonneg (mul_nonneg (k.zero s) (nn _))
      (mul_nonneg (sub_nonneg.mpr (k.one s)) (nn _))
  · by_cases active : w.active i
    · have g := mul_nonneg (k.zero s) (nn (mask (k.yes s)))
      simpa only [actualGate,active,ite_true,Switch.mean,unbanned,bad,ite_false,
        reject s bad,mul_one,fixed,le_add_iff_nonneg_left] using g
    · simp [actualGate,active,unbanned,bad,Switch.mean,reject s bad,accept s bad active]

lemma dated {S : Type*} (vs : List Entry) (move : Entry → Switch S) (i : ℕ) (f : S → ℝ)
    (nn : ∀v∈vs,0 ≤ actualGate v i)
    (gate : ∀v∈vs,∀s,actualGate v i*f s ≤ (move v).mean f s) (initial : S) :
    (vs.map (fun v=>actualGate v i)).prod*f initial ≤
      Switch.execute (vs.map move) f initial := by
  let pairs := vs.map (fun v=>(move v,actualGate v i))
  have pos : ∀z∈pairs,0 ≤ z.2 := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact nn _ hv
  have ok : ∀z∈pairs,∀s,z.2*f s ≤ z.1.mean f s := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact gate _ hv
  simpa [pairs,List.map_map,Function.comp_def] using Switch.survival pairs f pos ok initial

lemma duration {S J : Type*} {a e : ℕ → ℝ} {v : Span} (T : Layout a e v)
    {K floor C A : ℝ} (big : 2^20 ≤ A) (cp : 0<C) (cc : C ≤ 2^85*A^894)
    (low : A^880 ≤ floor) (root : floor ≤ v.q) (cap : v.q ≤ C)
    (raw : ∀i,0 ≤ a i) (radius : ∀i,e i=(a i)^2)
    (fund : T.Paid K floor) (sep : T.disjoint)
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
      (n:ℝ)/A^20 ≤ ((hist y n).length:ℝ) := by
  classical
  let ks := T.chronology.map move
  let debt (i:ℕ) (y:S) := ∑j∈cuts i,(test j).hit initial y
  let f (y:S) := ∑i∈Finset.range n,(unbanned (mask y) i-debt i y)
  have ap : 0<A := by linarith only [big]
  have fp := (pow_pos ap 880).trans_le low
  have term (i:ℕ) (hi:i<n) :
      1/A^20 ≤ Switch.execute ks (fun y=>unbanned (mask y) i-debt i y) initial := by
    have dn := dated T.chronology move i (fun y=>unbanned (mask y) i)
      (fun w hw=>by
        by_cases act : w.active i
        · simp [actualGate,act,←fixed w hw initial,(move w).one initial]
        · simp [actualGate,act])
      (fun w hw=> mark_gate (move w) mask (fixed w hw) (reject w hw i) (accept w hw i)) initial
    simp [empty,unbanned] at dn
    have hard := (fraction raw radius T fp cap root fund sep i).trans dn
    have prob : Switch.execute ks (debt i) initial ≤ ∑j∈cuts i,(test j).cost ks := by
      unfold debt
      rw [Switch.run_sum]
      apply Finset.sum_le_sum
      intro j hj
      apply Switch.Query.rare
      intro k hk
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      exact var i hi j hj x hx
    have bound := after_rollbacks big cp cc low hard (prob.trans (rare i hi))
    have eq : (fun y=>unbanned (mask y) i-debt i y)=
        (fun y=>unbanned (mask y) i+(-1:ℝ)*debt i y) := by funext y;ring
    rw [eq,Switch.run_add,Switch.run_scale]
    simpa only [ks,unbanned,neg_one_mul,sub_eq_add_neg] using bound
  have total : (n:ℝ)/A^20 ≤ Switch.execute ks f initial := by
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

end
end LogisticRenewal.PilotLedger.Snapshot
