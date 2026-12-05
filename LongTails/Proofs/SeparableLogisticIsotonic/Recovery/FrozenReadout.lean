import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.FrozenAncestry

namespace LogisticRenewal.PilotLedger.Frozen
noncomputable section
open Snapshot
open scoped BigOperators

def proper {a e : ℕ → ℝ} {v : Span} : Layout a e v → Prop
  | .leaf _ => True
  | .divide _ _ _ l r => proper l ∧ proper r
  | .quiet _ t => proper t
  | @Layout.risky _ _ w x _ t => x.stop<w.stop ∧ proper t

lemma chrono_funded {a e : ℕ → ℝ} {v : Span} {K floor : ℝ} (T : Layout a e v)
    (ok : T.Paid K floor) : ∀w∈T.chronology,Funded a e K floor w := by
  induction T with
  | leaf => simp [Layout.chronology]
  | divide xl xr k l r il ir =>
    intro w hw;rcases List.mem_append.mp hw with hl|hr
    · exact il ok.1 _ hl
    · exact ir ok.2 _ hr
  | quiet xc t ih => exact ih ok
  | risky w xc t ih =>
    intro z hz;rcases List.mem_append.mp hz with left|right
    · exact ih ok.2.1 _ left
    · obtain rfl := List.mem_singleton.mp right
      exact ok.1

lemma ordered {a e : ℕ → ℝ} {v : Span} {K floor : ℝ} (T : Layout a e v)
    (ok : T.Paid K floor) (split : T.disjoint) (time : proper T) :
    T.chronology.Pairwise (fun x y=>x.stop<y.stop) := by
  induction T with
  | leaf => simp [Layout.chronology]
  | divide xl xr k l r il ir =>
    apply List.pairwise_append.mpr
    refine ⟨il ok.1 split.2.2.1 time.1,ir ok.2 split.2.2.2 time.2,?_⟩
    intro x hx y hy
    have last := (follows_start (chrono_mem l _ hx)).2.2
    have first := (follows_start (chrono_mem r _ hy)).1
    exact (last.trans (split.1.trans (split.2.1.trans first))).trans_lt
      (chrono_funded r ok.2 y hy).nonempty
  | quiet xc t ih => exact ih ok split time
  | risky w xc t ih =>
    apply List.pairwise_append.mpr
    refine ⟨ih ok.2.1 split time.2,by simp,?_⟩
    intro z hz y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ((follows_start (chrono_mem t _ hz)).2.2).trans_lt time.1

lemma unique_end {a e : ℕ → ℝ} {v : Span} {K floor : ℝ} (T : Layout a e v)
    (ok : T.Paid K floor) (split : T.disjoint) (time : proper T) :
    (T.chronology.map (fun x=>x.stop)).Nodup := by
  apply List.pairwise_map.mpr
  exact (ordered T ok split time).imp (fun ht=>Nat.ne_of_lt ht)

variable {I K : Type*} [Fintype K]
def inside (birth : I → ℕ) (v : Root I) (s t : ℕ) :=
  ∀j,v.weight j≠0  →  s ≤ birth j ∧ birth j<t

omit [Fintype K] in
lemma fresh_roots (birth : I → ℕ) (v : K → Root I) (s t : K → ℕ) {j : I}
    (closed : ∀k,inside birth (v k) (s k) (t k)) (done : ∀k,t k ≤ birth j) :
    ∀k,(v k).weight j=0 := by
  intro k
  by_contra hn
  exact (not_lt.mpr (done k)) (closed k j hn).2

omit [Fintype K] in
lemma separate_intervals (birth : I → ℕ) (v : K → Root I) (s t : K → ℕ)
    (closed : ∀k,inside birth (v k) (s k) (t k))
    (disjoint : ∀k l,k≠l → t k ≤ s l ∨ t l ≤ s k) : Separate v := by
  intro k l ne j
  by_contra! nz
  obtain ⟨hs,ht⟩ := closed k j nz.1
  obtain ⟨ls,lt⟩ := closed l j nz.2
  rcases disjoint k l ne with desc|desc <;> omega

lemma merge_inside [DecidableEq I] (birth : I → ℕ) (id : I) (v : K → Root I)
    (pre : K → ℕ) (post : K → ℕ) (f : K → ℝ) {s t : ℕ} {M H : ℝ}
    (all : ∀k,inside birth (v k) (pre k) (post k))
    (left : ∀k,s ≤ pre k) (right : ∀k,post k ≤ t)
    (first : s ≤ birth id) (last : birth id<t) :
    inside birth (merge id v f M H) s t := by
  intro j nz
  by_contra! outside
  have ne : j≠id := by intro eq;subst j;omega
  have zero k : (v k).weight j=0 := by
    by_contra bad
    have hk := all k j bad
    have l := left k
    have r := right k
    omega
  apply nz
  simp [merge,pay,mix,ne,zero]

lemma root_count (m h : K → ℝ) {C : ℝ}
    (height : ∀k,0<h k) (unit : ∀k,h k ≤ m k) (rent : (∑k,m k/h k) ≤ C) :
    (Fintype.card K:ℝ) ≤ C := by
  have per k : 1 ≤ m k/h k := (one_le_div (height k)).mpr (unit k)
  have count := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>per k)
  simpa using count.trans rent

end
end LogisticRenewal.PilotLedger.Frozen

namespace LogisticRenewal.PilotLedger.Frozen
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I] [DecidableEq I]

structure StackRoot (date : I → ℕ) (a : I → ℝ) (C : ℝ) where
  moment : Root I
  history : History I
  valid : Valid a moment
  ancestry : history.valid C
  own : moment.weight history.top.birth=1
  mass : history.top.mass=moment.mass
  price : moment.mass/moment.height ≤ C
  support : inside date moment history.top.left history.top.right

namespace StackRoot
variable {date : I → ℕ} {a : I → ℝ} {C : ℝ}

def construct {n : ℕ} (kids : Fin n → StackRoot date a C) (id : I)
    (span : Interval I) {H B l τ : ℝ} (slope : l≤τ) (cost_pos : 0<C)
    (original : span.birth=id) (leftId : span.left ≤ date id) (rightId : date id<span.right)
    (mass1 : 1 ≤ span.mass) (hp : 0<H) (hb : 0 ≤ B) (maxH : H ≤ l) (pseudo : l ≤ B)
    (price : span.mass/H ≤ C)
    (mass : (∑k,(kids k).moment.mass)+B=span.mass)
    (energy : (∑k,(kids k).moment.mass*(kids k).moment.height)+B*l=span.mass*H)
    (raw : (a id)^2 ≤ B*l) (order : ∀k,(kids k).moment.height ≤ H)
    (left : ∀k,span.left ≤ (kids k).history.top.left)
    (right : ∀k,(kids k).history.top.right ≤ date id)
    (sep : ∀i j,i≠j → (kids i).history.top.right ≤ (kids j).history.top.left ∨
      (kids j).history.top.right ≤ (kids i).history.top.left) :
    StackRoot date a C := by
  let v k := (kids k).moment
  let hist k := (kids k).history
  let f := factor v τ H
  have interval (k:Fin n) := (kids k).support
  have excl : Separate v := separate_intervals date v _ _ interval sep
  have no : ∀k,(v k).weight id=0 := fresh_roots date v _ _ interval right
  have lp := hp.trans_le maxH
  have mp := zero_lt_one.trans_le mass1
  have fn (k:Fin n) : 0 ≤ f k := div_nonneg (by linarith only [order k,maxH,lp,slope]) (by linarith only [maxH,lp,slope])
  have init := MixedPilot.atomEnergyAllowance (fun k=>(kids k).moment.mass)
    (fun k=>(kids k).moment.height) hb lp maxH (fun k=>(kids k).valid.mass_pos.le)
    (fun k=>(kids k).valid.height_pos.le) order mass energy
  have free : (a id)^2/3+∑k,(f k)^2*((v k).mass*(v k).height) ≤ span.mass*H := by
    have each (k : Fin n) : f k ≤ ((2*l-(v k).height)/(2*l-H)) := by
      apply (div_le_div_iff₀ (by linarith only [lp,maxH,slope]:0<2*τ-H)
        (by linarith only [lp,maxH]:0<2*l-H)).mpr
      have near := mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr (order k))
      dsimp only [v];nlinarith only [near]
    have compare : (∑k,(f k)^2*((v k).mass*(v k).height)) ≤
        ∑k,((2*l-(v k).height)/(2*l-H))^2*((v k).mass*(v k).height) := by
      apply Finset.sum_le_sum;intro k _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (fn k) (each k) _) (mul_nonneg (kids k).valid.mass_pos.le (kids k).valid.height_pos.le)
    dsimp only [v] at compare ⊢
    linarith only [init,raw,compare]
  have val := merge_valid id v f mp hp (fun k=>(kids k).valid) fn excl no free
  have rise (k:Fin n) : (1+1/C)*(hist k).top.mass ≤ span.mass := by
    rw [show (hist k).top.mass=(kids k).moment.mass from (kids k).mass]
    exact rise_from_atom (fun k=>(kids k).moment.mass) (fun k=>(kids k).moment.height)
      cost_pos (fun k=>(kids k).valid.mass_pos.le) (fun k=>(kids k).valid.height_pos)
      (fun k=>((order k).trans maxH).trans pseudo) mass (fun k=>(kids k).price) _
  refine ⟨merge id v f span.mass H,.close span n hist,val,?_,?_,rfl,price,?_⟩
  · refine ⟨mass1,fun k=>⟨rise k,left _,(right k).trans rightId.le⟩,?_,fun k=>(kids k).ancestry⟩
    intro i j ij t
    by_cases yes : (hist i).top.live t
    · right;intro ub
      obtain ⟨il,ir⟩:=yes
      obtain ⟨jl,jr⟩:=ub
      rcases sep i j ij with dis|dis <;> change _ at dis <;> dsimp only [hist] at * <;> omega
    · exact Or.inl yes
  · change pay id (mix v f) span.birth=1
    simp [original,pay,mix,no]
  · exact merge_inside date id v _ _ f interval left (fun k=>(right k).trans rightId.le)
      leftId rightId

omit [DecidableEq I] in
lemma past {K : Type*} [Fintype K] (v : K → StackRoot date a C) (m : K → ℝ) (w : I → ℝ)
    (s : ℕ) (frozen : w=mix (fun k=>(v k).moment) m)
    (already : ∀k,(v k).history.top.right ≤ s) {j : I} (future : s ≤ date j) :
    w j=0 := by
  rw [frozen]
  have zero := fresh_roots date (fun k=>(v k).moment) _ _ (fun k=>(v k).support)
    (fun k=>(already k).trans future)
  simp [mix,zero]

end StackRoot
end
end LogisticRenewal.PilotLedger.Frozen

namespace LogisticRenewal.PilotLedger.Frozen
noncomputable section
open scoped BigOperators
open Snapshot
variable {I J K S : Type*} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype K]
variable {date : I → ℕ} {a : I → ℝ} {C A : ℝ}

def alarms (finals : K → StackRoot date a C) (tests : I → Finset J) (t : ℕ) : Finset J :=
  Finset.univ.biUnion (fun k=>((finals k).history.exposed t).biUnion tests)

lemma entire_cost (finals : K → StackRoot date a C) (tests : I → Finset J) (t : ℕ)
    (big : 2^20 ≤ A) (cc : C ≤ 2^85*A^894) (c1 : 1 ≤ C)
    (pair : ∀k l,k≠l → ¬(finals k).history.top.live t ∨ ¬(finals l).history.top.live t)
    (range : ∀k,Real.log (finals k).moment.mass ≤ A^800)
    (per : ∀k,∀i∈(finals k).history.exposed t,((tests i).card:ℝ) ≤ A^3000)
    (b : J → ℝ) (tail : ∀k,∀i∈(finals k).history.exposed t,∀j∈tests i,b j ≤ Real.exp (-(2*A^240))) :
    (∑j∈alarms finals tests t,b j) ≤ A^3000*Real.exp (-(A^240)) := by
  classical
  by_cases occupied : ∃k,(finals k).history.top.live t
  · obtain ⟨k,live⟩ := occupied
    have eq : alarms finals tests t=((finals k).history.exposed t).biUnion tests := by
      ext j
      change j∈Finset.univ.biUnion _ ↔ _
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨l,_,hl⟩
        by_cases same : l=k
        · simpa [same] using hl
        · have off := (pair l k same).resolve_right (not_not.mpr live)
          simp [invisible (finals l).history off] at hl
      · exact fun h=>⟨k,Finset.mem_univ _,h⟩
    rw [eq]
    exact costs _ tests t big cc c1 (finals k).ancestry
      (by rw [(finals k).mass];exact range _) (per k) b (tail k)
  · push Not at occupied
    have empty : alarms finals tests t=∅ := by
      ext j
      simp [alarms,fun k=>invisible (finals k).history (occupied k)]
    have ap : 0<A := by linarith only [big]
    rw [empty,Finset.sum_empty];positivity

lemma partial_ready {E : Type*} {r : K → StackRoot date a C} {m : K → ℝ} {book : S → I → ℝ}
    {v : I → ℝ} {q : E → Switch S} {d : E → S → ℝ} {id : E → I} {future : List E}
    {initial now last : S} {originalTime : ℕ} {D drift : ℝ} (paid : ∀k,0 ≤ m k ∧ m k ≤ 1/(r k).moment.height)
    (sep : Separate (fun k=>(r k).moment))
    (price : (∑k,(r k).moment.mass/(r k).moment.height) ≤ C)
    (drift_nn : 0 ≤ drift) (actual : K → ℝ)
    (replay : ∀k,actual k ≤ dot (r k).moment.weight (book now)+drift*(r k).moment.mass)
    (cut : v=mix (fun k=>(r k).moment) m) (ended : ∀k,(r k).history.top.right ≤ originalTime)
    (future_ids : ∀k∈future,originalTime ≤ date (id k))
    (records : ∀k∈future,Switch.Records (q k) (id k) book (d k))
    (path : Switch.Realized (future.map q) now last) (zero : ∀j,book initial j=0)
    (alarm : D+drift*C ≤ ∑k,m k*actual k) :
    (∀j,0 ≤ v j) ∧ square v a ≤ 3*C ∧ D ≤ dot v (book last)-dot v (book initial) := by
  have geom := query (fun k=>(r k).moment) a (book now) actual m (fun k=>(r k).valid)
    sep paid price drift_nn replay
  have quiet k (hk:k∈future) := StackRoot.past r m v originalTime cut ended (future_ids _ hk)
  have keeps := tape_unchanged quiet records path
  have init : dot v (book initial)=0 := by simp [dot,zero]
  rw [←cut] at geom
  refine ⟨geom.1,geom.2.1,?_⟩
  rw [init,sub_zero,keeps];linarith only [alarm,geom.2.2]

end
end LogisticRenewal.PilotLedger.Frozen
