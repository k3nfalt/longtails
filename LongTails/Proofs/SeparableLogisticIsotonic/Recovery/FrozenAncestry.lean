import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.FrozenQueries

namespace LogisticRenewal.PilotLedger.Frozen
noncomputable section
open scoped BigOperators
variable {S I E : Type*} [Fintype I] [DecidableEq I]

def locate (rows : List E) (id : E  →  I) (move : E  →  Switch S) (k : Switch S) : Option I := by
  classical exact if hx : ∃e∈rows,move e=k then some (id hx.choose) else none

omit [Fintype I] [DecidableEq I] in
lemma found {rows : List E} {id : E  →  I} {move : E  →  Switch S} {e : E}
    (here : e∈rows) (same : ∀x∈rows,move x=move e  →  id x=id e) :
    locate rows id move (move e)=some (id e) := by
  classical
  have ex : ∃x∈rows,move x=move e := ⟨e,here,rfl⟩
  simp only [locate,ex,dite_true]
  rw [same ex.choose ex.choose_spec.1 ex.choose_spec.2]

omit [Fintype I] in
lemma distinct_key {rows : List E} {id : E  →  I} {move : E  →  Switch S}
    {book : S  →  I  →  ℝ} {d : E  →  S  →  ℝ} (s : S)
    (record : ∀e∈rows,Switch.Records (move e) (id e) book (d e))
    (dose : ∀e∈rows,0<(move e).chance s*d e s) :
    ∀x∈rows,∀y∈rows,move x=move y  →  id x=id y := by
  intro x hx y hy eq
  by_contra ne
  have old := congrFun ((record y hy).no s) (id x)
  have new := congrFun ((record x hx).no s) (id x)
  rw [eq] at new
  simp [ne] at old
  simp at new
  nlinarith only [old,new,dose y hy,dose x hx,congrArg (fun z:Switch S=>z.chance s*d x s) eq]

def angular (rows : List E) (id : E  →  I) (move : E  →  Switch S)
    (book : S  →  I  →  ℝ) (w a : I  →  ℝ) {A : ℝ} (ap : 0<A) : Switch.Query S :=
  ⟨fun s=>dot w (book s),A^440/16,1/A^195,by positivity,
    fun k=>(locate rows id move k).elim 0 (fun j=>(32768/A^275)*(w j*a j)^2)⟩

lemma tape {rows : List E} {id : E  →  I} {move : E  →  Switch S}
    {book : S  →  I  →  ℝ} {d : E  →  S  →  ℝ} {w a : I  →  ℝ} {A C : ℝ}
    (big : 2^20 ≤ A) (cc : C ≤ 2^85*A^894)
    (wn : ∀i,0 ≤ w i) (an : ∀i,0 ≤ a i) (energy : square w a ≤ 3*C)
    (record : ∀e∈rows,Switch.Records (move e) (id e) book (d e))
    (cap : ∀e∈rows,∀s,0 ≤ d e s ∧ d e s ≤ a (id e))
    (dose : ∀e∈rows,∀s,A^275*((move e).chance s*d e s) ≤ 32768*a (id e))
    (same : ∀x∈rows,∀y∈rows,move x=move y  →  id x=id y) (unique : (rows.map id).Nodup) :
    let ap : 0<A := by linarith only [big]
    let test := angular rows id move book w a ap
    (∀e∈rows,Switch.VarianceBound test.scale test.score (move e) (test.variance (move e))) ∧
    test.cost (rows.map move) ≤ Real.exp (-(2*A^240)) := by
  intro ap test
  have read (e:E) (he:e∈rows) := found he (fun x hx eq=>same x hx e he eq)
  have cost (e:E) (he:e∈rows) :
      test.variance (move e)=(32768/A^275)*(w (id e)*a (id e))^2 := by
    dsimp only [test,angular]
    rw [read _ he]
    rfl
  constructor
  · intro e he
    rw [cost e he]
    have jump (s:S) := jump_at big cc (wn (id e)) (dose e he s) (energy_at _ _ energy (id e))
    exact Switch.feature (record e he) Finset.univ (Finset.mem_univ _) w
      (show 0 ≤ (1/A^195:ℝ) by positivity) (wn _) (fun s=>(cap e he s).1) jump
      (fun s=>variance_at ap (an _) (cap e he s).1 (dose e he s) (cap e he s).2)
  · have eq : ((rows.map move).map test.variance)=
        (rows.map id).map (fun j=>(32768/A^275)*(w j*a j)^2) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro e he
      exact cost e he
    have p : 0 ≤ 32768/A^275 := by positivity
    have v := no_duplicate_cost (rows.map id) (fun j=>(32768/A^275)*(w j*a j)^2) unique
      (fun j=>mul_nonneg p (sq_nonneg _))
    rw [←Finset.mul_sum] at v
    have full := v.trans (mul_le_mul_of_nonneg_left energy p)
    apply Real.exp_le_exp.mpr
    rw [eq]
    have ans := variance_factor big cc
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left full (sq_nonneg test.scale)) _).trans ans

end
end LogisticRenewal.PilotLedger.Frozen

namespace LogisticRenewal.PilotLedger.Frozen
noncomputable section
open scoped BigOperators

structure Interval (I : Type*) where
  birth : I
  left : ℕ
  right : ℕ
  mass : ℝ

def Interval.live {I : Type*} (u : Interval I) (t : ℕ) : Prop := u.left ≤ t ∧ t<u.right
instance {I : Type*} (u : Interval I) (t : ℕ) : Decidable (u.live t) := by
  unfold Interval.live;infer_instance

inductive History (I : Type*) where
  | close (source : Interval I) (n : ℕ) (children : Fin n  →  History I) : History I

def History.top {I : Type*} : History I  →  Interval I
  | .close v _ _ => v

def History.valid {I : Type*} (C : ℝ) : History I  →  Prop
  | .close v _ p => 1 ≤ v.mass ∧
      (∀k,(1+1/C)*(p k).top.mass ≤ v.mass ∧ v.left ≤ (p k).top.left ∧ (p k).top.right ≤ v.right) ∧
      (∀i j, i≠j  →  ∀t, ¬(p i).top.live t ∨ ¬(p j).top.live t) ∧
      ∀k,(p k).valid C

def History.exposed {I : Type*} [DecidableEq I] : History I  →  ℕ  →  Finset I
  | .close v _ p,t =>
    if v.live t then insert v.birth (Finset.univ.biUnion (fun k=>(p k).exposed t)) else ∅

lemma invisible {I : Type*} [DecidableEq I] (u : History I) {t : ℕ} (off : ¬u.top.live t) :
    u.exposed t=∅ := by
  cases u with
  | close v n k => simp [History.exposed,History.top] at off ⊢;simp [off]

lemma rise_from_atom {K : Type*} [Fintype K] (m h : K  →  ℝ) {B M C : ℝ}
    (cp : 0<C) (mn : ∀i,0 ≤ m i) (hp : ∀i,0<h i) (rise : ∀i,h i ≤ B)
    (total : (∑i,m i)+B=M) (rent : ∀i,m i/h i ≤ C) (i : K) :
    (1+1/C)*m i ≤ M := by
  have b := (div_le_iff₀ (hp i)).mp (rent i)
  have left := Finset.single_le_sum (s:=Finset.univ) (f:=m) (fun j _=>mn j) (Finset.mem_univ i)
  have comp : (1/C)*m i ≤ h i := by
    rw [one_div_mul_eq_div,div_le_iff₀ cp]
    nlinarith only [b]
  nlinarith only [comp,left,total,rise i]

lemma log_rise {C m M : ℝ} (one : 1 ≤ C) (mp : 0<m) (rise : (1+1/C)*m ≤ M) :
    1+2*C*Real.log m ≤ 2*C*Real.log M := by
  have cp : 0<C := zero_lt_one.trans_le one
  have qp : 0<1+1/C := by positivity
  have a := Real.one_sub_inv_le_log_of_pos qp
  have lower : 1/(2*C) ≤ 1-(1+1/C)⁻¹ := by
    have exact : 1-(1+1/C)⁻¹=1/(1+C) := by field_simp;ring
    rw [exact]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [one])
  have e := Real.log_le_log (mul_pos qp mp) rise
  rw [Real.log_mul qp.ne' mp.ne'] at e
  have one := (div_le_iff₀ (show 0<2*C by positivity)).mp (lower.trans a)
  nlinarith only [one,mul_le_mul_of_nonneg_left e (show 0 ≤ 2*C by positivity)]

lemma exposure {I : Type*} [DecidableEq I] (u : History I) {C : ℝ}
    (one : 1 ≤ C) (ok : u.valid C) (t : ℕ) :
    ((u.exposed t).card:ℝ)  ≤  1+2*C*Real.log u.top.mass := by
  classical
  induction u with
  | close v n p ih =>
    obtain ⟨mass,rise,split,valid⟩ := ok
    have payment := mul_nonneg (show 0 ≤ 2*C by linarith only [one]) (Real.log_nonneg mass)
    change ((History.exposed (.close v n p) t).card:ℝ) ≤ 1+2*C*Real.log v.mass
    by_cases live : v.live t
    · simp only [History.exposed,live,ite_true]
      by_cases child : ∃k,(p k).top.live t
      · obtain ⟨k,belongs⟩ := child
        have fuse : Finset.univ.biUnion (fun j=>(p j).exposed t)=(p k).exposed t := by
          ext i
          simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
          constructor
          · rintro ⟨j,hj⟩
            by_cases eq : j=k
            · simpa [eq] using hj
            · have not := (split j k eq t).resolve_right (not_not.mpr belongs)
              simp [invisible (p j) not] at hj
          · exact fun h=>⟨k,h⟩
        rw [fuse]
        have step := Finset.card_insert_le v.birth ((p k).exposed t)
        have real : ((insert v.birth ((p k).exposed t)).card:ℝ) ≤ ((p k).exposed t).card+1 := by
          exact_mod_cast step
        have bound := ih k (valid k)
        have prev : 1 ≤ (p k).top.mass := by
          have h := valid k
          cases e : p k with
          | close head ar kids => rw [e] at h;exact h.1
        have delta := log_rise one (zero_lt_one.trans_le prev) (rise k).1
        linarith only [real,bound,delta]
      · push Not at child
        have empt : ∀k,(p k).exposed t=∅ := fun k=>invisible _ (child k)
        have e : Finset.univ.biUnion (fun k=>(p k).exposed t)=∅ := by
          ext i
          simp [empt]
        rw [e]
        simpa using payment
    · simp only [History.exposed,live,ite_false,Finset.card_empty,Nat.cast_zero]
      linarith only [payment]

end
end LogisticRenewal.PilotLedger.Frozen

namespace LogisticRenewal.PilotLedger.Frozen
noncomputable section
open scoped BigOperators

lemma costs {I J : Type*} [DecidableEq I] [DecidableEq J] (u : History I)
    (tests : I  →  Finset J) (t : ℕ) {A C : ℝ} (big : 2^20 ≤ A) (cc : C ≤ 2^85*A^894)
    (one : 1 ≤ C) (ok : u.valid C) (range : Real.log u.top.mass ≤ A^800)
    (per : ∀i∈u.exposed t,((tests i).card:ℝ) ≤ A^3000)
    (b : J  →  ℝ) (tail : ∀i∈u.exposed t,∀j∈tests i,b j ≤ Real.exp (-(2*A^240))) :
    (∑j∈(u.exposed t).biUnion tests,b j) ≤ A^3000*Real.exp (-(A^240)) := by
  have a1 : 1 ≤ A := by linarith only [big]
  have ap := zero_lt_one.trans_le a1
  let L := u.exposed t
  let X := L.biUnion tests
  have n := exposure u one ok t
  have lim : (L.card:ℝ) ≤ A^2000 := by
    have small : 2*(2:ℝ)^85 ≤ A^5 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)^20) big 5
      norm_num at h ⊢;linarith only [h]
    have p := mul_le_mul_of_nonneg_right small (pow_nonneg ap.le 1694)
    have k := mul_le_mul_of_nonneg_left range (show 0 ≤ 2*C by linarith only [one])
    have v := mul_le_mul_of_nonneg_right cc (pow_nonneg ap.le 800)
    have grow : 1+A^1699 ≤ A^2000 := by
      have z := mul_le_mul_of_nonneg_right (show 2 ≤ A by linarith only [big]) (pow_nonneg ap.le 1699)
      have e : A^1700 ≤ A^2000 := pow_le_pow_right₀ a1 (by decide)
      nlinarith only [z,e,one_le_pow₀ a1 (n:=1699)]
    nlinarith only [n,small,p,k,v,grow]
  have card : (X.card:ℝ) ≤ A^5000 := by
    have count : (X.card:ℝ) ≤ ∑i∈L,((tests i).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    have k := Finset.sum_le_sum (s:=L) (fun i hi=>per i hi)
    simp only [Finset.sum_const,nsmul_eq_mul] at k
    nlinarith only [count,k,mul_le_mul_of_nonneg_right lim (pow_nonneg ap.le 3000)]
  have all (j:J) (hj:j∈X) : b j ≤ Real.exp (-(2*A^240)) := by
    obtain ⟨i,hi,hj⟩ := Finset.mem_biUnion.mp hj
    exact tail i hi j hj
  have past := Finset.sum_le_sum (s:=X) (fun j hj=>all j hj)
  simp only [Finset.sum_const,nsmul_eq_mul] at past
  have exp : Real.exp (-(2*A^240))=(Real.exp (-(A^240)))^2 := by
    rw [pow_two,←Real.exp_add];congr 1;ring
  have sub : A^2000*Real.exp (-(A^240)) ≤ 1 := by
    have cmp : A^2000 ≤ A^3000 := pow_le_pow_right₀ a1 (by decide)
    have debt := Snapshot.log_suppression big
    have fp : 1/A^64 ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ a1 (n:=64))
    nlinarith only [debt,fp,mul_le_mul_of_nonneg_right cmp (Real.exp_pos (-(A^240))).le]
  have h := mul_le_mul_of_nonneg_right card (Real.exp_pos (-(2*A^240))).le
  rw [exp] at h past
  change (∑j∈X,b j) ≤ _
  nlinarith only [past,h,mul_le_mul_of_nonneg_right sub
     (mul_nonneg (pow_nonneg ap.le 3000) (Real.exp_pos (-(A^240))).le)]

variable {S I E : Type*} [Fintype I] [DecidableEq I]

lemma tape_unchanged {x y : S} {book : S → I → ℝ} {tag : E → I} {move : E → Switch S}
    {d : E → S → ℝ} {w : I → ℝ} {future : List E}
    (quiet : ∀e∈future,w (tag e)=0)
    (records : ∀e∈future,Switch.Records (move e) (tag e) book (d e))
    (path : Switch.Realized (future.map move) x y) : dot w (book y)=dot w (book x) := by
  induction future generalizing x with
  | nil => cases path;rfl
  | cons e tail ih =>
    have key := quiet e (List.mem_cons_self ..)
    have recd := records e (List.mem_cons_self ..)
    have qt u (hu:u∈tail) := quiet u (List.mem_cons_of_mem _ hu)
    have rd u (hu:u∈tail) := records u (List.mem_cons_of_mem _ hu)
    cases path with
    | yes _ after =>
      rw [ih qt rd after,recd.yes x]
      have step := Switch.weighted_update Finset.univ (tag e) (Finset.mem_univ _) w
        (book x) (-((1-(move e).chance x)*d e x))
      simp only [key,zero_mul,sub_eq_zero] at step
      simpa only [dot,sub_eq_add_neg] using step
    | no _ after =>
      rw [ih qt rd after,recd.no x]
      have step := Switch.weighted_update Finset.univ (tag e) (Finset.mem_univ _) w
        (book x) ((move e).chance x*d e x)
      simpa only [key,zero_mul,sub_eq_zero,dot] using step

omit [DecidableEq I] in
lemma triggers {book : S → I → ℝ} {s y initial : S} {w : I → ℝ} {A delta C actual : ℝ}
    (empty : ∀i,book initial i=0) (keep : dot w (book y)=dot w (book s))
    (upper : actual ≤ dot w (book s)+delta*C)
    (bad : A^440/16+delta*C ≤ actual) :
    A^440/16 ≤ dot w (book y)-dot w (book initial) := by
  have zero : dot w (book initial)=0 := by simp [dot,empty]
  rw [zero,sub_zero,keep];linarith only [upper,bad]

end
end LogisticRenewal.PilotLedger.Frozen
