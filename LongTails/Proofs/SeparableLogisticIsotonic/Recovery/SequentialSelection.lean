import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SignedSurvival
import LongTails.Proofs.SeparableLogisticIsotonic.TerminalDose

namespace LogisticRenewal.PilotLedger
noncomputable section

lemma exp_quadratic {u : ℝ} (one : u ≤ 1) :
    Real.exp u ≤ 1+u+u^2 := by
  by_cases pos : -1 ≤ u
  · have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (x := u) (abs_le.mpr ⟨pos,one⟩))).2
    linarith only [h]
  · have e : Real.exp u ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith only [e,mul_nonneg_of_nonpos_of_nonpos
      (show u ≤ 0 by linarith) (show u+1 ≤ 0 by linarith)]

lemma split_exp {p x y t V : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (cx : t*x ≤ 1) (cy : t*y ≤ 1)
    (zero : p*x+(1-p)*y = 0) (var : p*x^2+(1-p)*y^2 ≤ V) :
    p*Real.exp (t*x)+(1-p)*Real.exp (t*y) ≤ Real.exp (t^2*V) := by
  have a := mul_le_mul_of_nonneg_left (exp_quadratic cx) p0
  have b := mul_le_mul_of_nonneg_left (exp_quadratic cy) (sub_nonneg.mpr p1)
  have r := Real.add_one_le_exp (t^2*V)
  have s := mul_le_mul_of_nonneg_left var (sq_nonneg t)
  nlinarith only [a,b,congrArg (t*·) zero,r,s]

inductive Trial where
  | stop
  | split (p x y : ℝ) (yes no : Trial)

namespace Trial

def moment : Trial → ℝ → ℝ
  | .stop, _ => 1
  | .split p x y a b, t => p*Real.exp (t*x)*a.moment t+(1-p)*Real.exp (t*y)*b.moment t

def tail : Trial → ℝ → ℝ
  | .stop, d => if d ≤ 0 then 1 else 0
  | .split p x y a b, d => p*a.tail (d-x)+(1-p)*b.tail (d-y)

inductive Safe (t : ℝ) : Trial → ℝ → Prop
  | stop {V} (room : 0 ≤ V) : Safe t .stop V
  | split {p x y a b V v} (p0 : 0 ≤ p) (p1 : p ≤ 1)
      (cx : t*x ≤ 1) (cy : t*y ≤ 1)
      (zero : p*x+(1-p)*y = 0) (var : p*x^2+(1-p)*y^2 ≤ v)
      (yes : Safe t a (V-v)) (no : Safe t b (V-v)) :
      Safe t (.split p x y a b) V

lemma moment_bound {t V : ℝ} {A : Trial} (safe : Safe t A V) :
    A.moment t ≤ Real.exp (t^2*V) := by
  induction safe with
  | stop h =>
    change 1 ≤ Real.exp _
    exact Real.one_le_exp (mul_nonneg (sq_nonneg _) h)
  | @split p x y a b V v p0 p1 cx cy zero var _ _ ha hb =>
    have r := split_exp p0 p1 cx cy zero var
    let e := Real.exp (t^2*(V-v))
    have pos : 0 ≤ e := (Real.exp_pos _).le
    calc
      _ ≤ p*Real.exp (t*x)*e+(1-p)*Real.exp (t*y)*e :=
        add_le_add (mul_le_mul_of_nonneg_left ha (mul_nonneg p0 (Real.exp_pos _).le))
          (mul_le_mul_of_nonneg_left hb (mul_nonneg (sub_nonneg.mpr p1) (Real.exp_pos _).le))
      _ = (p*Real.exp (t*x)+(1-p)*Real.exp (t*y))*e := by ring
      _ ≤ Real.exp (t^2*v)*e := mul_le_mul_of_nonneg_right r pos
      _ = _ := by dsimp [e];rw [← Real.exp_add];congr 1;ring

lemma tail_bound {t V : ℝ} {A : Trial} (safe : Safe t A V) (tn : 0 ≤ t) (d : ℝ) :
    A.tail d ≤ Real.exp (t^2*V-t*d) := by
  have main : ∀ d, A.tail d ≤ Real.exp (-(t*d))*A.moment t := by
    induction safe with
    | stop h =>
      intro y; change (if y ≤ 0 then 1 else 0) ≤ _ * 1
      rw [mul_one];split_ifs with neg
      · exact Real.one_le_exp (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos tn neg))
      · positivity
    | @split p x y a b V v p0 p1 cx cy zero var _ _ ha hb =>
      intro d
      have m := mul_le_mul_of_nonneg_left (ha (d-x)) p0
      have n := mul_le_mul_of_nonneg_left (hb (d-y)) (sub_nonneg.mpr p1)
      have ex z : Real.exp (-(t*(d-z))) = Real.exp (-(t*d))*Real.exp (t*z) := by
        rw [← Real.exp_add];congr 1;ring
      rw [ex] at m n
      change p*a.tail (d-x)+(1-p)*b.tail (d-y) ≤
        Real.exp (-(t*d))*(p*Real.exp (t*x)*a.moment t+(1-p)*Real.exp (t*y)*b.moment t)
      linarith only [m,n]
  refine (main d).trans ?_
  have h := mul_le_mul_of_nonneg_left (moment_bound safe) (Real.exp_pos (-(t*d))).le
  rw [← Real.exp_add] at h
  convert h using 1; congr 1; ring

end Trial
end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotLedger
noncomputable section
structure Switch (S : Type*) where
  chance : S → ℝ
  yes : S → S
  no : S → S
  zero : ∀ s, 0≤chance s
  one : ∀ s, chance s≤1

namespace Switch
variable {S : Type*}

def mean (k : Switch S) (f : S→ℝ) (s : S) : ℝ :=
  k.chance s*f (k.yes s)+(1-k.chance s)*f (k.no s)

def execute : List (Switch S) → (S→ℝ) → S → ℝ
  | [], f => f
  | k :: ks, f => k.mean (execute ks f)

inductive Realized : List (Switch S) → S → S → Prop
  | empty (s) : Realized [] s s
  | yes {k : Switch S} {ks s y} (p : 0 < k.chance s)
      (run : Realized ks (k.yes s) y) : Realized (k :: ks) s y
  | no {k : Switch S} {ks s y} (p : k.chance s < 1)
      (run : Realized ks (k.no s) y) : Realized (k :: ks) s y

lemma run_mono (ks : List (Switch S)) {f g : S→ℝ} (order : ∀ s,f s ≤ g s) :
    ∀s, execute ks f s ≤ execute ks g s := by
  induction ks with
  | nil => exact order
  | cons k ks ih =>
    intro s
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (k.zero s))
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr (k.one s)))

lemma run_add (ks : List (Switch S)) (f g : S→ℝ) (s : S) :
    execute ks (fun x => f x+g x) s=execute ks f s+execute ks g s := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => simp only [execute,mean,ih];ring

lemma run_scale (ks : List (Switch S)) (c : ℝ) (f : S→ℝ) (s : S) :
    execute ks (fun x=>c*f x) s = c*execute ks f s := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => simp only [execute,mean,ih];ring

lemma run_sum {I : Type*} (A : Finset I) (ks : List (Switch S)) (f : I→S→ℝ) (s : S) :
    execute ks (fun x=>∑i∈A,f i x) s = ∑i∈A,execute ks (f i) s := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction ks generalizing s with
    | nil => rfl
    | cons k ks ih => simp only [execute,mean,ih,mul_zero,add_zero]
  | insert i A fresh ih =>
    simp only [Finset.sum_insert fresh,run_add,ih]

lemma run_witness (ks : List (Switch S)) (f : S→ℝ) (s : S) :
    ∃y,Realized ks s y ∧ execute ks f s ≤ f y := by
  induction ks generalizing s with
  | nil => exact ⟨s,.empty s,le_rfl⟩
  | cons k ks ih =>
    by_cases p : k.chance s=0
    · obtain ⟨y,run,lim⟩ := ih (k.no s)
      exact ⟨y,.no (by rw [p];norm_num) run,by simpa [execute,mean,p] using lim⟩
    by_cases q : k.chance s=1
    · obtain ⟨y,run,lim⟩ := ih (k.yes s)
      exact ⟨y,.yes (by rw [q];norm_num) run,by simpa [execute,mean,q] using lim⟩
    have pn := lt_of_le_of_ne (k.zero s) (Ne.symm p)
    have qn := lt_of_le_of_ne (k.one s) q
    rcases le_total (execute ks f (k.yes s)) (execute ks f (k.no s)) with small|big
    · obtain ⟨y,run,lim⟩ := ih (k.no s)
      refine ⟨y,.no qn run,?_⟩
      change _+_≤_
      nlinarith only [mul_le_mul_of_nonneg_left small (k.zero s),lim]
    · obtain ⟨y,run,lim⟩ := ih (k.yes s)
      refine ⟨y,.yes pn run,?_⟩
      change _+_≤_
      nlinarith only [mul_le_mul_of_nonneg_left big (sub_nonneg.mpr (k.one s)),lim]

def coinTree (f : S→ℝ) : List (Switch S) → S → Trial
  | [], _ => .stop
  | k :: ks, s => .split (k.chance s) (f (k.yes s)-f s) (f (k.no s)-f s)
      (coinTree f ks (k.yes s)) (coinTree f ks (k.no s))

lemma tail_eq (ks : List (Switch S)) (f : S→ℝ) (s : S) (d : ℝ) :
    (coinTree f ks s).tail d = execute ks (fun x=>if d≤f x-f s then 1 else 0) s := by
  induction ks generalizing s d with
  | nil => simp only [coinTree,Trial.tail,execute,sub_self]
  | cons k ks ih =>
    have h (y : S) : (fun x=>if d-(f y-f s)≤f x-f y then (1:ℝ) else 0) =
        (fun x=>if d≤f x-f s then 1 else 0) := by
      funext x
      have iff : d-(f y-f s)≤f x-f y ↔ d≤f x-f s := by constructor <;> intro h <;> linarith
      simp only [iff]
    simp only [coinTree,Trial.tail,execute,mean,ih,h]

structure VarianceBound (t : ℝ) (f : S→ℝ) (k : Switch S) (v : ℝ) : Prop where
  yes : ∀s,t*(f (k.yes s)-f s)≤1
  no : ∀s,t*(f (k.no s)-f s)≤1
  zero : ∀s, k.chance s*(f (k.yes s)-f s)+(1-k.chance s)*(f (k.no s)-f s)=0
  variance : ∀s,k.chance s*(f (k.yes s)-f s)^2+(1-k.chance s)*(f (k.no s)-f s)^2≤v

lemma coin_bound (A : List (Switch S × ℝ)) (t : ℝ) (f : S→ℝ)
    (facts : ∀z∈A, VarianceBound t f z.1 z.2) (s : S) :
    Trial.Safe t (coinTree f (A.map Prod.fst) s) (A.map Prod.snd).sum := by
  induction A generalizing s with
  | nil => exact .stop le_rfl
  | cons z rest ih =>
    have h := facts z List.mem_cons_self
    have more := ih (fun x hx => facts x (List.mem_cons_of_mem _ hx))
    change Trial.Safe _ (.split _ _ _ _ _) (z.2+(rest.map Prod.snd).sum)
    apply Trial.Safe.split (v:=z.2) (z.1.zero s) (z.1.one s) (h.yes s) (h.no s) (h.zero s) (h.variance s)
    · simpa only [add_sub_cancel_left] using more (z.1.yes s)
    · simpa only [add_sub_cancel_left] using more (z.1.no s)

lemma centered_tail (A : List (Switch S × ℝ)) (t : ℝ) (tn : 0≤t) (f : S→ℝ)
    (facts : ∀z∈A, VarianceBound t f z.1 z.2) (s : S) (d : ℝ) :
    execute (A.map Prod.fst) (fun y=>if d≤f y-f s then 1 else 0) s ≤
      Real.exp (t^2*(A.map Prod.snd).sum-t*d) := by
  rw [←tail_eq]
  exact Trial.tail_bound (coin_bound A t f facts s) tn d

lemma chance_funds {p d b : ℝ} (p1 : p≤1) (dn : 0≤d)
    (bn : 0≤b) (full : p*d≤b) :
    let x := -(1-p)*d
    let y := p*d
    p*x+(1-p)*y=0 ∧ p*x^2+(1-p)*y^2≤b*d ∧ y≤b ∧ x≤b := by
  intro x y
  refine ⟨by dsimp [x,y];ring,?_,full,?_⟩
  · dsimp [x,y]
    nlinarith only [mul_le_mul_of_nonneg_right full dn,sq_nonneg (p*d)]
  · dsimp [x];nlinarith only [mul_nonneg (sub_nonneg.mpr p1) dn,bn]

lemma survival (A : List (Switch S × ℝ)) (gate : S→ℝ)
    (nn : ∀z∈A,0≤z.2) (good : ∀z∈A,∀s,z.2*gate s≤z.1.mean gate s) (s : S) :
    (A.map Prod.snd).prod*gate s≤execute (A.map Prod.fst) gate s := by
  induction A generalizing s with
  | nil => simp [execute]
  | cons z A ih =>
    have next := ih (fun x hx=>nn x (List.mem_cons_of_mem _ hx)) (fun x hx=>good x (List.mem_cons_of_mem _ hx))
    have yes := mul_le_mul_of_nonneg_left (next (z.1.yes s)) (z.1.zero s)
    have no := mul_le_mul_of_nonneg_left (next (z.1.no s)) (sub_nonneg.mpr (z.1.one s))
    have limit := good z List.mem_cons_self s
    have non : 0≤(A.map Prod.snd).prod := List.prod_nonneg (fun x hx=>by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      exact nn u (List.mem_cons_of_mem _ hu))
    have mult := mul_le_mul_of_nonneg_left limit non
    simp only [List.map_cons,List.prod_cons,execute,mean] at *
    nlinarith only [yes,no,mult]

end Switch
end
end LogisticRenewal.PilotLedger

namespace LogisticRenewal.PilotLedger.Switch
noncomputable section

variable {S I J : Type*}

structure Query (S : Type*) where
  score : S→ℝ
  threshold : ℝ
  scale : ℝ
  scale_nonneg : 0≤scale
  variance : Switch S→ℝ

def Query.cost (q : Query S) (ks : List (Switch S)) :=
  Real.exp (q.scale^2*(ks.map q.variance).sum-q.scale*q.threshold)

def Query.hit (q : Query S) (initial outcome : S) : ℝ :=
  if q.threshold≤q.score outcome-q.score initial then 1 else 0

lemma Query.rare (q : Query S) (ks : List (Switch S)) (s : S)
    (bound : ∀k∈ks, VarianceBound q.scale q.score k (q.variance k)) :
    execute ks (q.hit s) s≤q.cost ks := by
  let A := ks.map (fun k=>(k,q.variance k))
  have pass z (hz : z∈A) : VarianceBound q.scale q.score z.1 z.2 := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    exact bound k hk
  have h := centered_tail A q.scale q.scale_nonneg q.score pass s q.threshold
  have same : q.hit s = (fun y=>if q.threshold≤q.score y-q.score s then (1:ℝ) else 0) := by
    funext y
    unfold Query.hit
    split_ifs <;> rfl
  rw [same]
  simpa [A,cost,List.map_map,Function.comp_def] using h

lemma gate_kept (ks : List (Switch S)) (gate : S→ℝ) (keep : Switch S→ℝ)
    (nn : ∀k∈ks,0≤keep k) (good : ∀k∈ks,∀s,keep k*gate s≤k.mean gate s)
    (initial : S) :
    (ks.map keep).prod*gate initial≤execute ks gate initial := by
  let A := ks.map (fun k=>(k,keep k))
  have pos z (hz : z∈A) : 0≤z.2 := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    exact nn k hk
  have step z (hz : z∈A) (s : S) : z.2*gate s≤z.1.mean gate s := by
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    exact good k hk s
  simpa [A,List.map_map,Function.comp_def] using survival A gate pos step initial

lemma honest_selection (ks : List (Switch S)) (initial : S) (labels : Finset I)
    (w : I→ℝ) (wn : ∀i∈labels, 0≤w i) (g : I→S→ℝ) (keep : I→Switch S→ℝ)
    (kn : ∀i∈labels,∀k∈ks,0≤keep i k)
    (donor : ∀i∈labels,∀k∈ks,∀s, keep i k*g i s≤k.mean (g i) s)
    (cuts : I→Finset J) (tests : J→Query S)
    (cert : ∀i∈labels,∀j∈cuts i,∀k∈ks,
      VarianceBound (tests j).scale (tests j).score k ((tests j).variance k))
    (retained : S→ℝ)
    (point : ∀y, (∑i∈labels,w i*(g i y-∑j∈cuts i,(tests j).hit initial y))≤retained y) :
    ∃ y, Realized ks initial y ∧
      (∑i∈labels,w i*((ks.map (keep i)).prod*g i initial-
        ∑j∈cuts i,(tests j).cost ks))≤retained y := by
  classical
  let risk (i:I) := fun y => ∑j∈cuts i,(tests j).hit initial y
  have low i (hi:i∈labels) :
      (ks.map (keep i)).prod*g i initial-∑j∈cuts i,(tests j).cost ks ≤
        execute ks (fun y=>g i y-risk i y) initial := by
    have gate := gate_kept ks (g i) (keep i) (kn i hi) (donor i hi) initial
    have total : execute ks (risk i) initial≤∑j∈cuts i,(tests j).cost ks := by
      dsimp [risk];rw [run_sum];apply Finset.sum_le_sum
      intro j hj;exact (tests j).rare ks initial (cert i hi j hj)
    have eq : (fun y=>g i y-risk i y) = (fun y=>g i y+(-1:ℝ)*risk i y) := by
      funext y;ring
    rw [eq,run_add,run_scale]
    linarith only [gate,total]
  obtain ⟨y,real,hi⟩ := run_witness ks retained initial
  refine ⟨y,real,?_⟩
  calc
    _ ≤ ∑i∈labels,w i*execute ks (fun y=>g i y-risk i y) initial :=
      Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (low i hi) (wn i hi))
    _ = execute ks (fun y => ∑i∈labels,w i*(g i y-risk i y)) initial := by
      rw [run_sum];apply Finset.sum_congr rfl;intro i _
      exact (run_scale ks _ _ _).symm
    _ ≤ execute ks retained initial := run_mono ks point initial
    _ ≤ _ := hi

end
end LogisticRenewal.PilotLedger.Switch

namespace LogisticRenewal.MixedPilot
noncomputable section

lemma dose_power {A S a h q b : ℝ} (large : 2^20≤A) (ap : 0<a)
    (bn : 0≤b) (low : A^880≤q) (high : S≤A^330*a) (shape : Dose S a h q b) :
    A^275*b≤4096*a := by
  have one : 1≤A := by linarith only [large]
  have pos : 0<A := zero_lt_one.trans_le one
  have up : 1≤A^330 := one_le_pow₀ one
  rcases shape.upper with sq|lin
  · apply le_of_sq_le_sq _ (by positivity)
    have v := mul_le_mul_of_nonneg_right low (sq_nonneg b)
    have w := mul_le_mul_of_nonneg_right high ap.le
    have enough : (A^330)*((A^275*b)^2)≤(A^330)*(4096*a)^2 := by
      nlinarith only [sq,v,w,mul_nonneg (pow_nonneg pos.le 330) (sq_nonneg a)]
    exact le_of_mul_le_mul_left (a:=A^330) enough (pow_pos pos _)
  · have v := mul_le_mul_of_nonneg_right low bn
    have u : A^605≤A^880 := pow_le_pow_right₀ one (by decide:605≤880)
    have y := mul_le_mul_of_nonneg_right u bn
    have enough : (A^330)*(A^275*b)≤(A^330)*(4096*a) := by
      nlinarith only [v,lin,high,y,mul_le_mul_of_nonneg_right up ap.le]
    exact le_of_mul_le_mul_left (a:=A^330) enough (pow_pos pos _)

lemma unmarked_power {A S a h q b : ℝ} (large : 2^20≤A) (ap : 0<a)
    (bn : 0≤b) (low : A^880≤q) (near : A^32*S≤a) (shape : Dose S a h q b) :
    A^456*b≤4096*a := by
  have one : 1≤A := by linarith only [large]
  have pos : 0<A := zero_lt_one.trans_le one
  rcases shape.upper with sq|lin
  · apply le_of_sq_le_sq _ (by positivity)
    have v := mul_le_mul_of_nonneg_right low (sq_nonneg b)
    have w : A^32*(q*b^2)≤A^32*(65536*S*a) :=
      mul_le_mul_of_nonneg_left sq (pow_nonneg pos.le _)
    have z := mul_le_mul_of_nonneg_left v (pow_nonneg pos.le 32)
    nlinarith only [z,w,mul_le_mul_of_nonneg_right near ap.le,sq_nonneg a]
  · have small : S≤a := by
      by_cases h : 0≤S
      · nlinarith only [near,mul_le_mul_of_nonneg_right (one_le_pow₀ one (n:=32)) h]
      · linarith only [h,ap]
    have u : A^456≤A^880 := pow_le_pow_right₀ one (by decide:456≤880)
    nlinarith only [mul_le_mul_of_nonneg_right low bn,mul_le_mul_of_nonneg_right u bn,lin,small]

lemma tail_power {A V b t : ℝ} (large : 2^20≤A)
    (var : V≤2^20*A^619) (jump : b≤2^20*A^172)
    (dose : t=1/A^195) :
    t*b≤1 ∧ t^2*V-t*(A^440/16)≤ -(A^240) := by
  have one : 1≤A := by linarith only [large]
  have pos : 0<A := zero_lt_one.trans_le one
  subst t
  constructor
  · rw [one_div_mul_eq_div,div_le_one (pow_pos pos 195)]
    have w := mul_le_mul_of_nonneg_right large (pow_nonneg pos.le 172)
    have u : A^173≤A^195 := pow_le_pow_right₀ one (by decide:173≤195)
    nlinarith only [jump,w,u]
  · have lhs : (1/A^195)^2*V ≤ 2^20*A^229 := by
      rw [one_div_pow,one_div_mul_eq_div,div_le_iff₀ (sq_pos_of_pos (pow_pos pos _))]
      convert var using 1;ring
    have rhs : 1/A^195*(A^440/16)=A^245/16 := by
      field_simp
    have a : 2^20*A^229≤A^240 := by
      have u : A^230≤A^240 := pow_le_pow_right₀ one (by decide:230≤240)
      have j := mul_le_mul_of_nonneg_right large (pow_nonneg pos.le 229)
      nlinarith only [u,j]
    have b : 32*A^240≤A^245 := by
      have u : A^241≤A^245 := pow_le_pow_right₀ one (by decide:241≤245)
      have j := mul_le_mul_of_nonneg_right (show 32≤A by linarith only [large]) (pow_nonneg pos.le 240)
      nlinarith only [u,j]
    rw [rhs]
    linarith only [lhs,a,b]

lemma rare_power {A : ℝ} (large : 2^20≤A) :
    A^3000*Real.exp (-(A^240))≤1/A^16 := by
  have one : 1≤A := by linarith only [large]
  have pos : 0<A := zero_lt_one.trans_le one
  have upper : 3016*Real.log A≤A^240 := by
    have g := Real.log_le_sub_one_of_pos pos
    have v := mul_le_mul_of_nonneg_right (show 3016≤A by linarith only [large]) pos.le
    have sq : 3016*A≤A^2 := by nlinarith only [v]
    have lim : A^2≤A^240 := pow_le_pow_right₀ one (by decide:2≤240)
    linarith only [g,sq,lim]
  have vw : A^3016≤Real.exp (A^240) := by
    have h := Real.exp_le_exp.mpr upper
    rw [show (3016:ℝ)=((3016:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log pos] at h
    exact h
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (pow_pos pos _)]
  convert vw using 1 <;> ring

end
end LogisticRenewal.MixedPilot

namespace LogisticRenewal.PilotLedger.Switch
noncomputable section
variable {S I : Type*} [DecidableEq I]

def weighted (a : Finset I) (w : I→ℝ) (book : S→I→ℝ) (s : S) :=
    ∑i∈a,w i*book s i

structure Records (k : Switch S) (j : I) (book : S→I→ℝ) (d : S→ℝ) : Prop where
  yes : ∀s, book (k.yes s)=Function.update (book s) j (book s j-(1-k.chance s)*d s)
  no : ∀s, book (k.no s)=Function.update (book s) j (book s j+k.chance s*d s)

lemma weighted_update (A : Finset I) (j : I) (hj : j∈A)
    (w x : I→ℝ) (z : ℝ) :
    (∑i∈A,w i*(Function.update x j (x j+z) i))-(∑i∈A,w i*x i)= w j*z := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑i∈A,if i=j then w j*z else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases eq : i=j
      · subst i;simp [mul_add]
      · simp [eq]
    _ = _ := by simp [hj]

lemma feature {k : Switch S} {id : I} {book : S→I→ℝ} {d : S→ℝ}
    (store : Records k id book d) (A : Finset I) (here : id∈A) (w : I→ℝ)
    {t V : ℝ} (tn : 0≤t) (wn : 0≤w id) (dn : ∀s,0≤d s)
    (jump : ∀s,t*(w id*(k.chance s*d s))≤1)
    (var : ∀s,(w id)^2*(k.chance s*d s*d s)≤V) :
    VarianceBound t (weighted A w book) k V := by
  have facts (s:S) :
      weighted A w book (k.yes s)-weighted A w book s = w id*(-(1-k.chance s)*d s) ∧
      weighted A w book (k.no s)-weighted A w book s = w id*(k.chance s*d s) := by
    constructor
    · unfold weighted
      rw [store.yes s,show book s id-(1-k.chance s)*d s =
        book s id+(-(1-k.chance s)*d s) by ring]
      exact weighted_update A id here w (book s) _
    · unfold weighted;rw [store.no s]
      exact weighted_update A id here w (book s) _
  constructor
  · intro s;rw [(facts s).1]
    have h := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (k.one s))) (dn s)
    exact (mul_nonpos_of_nonneg_of_nonpos tn (mul_nonpos_of_nonneg_of_nonpos wn h)).trans zero_le_one
  · intro s;rw [(facts s).2];exact jump s
  · intro s;rw [(facts s).1,(facts s).2];ring
  · intro s;rw [(facts s).1,(facts s).2]
    have a := chance_funds (k.one s) (dn s) (mul_nonneg (k.zero s) (dn s)) le_rfl
    have m := mul_le_mul_of_nonneg_left a.2.1 (sq_nonneg (w id))
    nlinarith only [m,var s]

lemma energy_sums {J : Type*} (A : Finset J) (x v : J→ℝ) {C B K : ℝ}
    (energy : ∑j∈A,x j^2≤C) (p : 0≤K) (bounds : ∀j∈A,v j≤K*x j^2)
    (rise : 0≤B) :
    (∑j∈A,v j)≤K*C ∧ ∀j∈A,B*x j≤B*Real.sqrt C := by
  constructor
  · calc
      _ ≤ ∑j∈A,K*x j^2 := Finset.sum_le_sum bounds
      _ ≤ _ := by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left energy p
  · intro j hj
    have low : x j^2≤C := (Finset.single_le_sum (f:=fun e=>x e^2) (fun e _=>sq_nonneg _) hj).trans energy
    have eq := Real.sq_sqrt ((sq_nonneg (x j)).trans low)
    exact mul_le_mul_of_nonneg_left (le_of_sq_le_sq (by linarith only [low,eq]) (Real.sqrt_nonneg C)) rise

lemma survivors {r q P : ℝ} (q0 : 0<q)
    (stop : P≤1-r/q) : r≤q*(1-P) := by
  nlinarith only [mul_le_mul_of_nonneg_left stop q0.le,div_mul_cancel₀ r q0.ne']

end
end LogisticRenewal.PilotLedger.Switch
