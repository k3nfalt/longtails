import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SnapshotEdges
import LongTails.Proofs.SeparableLogisticIsotonic.PilotLowAtom

namespace LogisticRenewal.PilotLedger.Frozen
noncomputable section
open scoped BigOperators

structure Root (I : Type*) where
  mass : ℝ
  height : ℝ
  weight : I  →  ℝ

variable {I K : Type*} [Fintype I] [Fintype K]

def dot (w x : I  →  ℝ) := ∑j,w j*x j
def square (w a : I  →  ℝ) := ∑j,(w j*a j)^2
def mix (old : K  →  Root I) (k : K  →  ℝ) (j : I) := ∑i,k i*(old i).weight j

structure Valid (a : I  →  ℝ) (v : Root I) : Prop where
  mass_pos : 0<v.mass
  height_pos : 0<v.height
  pos : ∀j,0 ≤ v.weight j
  energy : square v.weight a  ≤  3*(v.mass*v.height)

def Separate (v : K  →  Root I) := ∀i k:K,i≠k → ∀j:I,(v i).weight j=0 ∨ (v k).weight j=0

lemma sparse_square (w : K  →  ℝ) (separate : ∀i k:K,i≠k → w i=0 ∨ w k=0) :
    (∑i,w i)^2=∑i,(w i)^2 := by
  classical
  by_cases all : ∀i,w i=0
  · simp [all]
  · push Not at all
    obtain ⟨k,live⟩ := all
    have other i (ik:i≠k) := (separate i k ik).resolve_right live
    rw [Finset.sum_eq_single k (fun i _ ik=>other i ik) (by simp),
      Finset.sum_eq_single k (fun i _ ik=>by simp [other i ik]) (by simp)]

lemma eval_mix (v : K  →  Root I) (k : K  →  ℝ) (x : I  →  ℝ) :
    dot (mix v k) x=∑i,k i*dot (v i).weight x := by
  unfold dot mix
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

lemma mix_squares (v : K  →  Root I) (k : K  →  ℝ) (a : I  →  ℝ) (sep : Separate v) :
    square (mix v k) a=∑i,(k i)^2*square (v i).weight a := by
  unfold square mix
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [sparse_square]
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · intro i l neq
    rcases sep i l neq j with zero|zero
    · simp [zero]
    · simp [zero]

def pay [DecidableEq I] (id : I) (x : I  →  ℝ) (j : I) :=
   (if j=id then 1 else 0)+x j

lemma fresh_square [DecidableEq I] {id : I} {x a : I  →  ℝ} (fresh : x id=0) :
    square (pay id x) a=(a id)^2+square x a := by
  unfold square pay
  calc
    _=∑j,((if j=id then (a id)^2 else 0)+(x j*a j)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases eq : j=id
      · subst j;simp [fresh]
      · simp [eq]
    _=_ := by simp [Finset.sum_add_distrib]

lemma fresh_dot [DecidableEq I] (id : I) (x y : I  →  ℝ) :
    dot (pay id x) y=y id+dot x y := by
  unfold dot pay
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
  simp

def merge [DecidableEq I] (id : I) (old : K  →  Root I) (f : K  →  ℝ) (M H : ℝ) : Root I :=
  ⟨M,H,pay id (mix old f)⟩

lemma merge_valid [DecidableEq I] (id : I) (old : K  →  Root I) (f : K  →  ℝ)
    {a : I  →  ℝ} {M H : ℝ} (mp : 0<M) (hp : 0<H)
    (valid : ∀k,Valid a (old k)) (fn : ∀k,0 ≤ f k) (sep : Separate old)
    (fresh : ∀k,(old k).weight id=0)
    (allowance : (a id)^2/3+∑k,(f k)^2*((old k).mass*(old k).height) ≤ M*H) :
    Valid a (merge id old f M H) := by
  refine ⟨mp,hp,?_,?_⟩
  · intro j
    change 0 ≤ (if j=id then (1:ℝ) else 0)+∑k,f k*(old k).weight j
    apply add_nonneg (by split <;> norm_num)
    exact Finset.sum_nonneg (fun k _=>mul_nonneg (fn k) ((valid k).pos j))
  · have zero : mix old f id=0 := by simp [mix,fresh]
    change square (pay id (mix old f)) a ≤ 3*(M*H)
    rw [fresh_square zero,mix_squares old f a sep]
    have cut := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>
      mul_le_mul_of_nonneg_left (valid k).energy (sq_nonneg (f k)))
    have total : (∑k,(f k)^2*(3*((old k).mass*(old k).height)))=
        3*∑k,(f k)^2*((old k).mass*(old k).height) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [total] at cut
    nlinarith only [allowance,cut]

lemma replay [DecidableEq I] (id : I) (old : K  →  Root I) (f : K  →  ℝ)
    (x : K  →  ℝ) (book : I  →  ℝ) {Y M H delta atom charge : ℝ}
    (positive : ∀k,0 ≤ f k) (dn : 0 ≤ delta)
    (past : ∀k,x k ≤ dot (old k).weight book+delta*(old k).mass)
    (clip : Y ≤ (∑k,f k*x k)+book id+charge) (tiny : charge ≤ delta*atom)
    (cost : atom+∑k,f k*(old k).mass ≤ M) :
    Y ≤ dot (merge id old f M H).weight book+delta*M := by
  change Y ≤ dot (pay id (mix old f)) book+_
  rw [fresh_dot,eval_mix]
  have agg := Finset.sum_le_sum (s:=Finset.univ) (fun k _=>mul_le_mul_of_nonneg_left (past k) (positive k))
  simp only [mul_add,Finset.sum_add_distrib] at agg
  have m : (∑k,f k*(delta*(old k).mass))=delta*∑k,f k*(old k).mass := by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro k _;ring
  rw [m] at agg
  nlinarith only [clip,tiny,agg,mul_le_mul_of_nonneg_left cost dn]

end
end LogisticRenewal.PilotLedger.Frozen



namespace LogisticRenewal.PilotLedger.Frozen
noncomputable section
open scoped BigOperators

variable {I K : Type*} [Fintype I] [Fintype K]

def factor (v : K  →  Root I) (last height : ℝ) (i : K) :=
  (2*last-(v i).height)/(2*last-height)

lemma ordinary_or_low [DecidableEq I] (id : I) (v : K  →  Root I) (a x : I  →  ℝ)
    (cash : K  →  ℝ) {M H B l Y charge drift : ℝ} (mp : 0<M) (hp : 0<H) (bn : 0 ≤ B)
    (hl : H ≤ l) (height : ∀k,(v k).height ≤ H)
    (mass : (∑k,(v k).mass)+B=M)
    (energy : (∑k,(v k).mass*(v k).height)+B*l=M*H)
    (mark : (a id)^2 ≤ B*l)
    (valid : ∀k, Valid a (v k)) (separate : Separate v)
    (fresh : ∀k,(v k).weight id=0) (bias : 0 ≤ drift)
    (previous : ∀k,cash k ≤ dot (v k).weight x+drift*(v k).mass)
    (migrate : Y ≤ (∑k,factor v l H k*cash k)+x id+charge)
    (small : charge ≤ drift*(B/2)) :
    let parent := merge id v (factor v l H) M H
    Valid a parent ∧ Y ≤ dot parent.weight x+drift*M := by
  intro parent
  have lp := hp.trans_le hl
  have fn (k:K) : 0 ≤ factor v l H k := div_nonneg
    (by linarith only [height k,hl,lp]) (by linarith only [hl,lp])
  have m (k:K) := (valid k).mass_pos.le
  have h (k:K) := (valid k).height_pos.le
  have squared := MixedPilot.atomEnergyAllowance _ _ bn lp hl m h height mass energy
  have linear := MixedPilot.atomMassAllowance _ _ bn hp.le lp hl mass energy
  have bonus : (a id)^2/3+ ∑k,(factor v l H k)^2*((v k).mass*(v k).height) ≤ M*H := by
    unfold factor
    linarith only [squared,mark]
  exact ⟨merge_valid id v _ mp hp valid fn separate fresh bonus,
    replay id v _ cash x fn bias previous migrate small linear⟩

def clipFactor (v : K  →  Root I) (use : K  →  Bool) (z : ℝ) (k : K) :=
  if use k then 1/max (v k).height z else 0

omit [Fintype K] in
lemma clip_bounds (v : K  →  Root I) (use : K  →  Bool) (z : ℝ) {a : I  →  ℝ}
    (valid : ∀k,Valid a (v k)) (i : K) :
    0 ≤ clipFactor v use z i ∧ clipFactor v use z i ≤ 1/(v i).height := by
  have hp := (valid i).height_pos
  have le := le_max_left (v i).height z
  unfold clipFactor
  split
  · exact ⟨(one_div_pos.mpr (hp.trans_le le)).le,one_div_le_one_div_of_le hp le⟩
  · exact ⟨le_rfl,(one_div_pos.mpr hp).le⟩

lemma query (v : K  →  Root I) (a x : I  →  ℝ) (cash k : K  →  ℝ) {C delta : ℝ}
    (ok : ∀i,Valid a (v i)) (sep : Separate v)
    (bounds : ∀i,0 ≤ k i ∧ k i ≤ 1/(v i).height)
    (price : (∑i,(v i).mass/(v i).height) ≤ C) (dn : 0 ≤ delta)
    (replay : ∀i,cash i ≤ dot (v i).weight x+delta*(v i).mass) :
    let w:=mix v k
    (∀j,0 ≤ w j) ∧ square w a ≤ 3*C ∧ (∑i,k i*cash i) ≤ dot w x+delta*C := by
  intro w
  have frac (i:K) : (k i)^2*((v i).mass*(v i).height) ≤ (v i).mass/(v i).height := by
    have hp := (ok i).height_pos
    have cap := (le_div_iff₀ hp).mp (bounds i).2
    rw [le_div_iff₀ hp]
    have q := pow_le_pow_left₀ (mul_nonneg (bounds i).1 hp.le) cap 2
    nlinarith only [mul_le_mul_of_nonneg_left q (ok i).mass_pos.le]
  have linear (i:K) : k i*(v i).mass ≤ (v i).mass/(v i).height := by
    rw [le_div_iff₀ (ok i).height_pos]
    have b := (le_div_iff₀ (ok i).height_pos).mp (bounds i).2
    nlinarith only [mul_le_mul_of_nonneg_left b (ok i).mass_pos.le]
  refine ⟨fun j=>Finset.sum_nonneg (fun i _=>mul_nonneg (bounds i).1 ((ok i).pos j)),?_,?_⟩
  · rw [show w=mix v k from rfl,mix_squares v k a sep]
    have per (i:K) : (k i)^2*square (v i).weight a ≤ 3*((v i).mass/(v i).height) := by
      nlinarith only [mul_le_mul_of_nonneg_left (ok i).energy (sq_nonneg (k i)),frac i]
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per i)
    rw [←Finset.mul_sum] at s
    linarith only [s,price]
  · rw [show w=mix v k from rfl,eval_mix]
    have per (i:K) : k i*cash i ≤ k i*dot (v i).weight x+delta*((v i).mass/(v i).height) := by
      nlinarith only [mul_le_mul_of_nonneg_left (replay i) (bounds i).1,
        mul_le_mul_of_nonneg_left (linear i) dn]
    have s := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per i)
    rw [Finset.sum_add_distrib,←Finset.mul_sum] at s
    linarith only [s,mul_le_mul_of_nonneg_left price dn]

end
end LogisticRenewal.PilotLedger.Frozen

namespace LogisticRenewal.PilotLedger.Frozen
noncomputable section
open scoped BigOperators
variable {I : Type*} [Fintype I]
lemma variance_factor {A C : ℝ} (big : 2^20 ≤ A) (cc : C ≤ 2^85*A^894) :
    let t:=1/A^195
    t^2*((32768/A^275)*(3*C))-t*(A^440/16) ≤  -(2*A^240) := by
  intro t
  have one : 1 ≤ A := by linarith only [big]
  have ap := zero_lt_one.trans_le one
  have product : t^2*((32768/A^275)*(3*C)) ≤ (3*32768*2^85)*A^229 := by
    have exact : t^2*((32768/A^275)*(3*C))=(3*32768*C)/A^665 := by
      dsimp [t];field_simp
    rw [exact,div_le_iff₀ (pow_pos ap 665)]
    nlinarith only [cc]
  have bill : (3*32768*2^85:ℝ)*A^229 ≤ A^240 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)^20) big 10
    have sm : (3*32768*2^85:ℝ) ≤ A^10 := by norm_num at h ⊢;linarith only [h]
    have e := mul_le_mul_of_nonneg_right sm (pow_nonneg ap.le 229)
    have up : A^239 ≤ A^240 := pow_le_pow_right₀ one (by decide:239 ≤ 240)
    nlinarith only [e,up]
  have step : t*(A^440/16)=A^245/16 := by dsimp [t];field_simp
  have room : 64*A^240 ≤ A^245 := by
    have h := mul_le_mul_of_nonneg_right (show (64:ℝ) ≤ A by linarith only [big]) (pow_nonneg ap.le 240)
    have up : A^241 ≤ A^245 := pow_le_pow_right₀ one (by decide:241 ≤ 245)
    nlinarith only [h,up]
  rw [step]
  linarith only [product,bill,room,pow_nonneg ap.le 240]

lemma variance_at {A w a p d : ℝ} (ap : 0<A) (an : 0 ≤ a)
    (dn : 0 ≤ d) (dose : A^275*(p*d) ≤ 32768*a) (cap : d ≤ a) :
    w^2*(p*d*d) ≤ (32768/A^275)*(w*a)^2 := by
  apply le_of_mul_le_mul_left (a:=A^275) _ (pow_pos ap _)
  have dcap := mul_le_mul_of_nonneg_right dose dn
  have acap := mul_le_mul_of_nonneg_left cap an
  have first : A^275*(p*d*d) ≤ 32768*a^2 := by nlinarith only [dcap,acap]
  have cash := mul_le_mul_of_nonneg_left first (sq_nonneg w)
  have eq : A^275*(32768/A^275)=32768 := by field_simp
  nlinarith only [cash,congrArg (fun v:ℝ=>v*(w*a)^2) eq]

lemma jump_at {A C w a p d : ℝ} (big : 2^20 ≤ A) (cc : C ≤ 2^85*A^894)
    (wn : 0 ≤ w) (dose : A^275*(p*d) ≤ 32768*a) (square : (w*a)^2 ≤ 3*C) :
    (1/A^195)*(w*(p*d)) ≤ 1 := by
  have one : 1 ≤ A := by linarith only [big]
  have ap := zero_lt_one.trans_le one
  have cash := mul_le_mul_of_nonneg_left dose wn
  have base : A^275*(w*(p*d)) ≤ 32768*(w*a) := by nlinarith only [cash]
  have room : 32768*(w*a) ≤ A^470 := by
    apply le_of_sq_le_sq _ (pow_nonneg ap.le _)
    have small : (3*32768^2*2^85:ℝ) ≤ A^46 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)^20) big 46
      norm_num at h ⊢;linarith only [h]
    have j := mul_le_mul_of_nonneg_right small (pow_nonneg ap.le 894)
    nlinarith only [square,cc,j]
  have scaled := base.trans room
  rw [one_div_mul_eq_div,div_le_one (pow_pos ap 195)]
  apply le_of_mul_le_mul_left (a:=A^275) _ (pow_pos ap _)
  convert scaled using 1;ring

lemma energy_at (w a : I  →  ℝ) {C : ℝ} (energy : square w a ≤ 3*C) (j : I) :
    (w j*a j)^2 ≤ 3*C :=
  (Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>(w i*a i)^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ j)).trans energy

lemma no_duplicate_cost {I : Type*} [Fintype I] [DecidableEq I] (ls : List I)
    (g : I  →  ℝ) (unique : ls.Nodup) (pos : ∀i,0 ≤ g i) :
    (ls.map g).sum ≤ ∑i,g i := by
  have total : (ls.map g).sum=∑i∈ls.toFinset,g i := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
      simp [List.toFinset_cons,absent,ih tail]
  rw [total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>pos i)

end
end LogisticRenewal.PilotLedger.Frozen
