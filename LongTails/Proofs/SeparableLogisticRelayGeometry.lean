import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace LongTails.Proofs.SeparableLogisticLevelMoments

lemma kernel (t : ℕ) : (∑ j ∈ Finset.range t,((j:ℝ)+1)^2*(1/2:ℝ)^j) ≤ 12 := by
  let f := fun j : ℕ => (2*(j:ℝ)^2+8*(j:ℝ)+12)*(1/2:ℝ)^j
  have hf (j : ℕ) : ((j:ℝ)+1)^2*(1/2:ℝ)^j=f j-f (j+1) := by dsimp only [f]; rw [Nat.cast_succ,pow_succ]; ring
  simp_rw [hf]; rw [Finset.sum_range_sub']
  have ht : 0 ≤ f t := by dsimp [f]; positivity
  have hzero : f 0=12 := by norm_num [f]
  linarith

lemma discounted (E : ℕ → ℝ) (N : ℕ) {q d r H C v z : ℝ} (hq : 0 ≤ q) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (split : q*d=r) (hH : 0 ≤ H) (hC : 0 ≤ C) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hkernel : ∀ t : ℕ,(∑ j ∈ Finset.range t,((j:ℝ)+1)^2*q^j) ≤ H)
    (hsmall : H*C*v ≤ 1/2) (h₀ : E 0 ≤ z)
    (hrec : ∀ t < N,E (t+1) ≤ C*∑ j ∈ Finset.range (t+1),
      (((j+1:ℕ):ℝ)+1)^2*r^(j+1)*(1+v*E (t-j))) :
    E N ≤ 2*H*C+z*d^N := by
  let k (j : ℕ) := ((j:ℝ)+1)^2*q^j
  have hk (j : ℕ) : 0 ≤ k j := by dsimp only [k]; positivity
  have hsum (t : ℕ) : (∑ j ∈ Finset.range (t+1),k (j+1)) ≤ H := by
    have h := hkernel (t+2)
    change (∑ j ∈ Finset.range (t+2),k j) ≤ H at h
    rw [Finset.sum_range_succ'] at h
    linarith only [h,hk 0]
  have hdp := hd.1
  induction N using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => simpa using h₀.trans (le_add_of_nonneg_left (by positivity : 0 ≤ 2*H*C))
    | succ t =>
      let B := 1+v*(2*H*C)+v*z*d^(t+1)
      have hB : 0 ≤ B := by dsimp only [B]; positivity
      have term (j : ℕ) (hj : j ∈ Finset.range (t+1)) :
          (((j+1:ℕ):ℝ)+1)^2*r^(j+1)*(1+v*E (t-j)) ≤ k (j+1)*B := by
        have hji := Finset.mem_range_succ_iff.mp hj
        have he := ih (t-j) (by omega) (fun j hj => hrec j (by omega))
        have hpow : d^(j+1)*d^(t-j)=d^(t+1) := by rw [← pow_add]; congr 1; omega
        have disc : d^(j+1)*(1+v*E (t-j)) ≤ B := by
          calc
            _ ≤ d^(j+1)*(1+v*(2*H*C+z*d^(t-j))) := by gcongr
            _ = d^(j+1)*(1+v*(2*H*C))+v*z*(d^(j+1)*d^(t-j)) := by ring
            _ ≤ B := by
              rw [hpow]
              exact add_le_add (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hd.1 hd.2)) le_rfl
        rw [← split,mul_pow]
        simpa only [k,mul_assoc] using mul_le_mul_of_nonneg_left disc (hk (j+1))
      have ht := Finset.sum_le_sum term
      rw [← Finset.sum_mul] at ht
      have h := (hrec t (Nat.lt_succ_self t)).trans (mul_le_mul_of_nonneg_left
        (ht.trans (mul_le_mul_of_nonneg_right (hsum t) hB)) hC)
      dsimp only [B] at h
      nlinarith only [h,mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 2*H*C by positivity),
        mul_le_mul_of_nonneg_right hsmall (show 0 ≤ z*d^(t+1) by positivity),
        show 0 ≤ z*d^(t+1) by positivity]

lemma propagate (E : ℕ → ℝ) {C b z : ℝ} (hC : 0 ≤ C) (hz : 0 ≤ z)
    (hsmall : 12*C*b^2 ≤ 1/2) (h₀ : E 0 ≤ z)
    (hrec : ∀ t,E (t+1) ≤ C*∑ j ∈ Finset.range (t+1),
      (((j+1:ℕ):ℝ)+1)^2*(1/4:ℝ)^(j+1)*(1+b^2*E (t-j))) :
    ∀ t,E t ≤ 24*C+z*(1/2:ℝ)^t := by
  intro t
  simpa only [show (2:ℝ)*12=24 by norm_num] using
    discounted E t (q := 1/2) (d := 1/2) (by norm_num) (by constructor <;> norm_num)
      (by norm_num : (1/2:ℝ)*(1/2)=1/4) (by norm_num) hC (sq_nonneg b) hz kernel hsmall h₀ (fun i _ => hrec i)

end LongTails.Proofs.SeparableLogisticLevelMoments

namespace LongTails.Proofs.SeparableLogisticLevelWeights

noncomputable def tailWeight (i : ℕ) : ℝ := 1/((i : ℝ)+1)^2

lemma reciprocal_sum (n : ℕ) : (∑ i ∈ Finset.range n,tailWeight i) ≤ 2 := by
  let f := fun i : ℕ => (2:ℝ)/((i:ℝ)+1)
  have h (i : ℕ) : tailWeight i ≤ f i-f (i+1) := by
    have hp : 0 < (i:ℝ)+1 := by positivity
    dsimp only [tailWeight,f]; rw [Nat.cast_succ]
    field_simp
    nlinarith [Nat.cast_nonneg i (α := ℝ)]
  have hh := Finset.sum_le_sum (s := Finset.range n) (fun i _ => h i)
  rw [Finset.sum_range_sub',show f 0=2 by norm_num [f]] at hh
  linarith [show 0 ≤ f n by dsimp only [f]; positivity]

noncomputable def density (k : ℕ) (i : Fin (k+1)) : ℝ := tailWeight i.val+tailWeight (k-i.val)+1/(k+1:ℝ)

lemma minimum (k : ℕ) (i : Fin (k+1)) : 1/(k+1:ℝ) ≤ density k i := by
  dsimp only [density,tailWeight]; linarith [show (0:ℝ) ≤ 1/((i:ℝ)+1)^2 by positivity,show (0:ℝ) ≤ 1/(((k-i.val:ℕ):ℝ)+1)^2 by positivity]

lemma integrable (k : ℕ) : (∑ i,density k i) ≤ 5 := by
  have ha : (∑ i : Fin (k+1),tailWeight i.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range]; simpa using reciprocal_sum (k+1)
  have hb : (∑ i : Fin (k+1),tailWeight (k-i.val))=(∑ i : Fin (k+1),tailWeight i.val) := by
    rw [← Equiv.sum_comp (Fin.revPerm (n := k+1)) (fun i => tailWeight i.val)]
    apply Finset.sum_congr rfl; intro i _; congr 1; change k-i.val=k+1-(i.val+1); omega
  simp only [density,Finset.sum_add_distrib,hb,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  rw [mul_one_div,div_self (by positivity : (k:ℝ)+1 ≠ 0)]
  linarith

lemma compare {i j d : ℕ} (hij : j ≤ i+d) : tailWeight i ≤ ((d:ℝ)+1)^2*tailWeight j := by
  have h : (j:ℝ) ≤ (i:ℝ)+(d:ℝ) := by exact_mod_cast hij
  have h₁ : (j:ℝ)+1 ≤ ((i:ℝ)+1)*((d:ℝ)+1) := by nlinarith [mul_nonneg (Nat.cast_nonneg i (α := ℝ)) (Nat.cast_nonneg d)]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  unfold tailWeight
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h₂]

lemma ratio (k : ℕ) (i j : Fin (k+1)) (d : ℕ) (h₁ : i.val ≤ j.val+d) (h₂ : j.val ≤ i.val+d) :
    density k i ≤ ((d:ℝ)+1)^2*density k j := by
  have h₃ : k-j.val ≤ k-i.val+d := by omega
  have h₄ : 1 ≤ ((d:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg d (α := ℝ),sq_nonneg (d:ℝ)]
  dsimp only [density]
  nlinarith only [compare h₂,compare h₃,mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ 1/(k+1:ℝ))]

noncomputable def copies (k N : ℕ) (i : Fin (k+1)) := ⌈N*density k i⌉₊

lemma copies_bounds {k N : ℕ} (hN : k+1 ≤ N) (i : Fin (k+1)) :
    (N:ℝ)*density k i ≤ copies k N i ∧ (copies k N i : ℝ) ≤ 2*N*density k i := by
  have hN' : (k:ℝ)+1 ≤ N := by exact_mod_cast hN
  have hmul := mul_le_mul_of_nonneg_left (minimum k i) (Nat.cast_nonneg N)
  rw [mul_one_div] at hmul
  have h₁ := ((one_le_div (by positivity : (0:ℝ)<k+1)).mpr hN').trans hmul
  refine ⟨Nat.le_ceil _,?_⟩
  have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ (N:ℝ)*density k i)
  dsimp only [copies]; linarith

end LongTails.Proofs.SeparableLogisticLevelWeights

namespace LongTails.Proofs.SeparableLogisticDistanceKernel

open LongTails.Proofs.SeparableLogisticLevelMoments

def sep (i j : ℕ) := (i-j)+(j-i)

lemma shell (k i d : ℕ) : ((Finset.range (k+1)).filter (fun j => sep i j=d)).card ≤ 2 := by
  have hs : (Finset.range (k+1)).filter (fun j => sep i j=d) ⊆ {i-d,i+d} := by
    intro j hj
    have hh := (Finset.mem_filter.mp hj).2
    dsimp only [sep] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hs).trans (by simpa using Finset.card_insert_le (i-d) ({i+d} : Finset ℕ))

lemma radial (k : ℕ) (i : Fin (k+1)) (f : ℕ → ℝ) (hf : ∀ d,0 ≤ f d) :
    (∑ j : Fin (k+1),f (sep i j)) ≤ 2*∑ d ∈ Finset.range (k+1),f d := by
  let S := Finset.range (k+1)
  have hsep (j : ℕ) (hj : j ∈ S) : sep i j ∈ S := by
    dsimp only [S] at hj ⊢; simp only [Finset.mem_range] at hj ⊢
    dsimp only [sep]; have := i.isLt; omega
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => f (sep i j))]
  change (∑ j ∈ S,f (sep i j)) ≤ 2*∑ d ∈ S,f d
  calc
    _ = ∑ j ∈ S,∑ d ∈ S,if sep i j=d then f d else 0 := by
      apply Finset.sum_congr rfl; intro j hj; simp [hsep j hj]
    _ = ∑ d ∈ S,∑ j ∈ S.filter (fun j => sep i j=d), f d := by
      rw [Finset.sum_comm]; simp only [Finset.sum_filter]
    _ ≤ _ := by
      rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro j _
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell k i j) (hf _)

noncomputable def decay (i j : ℕ) : ℝ := (1/8:ℝ)^(sep i j)

lemma decay_symm (i j : ℕ) : decay i j=decay j i := by simp only [decay,sep,add_comm]

lemma weighted (k : ℕ) (π : Fin (k+1) → ℝ) (hp : ∀ i,0 ≤ π i)
    (hπ : ∀ i j : Fin (k+1),π j ≤ 2*((sep i j:ℕ)+1:ℝ)^2*π i) (i : Fin (k+1)) :
    (∑ j,π j*decay i j) ≤ 48*π i := by
  let f := fun d : ℕ => ((d:ℝ)+1)^2*(1/2:ℝ)^d
  have hf (d : ℕ) : 0 ≤ f d := by dsimp only [f]; positivity
  have hh := radial k i f hf
  have h (j : Fin (k+1)) : π j*decay i j ≤ f (sep i j)*(2*π i) := by
    have hd : decay i j ≤ (1/2:ℝ)^(sep i j) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hb := mul_le_mul (hπ i j) hd (by dsimp [decay]; positivity)
      (mul_nonneg (by positivity) (hp i))
    dsimp only [f]; linarith only [hb]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rw [← Finset.sum_mul] at hsum
  have hk := kernel (k+1)
  change (∑ d ∈ Finset.range (k+1), f d) ≤ 12 at hk
  have hr := mul_le_mul_of_nonneg_right (show (∑ j : Fin (k+1),f (sep i j)) ≤ 24 by linarith) (by linarith [hp i] : 0 ≤ 2*π i)
  linarith only [hsum,hr]

end LongTails.Proofs.SeparableLogisticDistanceKernel

namespace LongTails.Proofs.SeparableLogisticGraphFlux

variable {ι : Type*} [Fintype ι]

def current (A : ι → ι → ℝ) (v : ι → ℝ) (i : ι) : ℝ := ∑ j,A i j*(v i-v j)

def energy (A : ι → ι → ℝ) (v : ι → ℝ) : ℝ := ∑ i,∑ j,A i j*(v i-v j)^2

lemma pairing (A : ι → ι → ℝ) (hA : ∀ i j,A i j=A j i) (u v : ι → ℝ) :
    (∑ i,∑ j,A i j*(u i-u j)*(v i-v j))=2*∑ i,v i*current A u i := by
  let f := fun i j => A i j*(u i-u j)*v i
  have pair (i j) : A i j*(u i-u j)*(v i-v j)=f i j+f j i := by
    dsimp only [f]; rw [← hA i j]; ring
  have row (i) : v i*current A u i=∑ j,f i j := by
    simp only [current,Finset.sum_mul,f,mul_comm (v i)]
  simp_rw [pair,row,Finset.sum_add_distrib]
  linarith only [show (∑ i,∑ j,f i j)=∑ i,∑ j,f j i from Finset.sum_comm]

lemma symmetry (A : ι → ι → ℝ) (hA : ∀ i j,A i j=A j i) (v : ι → ℝ) (a : ℝ) :
    energy A v=2*∑ i,(v i-a)*current A v i := by
  simpa only [energy,sub_sub_sub_cancel_right,sq,mul_assoc] using
    pairing A hA v (fun i => v i-a)

lemma oscillation (A : ι → ι → ℝ) (hA : ∀ i j,A i j=A j i) (v : ι → ℝ) {R m M B : ℝ}
    (hm : ∀ i,m ≤ v i) (hM : ∀ i,v i ≤ M) (hmM : m ≤ M) (hR : 0 ≤ R)
    (hpath : (M-m)^2 ≤ R*energy A v)
    (hload : (∑ i,|current A v i|) ≤ B) : M-m ≤ 2*R*B := by
  have h₁ (i : ι) : (v i-m)*current A v i ≤ (M-m)*|current A v i| := by
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (sub_nonneg.mpr (hm i))).trans
    exact mul_le_mul_of_nonneg_right (by linarith [hM i]) (abs_nonneg _)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => h₁ i
  rw [← Finset.mul_sum] at hh
  have h₂ := mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hload (sub_nonneg.mpr hmM))) (show 0 ≤ 2*R by positivity)
  rw [symmetry A hA v m] at hpath
  by_cases hz : m=M
  · have hb := (Finset.sum_nonneg (s := Finset.univ) (fun (i : ι) _ => abs_nonneg (current A v i))).trans hload
    rw [hz,sub_self]; positivity
  · apply le_of_mul_le_mul_left (a := M-m) _ (sub_pos.mpr (lt_of_le_of_ne hmM hz))
    nlinarith only [h₂,hpath]

lemma throughput (π Q : ι → ℝ) (hπ : ∀ i,0 < π i) (hπsum : ∑ i,π i=1) {N D : ℝ}
    (hN : ∑ i,Q i=N) (hD : ∀ i j,Q i/π i-Q j/π j ≤ D) (i : ι) :
    π i*(N-D) ≤ Q i ∧ Q i ≤ π i*(N+D) := by
  have hsum (x : ℝ) : (∑ j,π j*x)=x := by rw [← Finset.sum_mul,hπsum,one_mul]
  have h (j : ι) : π j*(Q i/π i-D) ≤ Q j ∧ Q j ≤ π j*(Q i/π i+D) := by
    have hn := (le_div_iff₀ (hπ j)).mp (show Q i/π i-D ≤ Q j/π j by linarith [hD i j])
    have hx := (div_le_iff₀ (hπ j)).mp (show Q j/π j ≤ Q i/π i+D by linarith [hD j i])
    constructor <;> linarith
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h j).1)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h j).2)
  rw [hsum,hN] at hl hu
  have hm := (le_div_iff₀ (hπ i)).mp (show N-D ≤ Q i/π i by linarith)
  have hp := (div_le_iff₀ (hπ i)).mp (show Q i/π i ≤ N+D by linarith)
  constructor <;> linarith

end LongTails.Proofs.SeparableLogisticGraphFlux

namespace LongTails.Proofs.SeparableLogisticIncidence

open LongTails.Proofs.SeparableLogisticGraphFlux
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Space (ι : Type*) := EuclideanSpace ℝ (ι ⊕ (ι × ι) ⊕ Unit)

noncomputable def physical (A : ι → ι → ℝ) (π : ι → ℝ) (s : ℝ) (v : ι → ℝ) : Space ι :=
  WithLp.toLp 2 (Sum.elim (fun i => Real.sqrt (s*π i)*v i)
    (Sum.elim (fun ij : ι × ι => Real.sqrt (A ij.1 ij.2/2)*(v ij.1-v ij.2)) (fun _ => 0)))

noncomputable def calibrator (π : ι → ℝ) (s : ℝ) (c : ι → ℝ) (z : ℝ) : Space ι :=
  WithLp.toLp 2 (Sum.elim (fun i => Real.sqrt (π i/s)*c i)
    (Sum.elim (fun _ : ι × ι => 0) (fun _ => z)))

noncomputable def row (A : ι → ι → ℝ) (π : ι → ℝ) (s : ℝ) (j : ι) : Space ι :=
  physical A π s (fun i => if i=j then 1/π j else 0)

omit [DecidableEq ι] in
lemma inner_physical (A : ι → ι → ℝ) (π : ι → ℝ) (s : ℝ)
    (hA : ∀ i j,0 ≤ A i j) (hπ : ∀ i,0 ≤ π i) (hs : 0 ≤ s) (u v : ι → ℝ) :
    ⟪physical A π s u,physical A π s v⟫ = (∑ i,s*π i*u i*v i)+
      ∑ i,∑ j,A i j/2*(u i-u j)*(v i-v j) := by
  change (∑ i, (physical A π s v i)*(physical A π s u i))=_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [physical,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero]
  congr 1
  · apply Finset.sum_congr rfl; intro i _
    nlinarith only [congrArg (fun x : ℝ => x*(u i*v i)) (Real.sq_sqrt (mul_nonneg hs (hπ i)))]
  · apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    nlinarith only [congrArg (fun x : ℝ => x*((u i-u j)*(v i-v j))) (Real.sq_sqrt (div_nonneg (hA i j) (by norm_num) : 0 ≤ A i j/2))]

lemma evaluation (A : ι → ι → ℝ) (π : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (hπ : ∀ i,0 < π i)
    (hA : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i) (v : ι → ℝ) (i : ι) :
    ⟪physical A π s v,row A π s i⟫=s*v i+current A v i/π i := by
  rw [row,inner_physical A π s hA (fun i => (hπ i).le) hs]
  let w := fun j : ι => if j=i then 1/π i else 0
  let f := fun j k => (A j k/2)*(v j-v k)*w j
  have eq (j k : ι) : (A j k/2)*(v j-v k)*(w j-w k)=f j k+f k j := by
    dsimp only [f]; rw [← hsym j k]; ring
  have hsum : (∑ j,∑ k,f k j)=(∑ j,∑ k,f j k) := Finset.sum_comm
  change (∑ j,s*π j*v j*w j)+(∑ j,∑ k,A j k/2*(v j-v k)*(w j-w k))=_
  simp_rw [eq,Finset.sum_add_distrib,hsum]
  have hf : (∑ j,∑ k,f j k)=(current A v i/π i)/2 := by
    dsimp only [f,w]; simp_rw [mul_ite,mul_zero,Finset.sum_ite_irrel,Finset.sum_const_zero]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    unfold current; rw [Finset.sum_div,Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hf]
  dsimp only [w]; simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  field_simp [(hπ i).ne']; ring

lemma prescribed (A : ι → ι → ℝ) (π : ι → ℝ) {s : ℝ} (hs : 0 < s) (hπ : ∀ i,0 < π i)
    (c : ι → ℝ) (z : ℝ) (i : ι) : ⟪calibrator π s c z,row A π s i⟫=c i := by
  change (∑ j,(row A π s i j)*(calibrator π s c z j))=_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [row,physical,calibrator,mul_ite,ite_mul]
  have hh : Real.sqrt (s*π i)*Real.sqrt (π i/s)=π i := by
    rw [← Real.sqrt_mul (mul_nonneg hs.le (hπ i).le),show s*π i*(π i/s)=(π i)^2 by field_simp,
      Real.sqrt_sq (hπ i).le]
  field_simp [(hπ i).ne'] at *
  nlinarith only [congrArg (fun x : ℝ => x*c i) hh]

omit [DecidableEq ι] in
lemma length_calibrator (π : ι → ℝ) {s : ℝ} (hs : 0 < s) (hπ : ∀ i,0 ≤ π i)
    (c : ι → ℝ) (z : ℝ) : ‖calibrator π s c z‖^2=(∑ i,π i*(c i)^2)/s+z^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change (∑ j,(calibrator π s c z j)*(calibrator π s c z j))=_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Finset.sum_div]
  simp only [calibrator,PiLp.toLp_apply,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,
    Fintype.sum_unique,zero_add,← sq,zero_pow (by decide : 2 ≠ 0)]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [mul_pow,Real.sq_sqrt (div_nonneg (hπ i) hs.le)]; ring

end LongTails.Proofs.SeparableLogisticIncidence

namespace LongTails.Proofs.SeparableLogisticChainRows

open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticGraphFlux
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def conductance (K : ι → ι → ℝ) (π : ι → ℝ) (i j : ι) := π i*π j*K i j

lemma gram (K : ι → ι → ℝ) (π : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (hπ : ∀ i,0 < π i)
    (hK : ∀ i j,0 ≤ K i j) (hsym : ∀ i j,K i j=K j i) (hdiag : ∀ i,K i i=0)
    (hbalance : ∀ i,(∑ j,π j*K i j)=π i-s) (i j : ι) :
    ⟪row (conductance K π) π s i,row (conductance K π) π s j⟫ = if i=j then 1 else -K i j := by
  let A := conductance K π
  let v := fun k : ι => if k=i then 1/π i else 0
  have ha (i j : ι) : 0 ≤ A i j := mul_nonneg (mul_nonneg (hπ i).le (hπ j).le) (hK i j)
  have has (i j : ι) : A i j=A j i := by dsimp only [A,conductance]; rw [hsym i j]; ring
  have hS : ∑ k,A j k=π j*(π j-s) := by
    rw [← hbalance j,Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; dsimp only [A,conductance]; ring
  have hC : current A v j=(∑ k,A j k)*v j-A j i/π i := by
    simp only [current,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    congr 1
    dsimp only [v]; simp [mul_ite,div_eq_mul_inv]
  change ⟪physical A π s v,row A π s j⟫=_
  rw [evaluation A π hs hπ ha has,hC,hS]
  by_cases hi : i=j
  · subst j; simp [v,A,conductance,hdiag]; field_simp [(hπ i).ne']; ring
  · simp only [v,ite_eq_right (Ne.symm hi),ite_eq_right hi,mul_zero,zero_sub]
    dsimp only [A,conductance]; rw [hsym j i]; field_simp [(hπ i).ne',(hπ j).ne']; simp

lemma axial (A : ι → ι → ℝ) (π : ι → ℝ) {s : ℝ} (hs : 0 < s) (hπ : ∀ i,0 < π i)
    (hsum : ∑ i,π i=1) (hA : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i) :
    let u := physical A π s (fun _ => (Real.sqrt s)⁻¹)
    ‖u‖=1 ∧ ∀ i,⟪u,row A π s i⟫=Real.sqrt s := by
  let t := Real.sqrt s
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have ht' : t^2=s := Real.sq_sqrt hs.le
  dsimp only
  constructor
  · have h := inner_physical A π s hA (fun i => (hπ i).le) hs.le (fun _ => t⁻¹) (fun _ => t⁻¹)
    simp only [sub_self,mul_zero,Finset.sum_const_zero,add_zero] at h
    have he (i : ι) : s*π i*t⁻¹*t⁻¹=π i := by rw [← ht']; field_simp
    simp only [he,hsum,real_inner_self_eq_norm_sq] at h
    change ‖physical A π s (fun _ => t⁻¹)‖=1
    nlinarith [norm_nonneg (physical A π s (fun _ => t⁻¹))]
  · intro i
    rw [evaluation A π hs.le hπ hA hsym]
    simp only [current,sub_self,mul_zero,Finset.sum_const_zero,zero_div,add_zero]
    change s*t⁻¹=t
    rw [← ht']; field_simp

end LongTails.Proofs.SeparableLogisticChainRows
