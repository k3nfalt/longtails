import LongTails.Proofs.SeparableLogisticPairSteps
import LongTails.Proofs.SeparableLogisticCeilingCount

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticRunSum

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticPairLeak SeparableLogisticPairSteps

lemma geom {A : ℕ → ℝ} {y : ℝ} {k : ℕ} (y0 : 0<y) (y1 : y≤1/2) (kp : 0<k) (A0 : ∀ j<k,0≤A j)
    (h : ∀ j,j+1<k → (1-y)*A (j+1)≤A j) :
    A (k-1)*min (k:ℝ) (1/(2*y))/2≤∑ j∈Finset.range k,A j := by
  have last := A0 (k-1) (by omega)
  have chain : ∀ i<k,(1-i*y)*A (k-1)≤A (k-1-i) := by
    intro i
    induction i with
    | zero => intro _;simp
    | succ i ih =>
      intro hi
      have a := ih (by omega)
      have b := h (k-1-(i+1)) (by omega)
      rw [show k-1-(i+1)+1=k-1-i by omega] at b
      have c := mul_le_mul_of_nonneg_left a (by linarith only [y1] : 0≤1-y)
      push_cast
      nlinarith only [b,c,mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (mul_nonneg y0.le y0.le)) last]
  let J := min k (⌊1/(2*y)⌋₊+1)
  have Jk : J≤k := min_le_left _ _
  have each : ∀ i∈Finset.range J,A (k-1)/2≤A (k-1-i) := by
    intro i hi
    have iJ := Finset.mem_range.mp hi
    have il : i≤⌊1/(2*y)⌋₊ := by have := (min_le_right k (⌊1/(2*y)⌋₊+1));omega
    have ir : (i:ℝ)≤1/(2*y) := (Nat.cast_le.mpr il).trans (Nat.floor_le (by positivity))
    have half : (i:ℝ)*y≤1/2 := by
      have := mul_le_mul_of_nonneg_right ir y0.le
      rwa [show 1/(2*y)*y=1/2 by field_simp] at this
    have c := chain i (by omega)
    nlinarith only [c,half,last]
  have part : (J:ℝ)*(A (k-1)/2)≤∑ i∈Finset.range J,A (k-1-i) := by
    have := Finset.sum_le_sum each
    rwa [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at this
  have sub : ∑ i∈Finset.range J,A (k-1-i)≤∑ i∈Finset.range k,A (k-1-i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr Jk)
      fun i hi _ => A0 _ (by omega)
  rw [Finset.sum_range_reflect] at sub
  have size : min (k:ℝ) (1/(2*y))≤J := by
    dsimp only [J]
    rw [Nat.cast_min]
    refine min_le_min le_rfl ?_
    push_cast
    exact (Nat.lt_floor_add_one _).le
  nlinarith only [part,sub,mul_le_mul_of_nonneg_right size last]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g : ℝ} {z : Rows x g} {B θ τ lam m₀ : ℝ} {p q : ι} {e f : ℕ}

omit [DecidableEq ι] in
lemma pieces (z : Rows x g) (B : ℝ) (s k : ℕ) (i : ι) :
    ∑ j∈Finset.range k,mass z B (s+j) (s+j+1) i=mass z B s (s+k) i := by
  dsimp only [mass]
  rw [← Finset.sum_mul]
  congr 1
  have h := Finset.sum_range_sub (fun j => coeff x B (s+j) i) k
  simpa only [Nat.add_assoc,Nat.add_zero] using h

lemma Run.sum (R : Run z B θ τ lam m₀ p q e f) {k : ℕ} (len : e+k+2=f) (δ : gap z p q≤2/5) :
    (mass z B (e+k) (e+k+1) p+mass z B (e+k) (e+k+1) q+
      (mass z B (e+k+1) (e+k+2) p+mass z B (e+k+1) (e+k+2) q))*
        min ((k:ℝ)+1) (2/(5*gap z p q))≤4*(mass z B e f p+mass z B e f q) := by
  let A := fun j : ℕ => mass z B (e+j) (e+j+1) p+mass z B (e+j) (e+j+1) q
  have A0 (j : ℕ) : 0≤A j :=
    add_nonneg (mass_nonneg z R.margin B (Nat.le_succ _) p) (mass_nonneg z R.margin B (Nat.le_succ _) q)
  have y0 : 0<5*gap z p q/4 := by linarith only [R.open_]
  have y1 : 5*gap z p q/4≤1/2 := by linarith only [δ]
  have step (j : ℕ) (hj : j+1<k+2) : (1-5*gap z p q/4)*A (j+1)≤A j := by
    have h := R.back (u:=e+j) (by omega) (by omega) (by linarith only [δ])
    simpa only [A,Nat.add_assoc] using h
  have eq : 1/(2*(5*gap z p q/4))=2/(5*gap z p q) := by field_simp;ring
  have one : A (k+1)*min (((k+2:ℕ):ℝ)) (1/(2*(5*gap z p q/4)))/2≤∑ j∈Finset.range (k+2),A j :=
    geom (A:=A) (k:=k+2) y0 y1 (by omega) (fun j _ => A0 j) step
  have two : A k*min (((k+1:ℕ):ℝ)) (1/(2*(5*gap z p q/4)))/2≤∑ j∈Finset.range (k+1),A j :=
    geom (A:=A) (k:=k+1) y0 y1 (by omega) (fun j _ => A0 j) (fun j hj => step j (by omega))
  rw [eq] at one two
  have more : ∑ j∈Finset.range (k+1),A j≤∑ j∈Finset.range (k+2),A j := by
    rw [Finset.sum_range_succ _ (k+1)];linarith only [A0 (k+1)]
  have total : ∑ j∈Finset.range (k+2),A j=mass z B e f p+mass z B e f q := by
    dsimp only [A]
    rw [Finset.sum_add_distrib,pieces,pieces,show e+(k+2)=f by omega]
  have c1 : (((k+1:ℕ):ℝ))=(k:ℝ)+1 := by push_cast;ring
  rw [c1] at two
  have mono : min ((k:ℝ)+1) (2/(5*gap z p q))≤min (((k+2:ℕ):ℝ)) (2/(5*gap z p q)) :=
    min_le_min (by push_cast;linarith only) le_rfl
  have mm := mul_le_mul_of_nonneg_left mono (A0 (k+1))
  have goal : (A k+A (k+1))*min ((k:ℝ)+1) (2/(5*gap z p q))≤4*∑ j∈Finset.range (k+2),A j := by
    generalize min ((k:ℝ)+1) (2/(5*gap z p q))=M at two mm ⊢
    generalize min (((k+2:ℕ):ℝ)) (2/(5*gap z p q))=M' at one mm
    nlinarith only [one,two,more,mm]
  rw [total] at goal
  simpa only [A,Nat.add_assoc] using goal

lemma Run.cap (R : Run z B θ τ lam m₀ p q e f) {k : ℕ} {top : ℝ} (len : e+k+3=f)
    (bound : mass z B (e+k+1) (e+k+2) p+mass z B (e+k+1) (e+k+2) q≤top) :
    gap z p q*k≤8*Real.log (top/(2*m₀)) := by
  let S := fun j : ℕ => mass z B (e+1+j) (e+1+j+1) p+mass z B (e+1+j) (e+1+j+1) q
  have low : 2*m₀≤S 0 := R.floor (e+1) (by omega) (by omega)
  have grow (j : ℕ) (hj : j<k) : (1+gap z p q/4)*S j≤S (j+1) := by
    have h := R.fwd (u:=e+1+j) (by omega) (by omega)
    simpa only [S,Nat.add_assoc] using h
  have s0 : 0<S 0 := by linarith only [low,R.base]
  have h := SeparableLogisticCeilingCount.run R.open_.le (gap_le_two z p q) S k s0 grow
  have pos (j : ℕ) (hj : j≤k) : 0<S j := by
    induction j with
    | zero => exact s0
    | succ j ih =>
      have a := ih (by omega)
      have b := grow j (by omega)
      nlinarith only [a,b,mul_nonneg R.open_.le a.le]
  have sk : S k≤top := by simpa only [S,show e+1+k=e+k+1 by omega] using bound
  have skp := pos k le_rfl
  refine h.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos skp s0) ?_) (by norm_num))
  rw [div_le_div_iff₀ s0 (by linarith only [R.base])]
  nlinarith only [mul_le_mul_of_nonneg_right sk (by linarith only [R.base] : 0≤2*m₀),
    mul_le_mul_of_nonneg_left low (skp.le.trans sk)]

end LongTails.Proofs.SeparableLogisticRunSum
