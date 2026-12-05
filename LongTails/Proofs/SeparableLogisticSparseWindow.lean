import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace LogisticUniformSparseWindow

lemma geometric_count (A : ℕ → ℝ) {m R U : ℝ} (_mp : 0<m) (rp : 1≤R)
    (large : ℕ → Bool) (K : ℕ) (start : m≤A 0) (mono : Monotone A)
    (rise : ∀ j<K, large j = false → R*A j ≤ A (j+1))
    (cap : A K≤U) :
    R^((Finset.range K).filter fun j=>large j=false).card*m ≤ U := by
  have aux (l : ℕ) (hl : l≤K) : R^((Finset.range l).filter fun j=>large j=false).card*m ≤ A l := by
    induction l with
    | zero => simpa using start
    | succ l ih =>
      rw [Finset.range_add_one,Finset.filter_insert]
      by_cases hh : large l=false
      · simp only [hh,ite_true,Finset.card_insert_of_notMem (by simp : l∉(Finset.range l).filter (fun j=>large j=false))]
        rw [pow_succ']
        nlinarith only [mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : 0≤R),rise l (by omega) hh]
      · simp only [hh]
        exact (ih (by omega)).trans (mono (Nat.le_succ _))
  exact (aux K le_rfl).trans cap


lemma window_price (A : ℕ→ℝ) (a : ℕ→ℝ) {S m d U : ℝ}
    (sp : 0<S) (mp : 0<m) (dp : 0<d) (K : ℕ) (mono : Monotone A)
    (start : m≤A 0) (cap : A (K+4)≤S) (bound : A (K+4)≤U)
    (an : ∀ j, 0≤a j) (jump : ∀ j<K+4, A j+a j≤A (j+1))
    (price : ∀ j<K+4, 4*a j≤S → A j ≤ 128*d*a j) :
    (1+1/(128*d))^K*m≤U := by
  classical
  let big := fun j => decide (S<4*a j)
  let R := 1+1/(128*d)
  have rp : 1≤R := by dsimp only [R]; linarith only [show (0:ℝ)<1/(128*d) by positivity]
  have rise (j : ℕ) (hj : j<K+4) (hb : big j=false) : R*A j≤A (j+1) := by
    have sm : 4*a j≤S := by simpa only [big,decide_eq_false_iff_not,not_lt] using hb
    have inc : A j/(128*d) ≤ a j := (div_le_iff₀ (by positivity)).mpr (by
      simpa [mul_comm,mul_assoc,mul_left_comm] using price j hj sm)
    dsimp only [R]
    linarith only [jump j hj,inc,show (1+1/(128*d))*A j = A j + A j/(128*d) by ring]
  have aa:=geometric_count A mp rp big (K+4) start mono rise bound
  let F:=(Finset.range (K+4)).filter fun j=>big j=false
  let G:=(Finset.range (K+4)).filter fun j=>big j=true
  have hg : (G.card:ℝ)*S ≤ 4*∑ j∈G,a j := by
    have h:=Finset.sum_le_sum (s:=G) fun j hj=>le_of_lt
      (of_decide_eq_true (Finset.mem_filter.mp hj).2 : S<4*a j)
    simpa only [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] using h
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (s:=G) (t:=Finset.range (K+4))
    (Finset.filter_subset _ _) (fun j _ _=>an j)
  have tel:=Finset.sum_le_sum (s:=Finset.range (K+4)) fun j hj=>
    (le_sub_iff_add_le').mpr (jump j (Finset.mem_range.mp hj))
  rw [Finset.sum_range_sub] at tel
  have gc : G.card≤4 := by
    by_contra! no
    have hh : (5:ℝ)≤G.card := by exact_mod_cast no
    nlinarith only [hg,sub,tel,cap,start,mp,mul_le_mul_of_nonneg_right hh sp.le,sp]
  have card : F.card+G.card=K+4 := by
    have h:=Finset.card_filter_add_card_filter_not (s:=Finset.range (K+4)) (fun j=>big j=false)
    simpa [F,G] using h
  have cmp:=pow_le_pow_right₀ rp (show K≤F.card by omega)
  exact (mul_le_mul_of_nonneg_right cmp mp.le).trans aa

end LogisticUniformSparseWindow
