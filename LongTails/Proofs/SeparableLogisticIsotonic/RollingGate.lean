import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace LogisticRenewal.Rolling
noncomputable section
open scoped RealInnerProductSpace
variable {N : ℕ}

def word (N d t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => if t ≤ i.val ∧ i.val < t+d then 1 else 0

lemma match_count (N d s t : ℕ) (order : s≤t) (fits : t+d≤N) :
    ⟪word N d s,word N d t⟫=((d-(t-s):ℕ):ℝ) := by
  classical
  let f (i : ℕ) : ℝ:=if t ≤ i ∧ i < s+d then 1 else 0
  have elem (i : Fin N) : (starRingEnd ℝ) (word N d s i) * word N d t i=f i.val := by
    simp only [word,PiLp.toLp_apply,starRingEnd_apply,star_trivial,f]
    split_ifs <;> norm_num <;> omega
  rw [PiLp.inner_apply]
  change (∑ i : Fin N,⟪word N d s i,word N d t i⟫)=_
  have e (i : Fin N) : ⟪word N d s i,word N d t i⟫=f i.val := by
    exact (show word N d t i * word N d s i = f i.val from (mul_comm _ _).trans (by simpa using elem i))
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range]
  have eq : (Finset.range N).filter (fun i=>t ≤ i ∧ i < s+d)=Finset.Ico t (s+d) := by
    ext i; simp;omega
  simp only [f,←Finset.sum_filter,eq,Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]
  congr 1;omega

lemma displacement (N d t : ℕ) (dp : 1≤d) (fits : t+1+d≤N) :
    ‖word N d (t+1)-word N d t‖^2=2 := by
  have norm (s : ℕ) (h : s+d≤N) : ‖word N d s‖^2=d := by
    simpa [real_inner_self_eq_norm_sq] using match_count N d s s le_rfl h
  have inner := match_count N d t (t+1) (by omega) fits
  rw [norm_sub_sq_real,norm _ fits,norm _ (by omega),real_inner_comm (word N d t),inner]
  have z : d-((t+1)-t)=d-1 := by omega
  rw [z,Nat.cast_sub dp];push_cast;ring

lemma revisit (N d s t : ℕ) (sf : s+d≤N) (tf : t+d≤N) :
    (d:ℝ)-⟪word N d s,word N d t⟫=(min d (((s-t)+(t-s))):ℕ) := by
  rcases le_total s t with st|ts
  · rw [match_count _ _ _ _ st tf,Nat.sub_eq_zero_of_le st,zero_add]
    have e : d-(t-s)=d-min d (t-s) := by omega
    rw [e,Nat.cast_sub (min_le_left _ _)];ring
  · rw [real_inner_comm (word N d t),match_count _ _ _ _ ts sf,Nat.sub_eq_zero_of_le ts,add_zero]
    have e : d-(s-t)=d-min d (s-t) := by omega
    rw [e,Nat.cast_sub (min_le_left _ _)];ring

end
end LogisticRenewal.Rolling
