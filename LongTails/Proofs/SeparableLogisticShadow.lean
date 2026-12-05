import LongTails.Proofs.SeparableLogisticReversePath
import Mathlib.Analysis.Calculus.MeanValue

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticReversePath

namespace LongTails.Proofs.SeparableLogisticShadow

lemma sigmoid_lip (x y : ℝ) : |Real.sigmoid y-Real.sigmoid x| ≤ |y-x| := by
  have hb (t : ℝ) : |Real.sigmoid t*(1-Real.sigmoid t)| ≤ 1 := by
    have hh := Real.sigmoid_nonneg t
    have hh' := Real.sigmoid_le_one t
    rw [abs_of_nonneg (mul_nonneg hh (by linarith))]
    nlinarith [sq_nonneg (Real.sigmoid t)]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sigmoid)
    (f' := fun t => Real.sigmoid t*(1-Real.sigmoid t)) (s := Set.univ)
    (fun z _ => (Real.hasDerivAt_sigmoid z).hasDerivWithinAt)
    (fun z _ => by simpa only [Real.norm_eq_abs] using hb z) convex_univ
    (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma step_lip {a B d : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hB : 0 ≤ B)
    {u v : ι → ℝ} (hc : ∀ i, |u i-v i| ≤ d) (i : ι) :
    |scoreStep a B u i - scoreStep a B v i| ≤ (1+(Fintype.card ι : ℝ)*B)*d := by
  have hq (j : ι) : |Real.sigmoid (-(B*u j)) - Real.sigmoid (-(B*v j))| ≤ B*d := by
    apply (sigmoid_lip _ _).trans
    rw [show -(B*u j)- -(B*v j) = -B*(u j-v j) by ring,abs_mul,abs_neg,abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (hc j) hB
  have he : scoreStep a B u i-scoreStep a B v i = (u i-v i)+
      ∑ j, (Real.sigmoid (-(B*u j))-Real.sigmoid (-(B*v j)))*column a j i := by
    simp [scoreStep,sub_mul,Finset.sum_sub_distrib]; ring
  rw [he]
  calc
    _ ≤ |u i-v i|+∑ j, |(Real.sigmoid (-(B*u j))-Real.sigmoid (-(B*v j)))*column a j i| :=
      (abs_add_le _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)
    _ ≤ d+∑ _j : ι, B*d := by
      apply add_le_add (hc i) (Finset.sum_le_sum _)
      intro j _
      rw [abs_mul]
      have hh : |column a j i| ≤ 1 := by by_cases hij : i=j <;> simp [column,hij,abs_of_nonneg ha,ha']
      simpa using mul_le_mul (hq j) hh (abs_nonneg _) ((abs_nonneg _).trans (hq j))
    _ = _ := by simp; ring

lemma fire_norm {a : ℝ} (ha : 0 ≤ a) (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1) (i : ι) (v : ι → ℝ) :
    ∑ k, |fire a i v k| ≤ ∑ k, |v k| := by
  simpa [fire] using fire_nonexpansive ha hs i v (fun _ => 0)

lemma shadow {a B δ E H d M : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hs : ((Fintype.card ι : ℝ)-1)*a ≤ 1) (hB : 0 ≤ B)
    {l : List ι} {u w : ι → ℝ} (ht : trace a B δ E l u w)
    (Ψ : ℕ → ι → ℝ) (hind : ∀ i, |Ψ 0 i-w i| ≤ d)
    (hpert : ∀ t < l.length, (∑ j, |Ψ t j|) ≤ M → ∀ i,
      |Ψ (t+1) i-scoreStep a B (Ψ t) i| ≤ H)
    (e : ℕ → ℝ) (e0 : d ≤ e 0) (es : ∀ j < l.length,
      H+(1+(Fintype.card ι : ℝ)*B)*e j+E ≤ e (j+1))
    (hroom : ∀ j ≤ l.length,
      (∑ k, |u k|)+((l.length : ℝ)-j)*(2*Real.log (2/δ)/B)+(Fintype.card ι : ℝ)*e j ≤ M) :
    (∀ i, |Ψ l.length i-u i| ≤ e l.length) ∧
      ∀ j < l.length, ∃ i, δ/2-B*e j ≤ Real.sigmoid (-(B*Ψ j i)) := by
  induction l generalizing u with
  | nil =>
    change w = u at ht
    subst w
    exact ⟨fun i => (hind i).trans e0,fun j hj => by simp at hj⟩
  | cons i l ih =>
    obtain ⟨z,hq,hrev,hfwd,htail⟩ := ht
    let diff := 2*Real.log (2/δ)/B
    have hz : (∑ k, |z k|) ≤ (∑ k, |u k|)+diff := by
      calc
        _ ≤ ∑ k, (|z k-fire a i u k|+|fire a i u k|) := by
          apply Finset.sum_le_sum
          intro k _
          simpa only [sub_add_cancel] using abs_add_le (z k-fire a i u k) (fire a i u k)
        _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [fire_norm ha hs i u]
    have hroom' (j : ℕ) (hj : j ≤ l.length) :
        (∑ k, |z k|)+((l.length : ℝ)-j)*diff+(Fintype.card ι : ℝ)*e j ≤ M := by
      have hh := hroom j (by simp; omega)
      simp only [List.length_cons,Nat.cast_succ] at hh
      change _+(_+1-_)*diff+_ ≤ M at hh
      linarith
    obtain ⟨hend,hbad⟩ := ih htail (fun t hh => hpert t (by simp; omega))
      (fun j hj => es j (by simp; omega)) hroom'
    have hnorm : (∑ k, |Ψ l.length k|) ≤ M := by
      calc
        _ ≤ ∑ k, (|Ψ l.length k-z k|+|z k|) := by
          apply Finset.sum_le_sum
          intro k _
          simpa only [sub_add_cancel] using abs_add_le (Ψ l.length k-z k) (z k)
        _ ≤ ∑ k, (e l.length + |z k|) := Finset.sum_le_sum fun k _ => add_le_add_left (hend k) _
        _ ≤ _ := by
          simp [Finset.sum_add_distrib]
          have hh := hroom' l.length le_rfl
          simp only [sub_self,zero_mul,add_zero] at hh
          linarith
    have hnext := hpert l.length (by simp) hnorm
    constructor
    · intro k
      have htri := abs_add_le (Ψ (l.length+1) k-scoreStep a B (Ψ l.length) k)
        (scoreStep a B (Ψ l.length) k-scoreStep a B z k)
      have htri' := abs_add_le (Ψ (l.length+1) k-scoreStep a B z k) (scoreStep a B z k-u k)
      simp only [sub_add_sub_cancel] at htri htri'
      simp only [List.length_cons]
      exact le_trans htri' (by linarith [step_lip ha ha' hB hend k,hnext k,hfwd k,es l.length (by simp)])
    · intro t ht
      by_cases hh : t < l.length
      · exact hbad t hh
      · have he : t=l.length := by simp only [List.length_cons] at ht; omega
        subst t
        refine ⟨i,?_⟩
        have hb := sigmoid_lip (-(B*Ψ l.length i)) (-(B*z i))
        rw [show -(B*z i)- -(B*Ψ l.length i) = B*(Ψ l.length i-z i) by ring,abs_mul,abs_of_nonneg hB] at hb
        linarith [le_abs_self (Real.sigmoid (-(B*z i))-Real.sigmoid (-(B*Ψ l.length i))),
          mul_le_mul_of_nonneg_left (hend i) hB]

end LongTails.Proofs.SeparableLogisticShadow
