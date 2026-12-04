import LongTails.Proofs.SeparableLogisticSimplexFrame
import LongTails.Proofs.SeparableLogisticPairDepth

open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticGramTrace
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPairFrame

abbrev Site := Fin 4 × Bool
abbrev Space := EuclideanSpace ℝ (Fin 10)

def flat : Fin 4 ↪ Fin 10 := ⟨fun i => ⟨2+i.val,by omega⟩,fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
def spin : Fin 4 ↪ Fin 10 := ⟨fun i => ⟨6+i.val,by omega⟩,fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

def polarity (b : Bool) : ℝ := if b then 1 else -1

noncomputable def active (g : ℝ) (j : Site) : Space :=
  (2*g) • base 0 + tangent flat (Real.sqrt 20*g) (-(Real.sqrt 20*g)/4) j.1 +
    (polarity j.2*Real.sqrt (1-19*g^2)) • base (spin j.1)

def cross (g : ℝ) (i j : Site) : ℝ :=
  if i=j then 0 else if i.1=j.1 then 1-38*g^2 else g^2

lemma flat_other (g : ℝ) (i : Fin 4) {j : Fin 10} (hj : ∀ l,flat l ≠ j) :
    ⟪tangent flat (Real.sqrt 20*g) (-(Real.sqrt 20*g)/4) i,base j⟫ = 0 := by
  simp [tangent,inner_add_left,real_inner_smul_left,sum_inner,base_inner,hj]

lemma axis_active (g : ℝ) (j : Site) :
    ⟪active g j,base 0⟫ = 2*g ∧ ⟪active g j,base 1⟫ = 0 := by
  have hflat (l : Fin 4) : flat l ≠ 0 ∧ flat l ≠ 1 := by fin_cases l <;> decide
  have hspin (l : Fin 4) : spin l ≠ 0 ∧ spin l ≠ 1 := by fin_cases l <;> decide
  simp [active,inner_add_left,real_inner_smul_left,base_inner,hspin,flat_other g j.1 (fun l => (hflat l).1),
    flat_other g j.1 (fun l => (hflat l).2)]
  simp [base]

set_option maxHeartbeats 900000 in
lemma active_gram {g : ℝ} (hg : 0 ≤ 1-19*g^2) (i j : Site) :
    ⟪active g i,active g j⟫ = if i=j then 1 else -(cross g i j) := by
  let T := fun k => tangent flat (Real.sqrt 20*g) (-(Real.sqrt 20*g)/4) k
  have hf₀ (l : Fin 4) : flat l ≠ 0 := by fin_cases l <;> decide
  have hs₀ (l : Fin 4) : spin l ≠ 0 := by fin_cases l <;> decide
  have hfs (l k : Fin 4) : flat l ≠ spin k := by
    fin_cases l <;> fin_cases k <;> decide
  have hT₀ (k : Fin 4) : ⟪T k,base 0⟫=0 := flat_other _ _ hf₀
  have hT₀' (k : Fin 4) : ⟪base 0,T k⟫=0 := (real_inner_comm _ _).trans (hT₀ k)
  have hTs (k l : Fin 4) : ⟪T k,base (spin l)⟫=0 := flat_other _ _ (hfs · l)
  have hTs' (k l : Fin 4) : ⟪base (spin l),T k⟫=0 := (real_inner_comm _ _).trans (hTs k l)
  have hTT (l k : Fin 4) : ⟪T l,T k⟫=(if l=k then 20*g^2 else 0)-5*g^2 := by
    dsimp only [T]; rw [tangent_gram]
    have hh := congrArg (fun z : ℝ => z*g^2) (Real.sq_sqrt (by norm_num : (0:ℝ)≤20))
    by_cases he : l=k
    · subst k; simp; nlinarith only [hh]
    · simp [he,Ne.symm he]; nlinarith only [hh]
  have hν := Real.sq_sqrt hg
  obtain ⟨l,x⟩ := i
  obtain ⟨k,y⟩ := j
  change ⟪_ + T l + _,_ + T k + _⟫ = _
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hT₀,hT₀',hTs,hTs',hTT,base_inner]
  by_cases hh : l=k
  · subst k; cases x <;> cases y <;>
      simp [cross,polarity,hs₀,Ne.symm (hs₀ l)] <;> nlinarith
  · simp [hh,Prod.ext_iff,spin.injective.eq_iff,cross,hs₀,Ne.symm (hs₀ k)]
    ring

lemma active_norm {g : ℝ} (hg : 0 ≤ 1-19*g^2) (i : Site) : ‖active g i‖=1 := by
  have hh := active_gram hg i i
  rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at hh
  nlinarith [norm_nonneg (active g i)]

lemma cross_sum (g : ℝ) (i : Site) :
    ∑ j ∈ Finset.univ.erase i,cross g i j=1-32*g^2 := by
  have he : (∑ j ∈ Finset.univ.erase i,cross g i j) = ∑ j,cross g i j := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp [cross]
  rw [he,Fintype.sum_prod_type]
  obtain ⟨i,x⟩ := i
  fin_cases i <;> cases x <;> norm_num [Fin.sum_univ_succ,Fintype.sum_bool,cross] <;> ring

end LongTails.Proofs.SeparableLogisticPairFrame
