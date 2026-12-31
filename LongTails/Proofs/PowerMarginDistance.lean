import LongTails.Proofs.PowerMarginMatrix

open scoped RealInnerProductSpace
open LongTails.Proofs.EuclideanGridNet (Point)
open ContinuousLinearMap Finset

namespace LongTails.Proofs.PowerMarginDistance

variable {d n : ℕ}

structure Model (d : ℕ) where
  M : Point d →L[ℝ] Point d
  N : Point d → Point d
  symm : ∀ x y, ⟪x,M y⟫ = ⟪M x,y⟫
  pos : ∀ x, 0 ≤ ⟪x,M x⟫
  inv : ∀ x, M (N x) = x

noncomputable def start (d : ℕ) : Model d :=
  ⟨ContinuousLinearMap.id ℝ _,id,fun _ _ => rfl,
    fun x => by simp,fun _ => rfl⟩

noncomputable def modify (m : Model d) (q : Point d) (s : ℝ)
    (hp : 0 < 1+s*⟪q,m.M q⟫) : Model d := by
  let u := m.M q
  let c := s/(1+s*⟪q,u⟫)
  let M := m.M - c • (innerSL ℝ u).smulRight u
  have hc : c*(1+s*⟪q,u⟫) = s := div_mul_cancel₀ _ hp.ne'
  have hm (x : Point d) : M x = m.M x - c • (⟪u,x⟫ • u) := rfl
  have hu (x : Point d) : ⟪x,u⟫ = ⟪u,x⟫ := real_inner_comm _ _
  refine ⟨M, fun x => m.N x + (s*⟪q,x⟫) • q, ?_, ?_, ?_⟩
  · intro x y
    rw [hm,hm,inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,hu x,m.symm]
    ring
  · intro x
    rw [hm,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hu x]
    by_cases hs : s ≤ 0
    · have h : c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hp.le
      exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h (mul_self_nonneg _)).trans (m.pos x))
    have h := m.pos (x - (c*⟪u,x⟫) • q)
    rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,m.symm q x] at h
    change 0 ≤ ⟪x,m.M x⟫ - c*⟪u,x⟫*⟪x,u⟫ -
      (c*⟪u,x⟫*⟪u,x⟫ - c*⟪u,x⟫*(c*⟪u,x⟫*⟪q,u⟫)) at h
    rw [hu x] at h
    have hc' : c*⟪q,u⟫ ≤ 1 := by
      unfold c
      rw [div_mul_eq_mul_div,div_le_one hp]
      linarith
    have hc₀ : 0 ≤ c := div_nonneg (by linarith) hp.le
    linarith only [h,mul_le_mul_of_nonneg_right hc' (show 0 ≤ c*⟪u,x⟫^2 by positivity)]
  · intro x
    have hi : ⟪u,m.N x⟫ = ⟪q,x⟫ := by rw [show u = m.M q from rfl,← m.symm,m.inv]
    rw [hm,map_add,map_smul,m.inv,inner_add_right,hi,real_inner_smul_right,← hu q,smul_smul]
    rw [show c*(⟪q,x⟫ + s*⟪q,x⟫*⟪q,u⟫) = s*⟪q,x⟫ by
      linarith only [congrArg (fun z => z*⟪q,x⟫) hc]]
    exact add_sub_cancel_right _ _

noncomputable def energy (A : Point d →L[ℝ] Point n) (m : Model d) :=
  (∑ i : Fin d, ⟪EuclideanSpace.single i 1,m.M (EuclideanSpace.single i 1)⟫) +
    ∑ j : Fin n, let v := adjoint A (EuclideanSpace.single j 1); ⟪v,m.N v⟫

lemma energy_nonneg (A : Point d →L[ℝ] Point n) (m : Model d) : 0 ≤ energy A m := by
  refine add_nonneg (sum_nonneg fun _ _ => m.pos _) (sum_nonneg fun i _ => ?_)
  let v := adjoint A (EuclideanSpace.single i 1)
  have h := m.pos (m.N v)
  rw [m.inv,real_inner_comm] at h
  exact h

lemma initial {A : Point d →L[ℝ] Point n} (ha : ‖A‖ ≤ 5) (hd : d ≤ 3*n) :
    energy A (start d) ≤ 32*n := by
  have hu : ‖adjoint A‖ ≤ 5 := by rwa [adjoint.norm_map]
  refine le_trans (add_le_add (b := ∑ _ : Fin d, (1:ℝ)) (d := ∑ _ : Fin n, (5:ℝ)^2)
    (sum_le_sum fun i _ => by simp [start]) (sum_le_sum fun j _ => ?_)) ?_
  · simp only [start,id_eq,real_inner_self_eq_norm_sq]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ((adjoint A).le_opNorm _).trans (by simpa using hu)
  · simp only [sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]
    have h : (d:ℝ) ≤ 3*n := by exact_mod_cast hd
    linarith [Nat.cast_nonneg (α := ℝ) n]

lemma change_energy (A : Point d →L[ℝ] Point n) (m : Model d) (q : Point d) (s : ℝ)
    (hp : 0 < 1+s*⟪q,m.M q⟫) :
    energy A (modify m q s hp) = energy A m + s * ‖A q‖^2 -
      s/(1+s*⟪q,m.M q⟫) * ‖m.M q‖^2 := by
  let c := s/(1+s*⟪q,m.M q⟫)
  have h₁ (i : Fin d) : let v : Point d := EuclideanSpace.single i 1
                        ⟪v,(modify m q s hp).M v⟫ = ⟪v,m.M v⟫ - c * (m.M q i)^2 := by
    intro v
    change ⟪v,m.M v - c • (⟪m.M q,v⟫ • m.M q)⟫ = _
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm v (m.M q)]
    simp [v,EuclideanSpace.inner_single_left,sq]
  have h₂ (i : Fin n) : let v := adjoint A (EuclideanSpace.single i 1)
                        ⟪v,(modify m q s hp).N v⟫ = ⟪v,m.N v⟫ + s * (A q i)^2 := by
    intro v
    change ⟪v,m.N v + (s*⟪q,v⟫) • q⟫ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_comm v q]
    simp [v,adjoint_inner_left,EuclideanSpace.inner_single_left,sq,mul_assoc]
  unfold energy
  simp_rw [h₁,h₂,sum_add_distrib,sum_sub_distrib,← mul_sum,← EuclideanSpace.real_norm_sq_eq]
  unfold c
  ring


noncomputable def rate (η r : ℝ) (b : Bool) :=
  if b then η / (2*(r+16*η)) else -(η / (2*(r+16*η)))

lemma scalar {h r l η u : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 5) (hr : 0 ≤ r)
    (hl : 0 ≤ l) (hl' : l ≤ r) (he : 0 < η) (hu₀ : 1 ≤ u) (he' : 16*(u*η) ≤ |h-min 5 r|) :
    ∃ b, let s := rate η r b
         0 < 1+s*l ∧ s*h^2 - s/(1+s*l)*r^2 + u*η^2 ≤ 0 := by
  have ht₀ : η ≤ u*η := le_mul_of_one_le_left he.le hu₀
  let t := η / (2*(r+16*η))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (2*(r+16*η)) = η := div_mul_cancel₀ _ (by positivity)
  have he₀ : 16*η ≤ 5 := le_trans (by linarith) (he'.trans (abs_le.mpr (by constructor <;> linarith [min_le_left (5:ℝ) r, le_min (by norm_num : (0:ℝ) ≤ 5) hr])))
  have hu : t*l ≤ η/2 := by
    nlinarith only [ht',mul_le_mul_of_nonneg_left hl' ht.le,mul_pos he ht]
  obtain ⟨b,hb,hc⟩ : ∃ b, rate η r b * (h^2 - r^2) ≤ -t*(16*(u*η))*(h+r) ∧ 16*η ≤ h+r := by
    rcases le_abs.mp he' with hw | hw
    · have ha : 16*(u*η) ≤ h-r := by
        rcases le_total r 5 with h'|h'
        · rwa [min_eq_right h'] at hw
        · rw [min_eq_left h'] at hw
          linarith
      refine ⟨false,?_,by linarith⟩
      change -t*_ ≤ _
      linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ t*(h+r) by positivity)]
    · have ha : 16*(u*η) ≤ r-h := by linarith [min_le_right (5:ℝ) r]
      refine ⟨true,?_,by linarith⟩
      change t*_ ≤ _
      linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ t*(h+r) by positivity)]
  refine ⟨b,?_⟩
  let s := rate η r b
  have hs : s = t ∨ s = -t := by cases b <;> simp [s,t,rate]
  have hs' : s^2 = t^2 := by rcases hs with h'|h' <;> rw [h']; ring
  have hd : 0 < 1+s*l ∧ 1+s*l ≤ 2 := by
    rcases hs with h'|h' <;> rw [h'] <;> constructor <;> nlinarith [mul_nonneg ht.le hl]
  have hi : t^2*l*h^2 ≤ 3*t*η*(h+r) := by
    have ha := mul_le_mul_of_nonneg_right hu (show 0 ≤ t*h^2 by positivity)
    have ha' := mul_le_mul_of_nonneg_right (show h^2 ≤ 6*(h+r) by nlinarith)
      (show 0 ≤ t*η by positivity)
    linarith only [ha,ha']
  have hj : η^2 ≤ 4*t*η*(h+r) := by
    have ha := mul_le_mul_of_nonneg_left (show r+16*η ≤ 2*(h+r) by linarith)
      (show 0 ≤ t*η by positivity)
    linarith only [ha,congrArg (fun x => x*η) ht']
  refine ⟨hd.1,?_⟩
  change s*h^2 - s/(1+s*l)*r^2 + u*η^2 ≤ 0
  rw [div_mul_eq_mul_div,sub_add_eq_add_sub,sub_nonpos,le_div_iff₀ hd.1]
  rw [← hs'] at hi
  change s * _ ≤ _ at hb
  have hu' : 0 < u := by linarith
  linarith only [hb,hi,mul_le_mul_of_nonneg_left hj hu'.le,
    mul_le_mul_of_nonneg_right hd.2 (show 0 ≤ u*η^2 by positivity),
    mul_le_mul_of_nonneg_right hu₀ (show 0 ≤ t*η*(h+r) by positivity),
    show 0 ≤ t*η*(h+r) by positivity]

noncomputable def revise (m : Model d) (q : Point d) (η : ℝ) (b : Bool) :=
  let s := rate η ‖m.M q‖ b
  if h : 0 < 1+s*⟪q,m.M q⟫ then modify m q s h else m

lemma drop {A : Point d →L[ℝ] Point n} (ha : ‖A‖ ≤ 5)
    (m : Model d) {q : Point d} (hq : ‖q‖ ≤ 1) {η u : ℝ} (hη : 0 < η)
    (hu : 1 ≤ u) (he : 16*(u*η) ≤ |‖A q‖ - min 5 ‖m.M q‖|) :
    ∃ b, energy A (revise m q η b) + u*η^2 ≤ energy A m := by
  have hh := (A.le_opNorm q).trans (mul_le_of_le_one_right (norm_nonneg _) hq)
  have hl := (real_inner_le_norm q (m.M q)).trans (mul_le_of_le_one_left (norm_nonneg _) hq)
  obtain ⟨b,h,h'⟩ := scalar (norm_nonneg _) (hh.trans ha) (norm_nonneg _) (m.pos q) hl hη hu he
  refine ⟨b,?_⟩
  simp only [revise,dite_eq_left h,change_energy]
  linarith only [h']

end LongTails.Proofs.PowerMarginDistance
