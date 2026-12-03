import LongTails.Proofs.SeparableLogisticPublicRotation
import Mathlib.Topology.Algebra.Order.Field

open Filter Topology
open LongTails.Proofs.SeparableLogisticPublicRotation

namespace LongTails.Proofs.SeparableLogisticPublicShadow

def plus (g θ : ℝ) (v : ℝ × ℝ) := g^2 * v.1 + 2*θ*v.2

def minus (g θ : ℝ) (v : ℝ × ℝ) := g^2 * v.1 - 2*(1-θ)*v.2

noncomputable def update (g θ η : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let a := Real.sigmoid (-(η * plus g θ v))
  let b := Real.sigmoid (-(η * minus g θ v))
  (v.1 + (a+b)/2, v.2 + θ*a-(1-θ)*b)

noncomputable def state (g θ η : ℝ) (j : ℕ) := (update g θ η)^[j] (0,0)

noncomputable def reference (θ : ℝ) (j : ℕ) : ℝ × ℝ := (((j:ℝ)+1)/2, transverse θ j)

def compatible (g θ : ℝ) (j : ℕ) : Prop :=
  let v := reference θ j
  v.2 < 0 ∧ plus g θ v < 0 ∧ 0 < minus g θ v ∨
  0 < v.2 ∧ 0 < plus g θ v ∧ minus g θ v < 0

lemma first_state (g θ η : ℝ) : state g θ η 1 = reference θ 0 := by
  apply Prod.ext <;> simp [state,update,reference,transverse,plus,minus]
  ring

lemma axial_le (g θ η : ℝ) (t : ℕ) : (state g θ η t).1 ≤ t := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [state,Function.iterate_succ_apply']
    change (state g θ η t).1 + (Real.sigmoid (-(η*plus g θ (state g θ η t))) +
      Real.sigmoid (-(η*minus g θ (state g θ η t)))) / 2 ≤ _
    rw [Nat.cast_succ]
    linarith only [ih,Real.sigmoid_le_one (-(η*plus g θ (state g θ η t))),
      Real.sigmoid_le_one (-(η*minus g θ (state g θ η t)))]

lemma compatible_zero {θ : ℝ} (hp : 0 < θ) (ht : θ < 1) {j : ℕ}
    (hn : transverse θ j ≠ 0) : compatible 0 θ j := by
  rcases lt_or_gt_of_ne hn with h | h
  · left
    simp only [reference,plus,minus,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,zero_sub,neg_pos]
    exact ⟨h,mul_neg_of_pos_of_neg (by linarith) h,mul_neg_of_pos_of_neg (by linarith) h⟩
  · right
    simp only [reference,plus,minus,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,zero_sub,neg_lt_zero]
    exact ⟨h,mul_pos (by linarith) h,mul_pos (by linarith) h⟩

lemma compatible_near {θ : ℝ} {j : ℕ} (hc : compatible 0 θ j) :
    ∀ᶠ g in 𝓝 (0:ℝ), compatible g θ j := by
  have hp : Continuous (fun g : ℝ => plus g θ (reference θ j)) := by unfold plus; fun_prop
  have hm : Continuous (fun g : ℝ => minus g θ (reference θ j)) := by unfold minus; fun_prop
  rcases hc with ⟨h,h₁,h₂⟩ | ⟨h,h₁,h₂⟩
  · filter_upwards [hp.continuousAt.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0) h₁,
      (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0).eventually_lt hm.continuousAt h₂] with g a b
    exact Or.inl ⟨h,a,b⟩
  · filter_upwards [(continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0).eventually_lt hp.continuousAt h₁,
      hm.continuousAt.eventually_lt (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) 0) h₂] with g a b
    exact Or.inr ⟨h,a,b⟩

lemma hard_limit {α : Type*} {l : Filter α} {g η : α → ℝ} {g₀ θ : ℝ}
    (hg : Tendsto g l (𝓝 g₀)) (hη : Tendsto η l atTop) (k : ℕ)
    (hs : ∀ j < k, compatible g₀ θ j) :
    Tendsto (fun i => state (g i) θ (η i) (k+1)) l (𝓝 (reference θ k)) := by
  induction k with
  | zero => simpa only [Nat.zero_add, first_state] using
      (tendsto_const_nhds : Tendsto (fun _ : α => reference θ 0) l (𝓝 _))
  | succ k ih =>
    let v := fun i => state (g i) θ (η i) (k+1)
    let w := reference θ k
    have hv : Tendsto v l (𝓝 w) := ih (fun j hj => hs j (by omega))
    have ha : Tendsto (fun i => plus (g i) θ (v i)) l (𝓝 (plus g₀ θ w)) :=
      ((hg.pow 2).mul (continuous_fst.tendsto w |>.comp hv)).add (tendsto_const_nhds.mul (continuous_snd.tendsto w |>.comp hv))
    have hb : Tendsto (fun i => minus (g i) θ (v i)) l (𝓝 (minus g₀ θ w)) :=
      ((hg.pow 2).mul (continuous_fst.tendsto w |>.comp hv)).sub (tendsto_const_nhds.mul (continuous_snd.tendsto w |>.comp hv))
    have advance (a b : ℝ)
        (h₁ : Tendsto (fun i => Real.sigmoid (-(η i*plus (g i) θ (v i)))) l (𝓝 a))
        (h₂ : Tendsto (fun i => Real.sigmoid (-(η i*minus (g i) θ (v i)))) l (𝓝 b)) :
        Tendsto (fun i => state (g i) θ (η i) (k+1+1)) l
          (𝓝 (w.1+(a+b)/2,w.2+θ*a-(1-θ)*b)) := by
      simpa only [state, Function.iterate_succ_apply' (n := k+1), update, v, Function.comp_apply] using
        ((continuous_fst.tendsto w |>.comp hv).add ((h₁.add h₂).div_const 2)).prodMk_nhds
          (((continuous_snd.tendsto w |>.comp hv).add (tendsto_const_nhds.mul h₁)).sub (tendsto_const_nhds.mul h₂))
    rcases hs k (by omega) with ⟨hx,ha',hb'⟩ | ⟨hx,ha',hb'⟩
    · have h := advance 1 0
        (Real.tendsto_sigmoid_atTop.comp (tendsto_neg_atBot_atTop.comp (hη.atTop_mul_neg ha' ha)))
        (Real.tendsto_sigmoid_atBot.comp (tendsto_neg_atTop_atBot.comp (hη.atTop_mul_pos hb' hb)))
      change transverse θ k < 0 at hx
      convert h using 2
      ext <;> simp [w,reference,transverse,hx]; ring
    · have h := advance 0 1
        (Real.tendsto_sigmoid_atBot.comp (tendsto_neg_atTop_atBot.comp (hη.atTop_mul_pos ha' ha)))
        (Real.tendsto_sigmoid_atTop.comp (tendsto_neg_atBot_atTop.comp (hη.atTop_mul_neg hb' hb)))
      change 0 < transverse θ k at hx
      convert h using 2
      ext <;> simp [w,reference,transverse,not_lt.mpr hx.le] <;> ring

end LongTails.Proofs.SeparableLogisticPublicShadow
