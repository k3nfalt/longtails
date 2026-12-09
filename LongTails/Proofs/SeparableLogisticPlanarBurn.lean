import LongTails.Proofs.SeparableLogisticPlanarPath

namespace LongTails.Proofs.SeparableLogisticPlanarBurn

open LongTails.Proofs.SeparableLogisticPlanarStrips
open LongTails.Proofs.SeparableLogisticPlanarWarmup
open LongTails.Proofs.SeparableLogisticPlanarPath
open LongTails.Proofs.SeparableLogisticPlanarShooting
open Set

def failed (B G v ε : ℝ) (t : ℕ) (r : ℝ) : Prop :=
  ∀ k<t,let s := path B G v r k
        ε ≤ max (q B (s.1+s.2)) (q B (s.1-r*s.2))

noncomputable def band (B G v : ℝ) (t : ℕ) (r : ℝ) :=
  let s := path B G v r t
  4*drift B r v s.1 s.2-1

lemma continuous_band (B G v : ℝ) (t : ℕ) : Continuous (band B G v t) := by
  have h := continuous_path B G v t
  unfold band drift q
  fun_prop

lemma block {B G v r ε : ℝ} (hB : 0 ≤ B) (he : Real.exp (-(B*(1/512))) ≤ 1/4096)
    (hG : 0 ≤ G) (hr : 57/100 ≤ r) (hr' : r ≤ 63/100) (hv : 99/100 ≤ v) (hv' : v ≤ 1)
    (hε : ε ≤ 1/4) (t : ℕ) (hAs : 2*((t:ℝ)+3)*G ≤ 1/256)
    (hf : failed B G v ε t r) (hw : band B G v t r ∈ Icc 0 1) :
    failed B G v ε (t+3) r ∧ (path B G v r t).1+G ≤ (path B G v r (t+3)).1 ∧
      (band B G v t r=0 → 1/32 ≤ (path B G v r (t+3)).2) ∧
      (band B G v t r=1 → (path B G v r (t+3)).2 ≤ -(1/32)) := by
  let A := fun k => (path B G v r k).1
  let y := fun k => (path B G v r k).2
  let p := fun k => q B (A k+y k)
  let m := fun k => q B (A k-r*y k)
  have hΔ (k) : A (k+1)=A k+G*(p k+m k) := rfl
  have hA (k) (hk : k≤t+3) : A k ≤ 1/256 := by
    have h' : (k:ℝ) ≤ t+3 := by exact_mod_cast hk
    change (path B G v r k).1 ≤ _
    exact (axial_bounds (B:=B) (v:=v) (r:=r) hG k).2.trans
      (by nlinarith only [hAs,mul_le_mul_of_nonneg_right h' hG])
  have h₀ (k) : 0 ≤ A k := (axial_bounds hG k).1
  obtain ⟨hl,hu⟩ := hw
  change 0 ≤ 4*drift B r v (A t) (y t)-1 at hl
  change 4*drift B r v (A t) (y t)-1 ≤ 1 at hu
  obtain ⟨hm₀,hp₁,hm₂,hedge₁,hedge₂⟩ := cycle (h:=y t) hB he hr hr' hv hv' (h₀ t) (hA t (by omega))
    (h₀ (t+1)) (hA (t+1) (by omega)) (h₀ (t+2)) (hA (t+2) (by omega)) (by linarith) (by linarith)
  change 1/4 ≤ m t at hm₀
  change 1/2 ≤ p (t+1) at hp₁
  change 1/2 ≤ m (t+2) at hm₂
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    by_cases h : j<t
    · exact hf j h
    have hc : j=t ∨ j=t+1 ∨ j=t+2 := by omega
    rcases hc with rfl|rfl|rfl
    · exact (hε.trans hm₀).trans (le_max_right _ _)
    · exact (show ε ≤ p (t+1) by linarith).trans (le_max_left _ _)
    · exact (show ε ≤ m (t+2) by linarith).trans (le_max_right _ _)
  · change A t+G ≤ A (t+3)
    have hq : 1 ≤ p t+m t+(p (t+1)+m (t+1))+(p (t+2)+m (t+2)) := by
      have h₁ : 0 ≤ p t := Real.sigmoid_nonneg _
      have h₂ : 0 ≤ m (t+1) := Real.sigmoid_nonneg _
      have h₃ : 0 ≤ p (t+2) := Real.sigmoid_nonneg _
      linarith
    nlinarith only [hΔ t,hΔ (t+1),hΔ (t+2),mul_le_mul_of_nonneg_left hq hG]
  · intro hz; change 4*drift B r v (A t) (y t)-1=0 at hz
    exact hedge₁ (by linarith)
  · intro hz; change 4*drift B r v (A t) (y t)-1=1 at hz
    exact hedge₂ (by linarith)

lemma outside {B G v r : ℝ} (hB : 0 ≤ B) (he : Real.exp (-(B*(1/512))) ≤ 1/4096)
    (hG : 0 ≤ G) (hr : 57/100 ≤ r) (hr' : r ≤ 63/100) (hv : 99/100 ≤ v) (hv' : v ≤ 1)
    (t : ℕ) (hA : (path B G v r t).1 ≤ 1/256) :
    (1/32 ≤ (path B G v r t).2 → 1 ≤ band B G v t r) ∧
    ((path B G v r t).2 ≤ -(1/32) → band B G v t r ≤ 0) := by
  let y := (path B G v r t).2
  have h := sides (h:=y) hB he hr hr' hv hv' (axial_bounds hG t).1 hA
  have hvr := mul_le_mul hv hr (by norm_num) (show 0 ≤ v by linarith)
  unfold band
  constructor
  · intro hh
    have hh' : 1/64 ≤ y := by linarith only [hh]
    linarith only [(h.1 hh').1,hvr]
  · intro hh
    have hh' : y ≤ -(1/64) := by linarith only [hh]
    linarith only [(h.2 hh').2.1,hv]

lemma burn {B G v ε : ℝ} (hB : 0 ≤ B) (he : Real.exp (-(B*(1/512))) ≤ 1/4096)
    (hG : 0 ≤ G) (hv : 99/100 ≤ v) (hv' : v ≤ 1) (hε : ε ≤ 1/4) (k : ℕ)
    (hAs : 2*(4+3*(k:ℝ))*G ≤ 1/256) :
    span (band B G v (4+3*k)) (fun r => r ∈ Icc (57/100) (63/100) ∧
      failed B G v ε (4+3*k) r ∧ k*G ≤ (path B G v r (4+3*k)).1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero,Nat.cast_zero,zero_mul] at *
    have hsmall : G ≤ 1/2048 := by linarith
    have hinit (r : ℝ) (hr : r ∈ Icc (57/100) (63/100)) :=
      initial (r:=r) hB hG hsmall he hr.1 hr.2 hv hv'
    have hout (r : ℝ) (hr : r ∈ Icc (57/100) (63/100)) := outside hB he hG hr.1 hr.2 hv hv' 4
      ((axial_bounds (B:=B) (v:=v) (r:=r) hG 4).2.trans (by norm_num at hAs ⊢; linarith))
    have hlo : (57/100:ℝ) ∈ Icc (57/100) (63/100) := by constructor <;> norm_num
    have hhi : (63/100:ℝ) ∈ Icc (57/100) (63/100) := by constructor <;> norm_num
    apply make_span _ (continuous_band _ _ _ _) _ (by norm_num : (57/100:ℝ) ≤ 63/100)
      (Or.inr ⟨(hout _ hlo).1 ((hinit _ hlo).2.1 rfl),(hout _ hhi).2 ((hinit _ hhi).2.2 rfl)⟩)
    intro r hr
    refine ⟨hr,?_,(axial_bounds hG _).1⟩
    intro j hj
    rcases (hinit r hr).1 j (by omega) with h|h
    · exact (hε.trans h).trans (le_max_left _ _)
    · exact (hε.trans h).trans (le_max_right _ _)
  | succ k ih =>
    let t := 4+3*k
    have hh : 4+3*(k+1)=t+3 := by dsimp [t]; omega
    rw [hh]
    rw [Nat.cast_succ] at hAs
    have htime : 2*((t:ℝ)+3)*G ≤ 1/256 := by dsimp only [t]; push_cast; linarith only [hAs]
    have hprev := ih (by nlinarith only [hAs,hG])
    let good := fun r => r ∈ Icc (57/100) (63/100) ∧ failed B G v ε t r ∧
      k*G ≤ (path B G v r t).1
    change span (band B G v t) good at hprev
    have hstep (r : ℝ) (hr : good r) (hw : band B G v t r ∈ Icc 0 1) :=
      block hB he hG hr.1.1 hr.1.2 hv hv' hε t htime hr.2.1 hw
    apply transfer hprev (continuous_band _ _ _ _)
    · intro r hr hw
      obtain ⟨hf,ha,_⟩ := hstep r hr hw
      refine ⟨hr.1,hf,?_⟩
      rw [Nat.cast_succ]; nlinarith only [hr.2.2,ha]
    · right
      intro r hr
      have hA := (axial_bounds (B:=B) (v:=v) (r:=r) hG (t+3)).2
      have htop := outside hB he hG hr.1.1 hr.1.2 hv hv' (t+3)
        (hA.trans (by push_cast; exact htime))
      constructor
      · intro hz
        have hw : band B G v t r ∈ Icc 0 1 := by rw [hz]; constructor <;> norm_num
        exact htop.1 ((hstep r hr hw).2.2.1 hz)
      · intro hz
        have hw : band B G v t r ∈ Icc 0 1 := by rw [hz]; constructor <;> norm_num
        exact htop.2 ((hstep r hr hw).2.2.2 hz)

end LongTails.Proofs.SeparableLogisticPlanarBurn
