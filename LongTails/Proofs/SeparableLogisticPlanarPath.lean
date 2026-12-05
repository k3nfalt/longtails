import LongTails.Proofs.SeparableLogisticPlanarWarmup

namespace LongTails.Proofs.SeparableLogisticPlanarPath

open LongTails.Proofs.SeparableLogisticPlanarStrips
open LongTails.Proofs.SeparableLogisticPlanarWarmup

noncomputable def path (B G v r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | t+1 =>
    let (A,h) := path B G v r t
    (A+G*(q B (A+h)+q B (A-r*h)),h-drift B r v A h)

lemma continuous_path (B G v : ℝ) (t : ℕ) : Continuous (fun r => path B G v r t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    change Continuous (fun r : ℝ => ((path B G v r t).1+G*(q B
      ((path B G v r t).1+(path B G v r t).2)+q B ((path B G v r t).1-r*(path B G v r t).2)),
      (path B G v r t).2-drift B r v (path B G v r t).1 (path B G v r t).2))
    unfold q drift q
    fun_prop

lemma axial {B G v r : ℝ} (hG : 0 ≤ G) (t : ℕ) :
    (path B G v r t).1 ≤ (path B G v r (t+1)).1 ∧
    (path B G v r (t+1)).1 ≤ (path B G v r t).1+2*G := by
  let st := path B G v r t
  let p := q B (st.1+st.2)
  let m := q B (st.1-r*st.2)
  change st.1 ≤ st.1+G*(p+m) ∧ st.1+G*(p+m) ≤ st.1+2*G
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hG (add_nonneg (Real.sigmoid_nonneg _) (Real.sigmoid_nonneg _)))
  · have h : p+m ≤ 1+1 := add_le_add (Real.sigmoid_le_one _ : p ≤ 1) (Real.sigmoid_le_one _ : m ≤ 1)
    nlinarith only [mul_le_mul_of_nonneg_left h hG]

lemma axial_bounds {B G v r : ℝ} (hG : 0 ≤ G) (t : ℕ) :
    0 ≤ (path B G v r t).1 ∧ (path B G v r t).1 ≤ 2*t*G := by
  induction t with
  | zero => simp [path]
  | succ t ih =>
    have h := axial (B:=B) (v:=v) (r:=r) hG t
    rw [Nat.cast_succ]
    exact ⟨ih.1.trans h.1,by linarith only [ih.2,h.2]⟩

lemma initial {B G v r : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) (hG' : G ≤ 1/2048)
    (he : Real.exp (-(B*(1/512))) ≤ 1/4096)
    (hr : 57/100 ≤ r) (hr' : r ≤ 63/100) (hv : 99/100 ≤ v) (hv' : v ≤ 1) :
    (∀ t ≤ 3,1/4 ≤ q B ((path B G v r t).1+(path B G v r t).2) ∨
      1/4 ≤ q B ((path B G v r t).1-r*(path B G v r t).2)) ∧
    (r=57/100 → 1/32 ≤ (path B G v r 4).2) ∧
    (r=63/100 → (path B G v r 4).2 ≤ -(1/32)) := by
  let A := fun t => (path B G v r t).1
  let y := fun t => (path B G v r t).2
  have hA (k : ℕ) (hk : k ≤ 4) : A k ≤ 1/256 := by
    have h := (axial_bounds (B:=B) (v:=v) (r:=r) hG k).2
    have hk' : (k:ℝ) ≤ 4 := by exact_mod_cast hk
    change (path B G v r k).1 ≤ _
    nlinarith only [h,mul_le_mul_of_nonneg_right hk' hG,hG']
  have sides' (k : ℕ) (hk : k ≤ 4) := sides (h := y k) hB he hr hr' hv hv'
    (axial_bounds (B:=B) (v:=v) (r:=r) hG k).1 (hA k hk)
  have hy (k : ℕ) : y (k+1)=y k-drift B r v (A k) (y k) := rfl
  have hfirst : y 1=v*(1-r)/2 := by simp [y,path,drift,q]; ring
  have hv₀ : 0 ≤ v := by linarith
  have hrng : 99/100*(1-63/100) ≤ v*(1-r) ∧ v*(1-r) ≤ 1*(1-57/100) :=
    ⟨mul_le_mul hv (by linarith) (by norm_num) hv₀,mul_le_mul hv' (by linarith) (by linarith) zero_le_one⟩
  obtain ⟨hd₁,hd₁',hq₁⟩ := (sides' 1 (by decide)).1 (by linarith only [hfirst,hrng.1])
  have hvr : 99/100*(57/100) ≤ v*r := mul_le_mul hv hr (by norm_num) hv₀
  obtain ⟨hd₂,hd₂',hq₂⟩ := (sides' 2 (by decide)).2 (by linarith only [hy 1,hfirst,hrng.2,hd₁,hvr])
  have hvr' : v*r ≤ 63/100 := by nlinarith only [mul_le_mul_of_nonneg_left hr' hv₀,hv']
  obtain ⟨hd₃,hd₃',hq₃⟩ := (sides' 3 (by decide)).1
    (by linarith only [hy 2,hy 1,hfirst,hrng.1,hd₁',hvr',hd₂',hv])
  refine ⟨?_,?_,?_⟩
  · intro t ht
    interval_cases t
    · left; norm_num [path,q]
    · right; exact (by norm_num : (1:ℝ)/4 ≤ 1/2).trans hq₁
    · left; exact (by norm_num : (1:ℝ)/4 ≤ 1/2).trans hq₂
    · right; exact (by norm_num : (1:ℝ)/4 ≤ 1/2).trans hq₃
  · intro heq; change 1/32 ≤ y 4
    have hr'': v*r=v*(57/100) := by rw [heq]
    nlinarith only [hfirst,hy 1,hy 2,hy 3,hd₁',hd₂',hd₃',hr'',hv]
  · intro heq; change y 4 ≤ -(1/32)
    have hr'': v*r=v*(63/100) := by rw [heq]
    nlinarith only [hfirst,hy 1,hy 2,hy 3,hd₁,hd₂,hd₃,hr'',hv]

end LongTails.Proofs.SeparableLogisticPlanarPath
