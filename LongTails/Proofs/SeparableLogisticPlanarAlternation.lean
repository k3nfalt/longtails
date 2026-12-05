import LongTails.Proofs.SeparableLogisticPlanarBurn

namespace LongTails.Proofs.SeparableLogisticPlanarAlternation

open LongTails.Proofs.SeparableLogisticPlanarStrips
open LongTails.Proofs.SeparableLogisticPlanarWarmup
open LongTails.Proofs.SeparableLogisticPlanarPath
open LongTails.Proofs.SeparableLogisticPlanarShooting
open LongTails.Proofs.SeparableLogisticPlanarBurn
open Set

noncomputable def hot (B G v : ℝ) (t : ℕ) (r : ℝ) (plus : Bool) : ℝ :=
  let (A,h) := path B G v r t
  if plus then q B (A+h) else q B (A-r*h)

noncomputable def strip (B G v d : ℝ) (t : ℕ) (plus : Bool) (r : ℝ) : ℝ :=
  let A := (path B G v r t).1
  (10*hot B G v t r plus-A)/(79*max d A)

lemma continuous_strip {d : ℝ} (hd : 0 < d) (B G v : ℝ) (t : ℕ) (plus : Bool) :
    Continuous (strip B G v d t plus) := by
  have hp := continuous_path B G v t
  have hn (r : ℝ) : 79*max d (path B G v r t).1 ≠ 0 := by
    exact (mul_pos (by norm_num) (hd.trans_le (le_max_left _ _))).ne'
  cases plus <;> unfold strip hot q <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

lemma strip_cases {B G v d r : ℝ} {t : ℕ} {plus : Bool} (hd : 0 < d) (hA : d ≤ (path B G v r t).1) :
    let q₀ := hot B G v t r plus
    let A := (path B G v r t).1
    let f := strip B G v d t plus r
    (f ∈ Icc 0 1 ↔ A/10 ≤ q₀ ∧ q₀ ≤ 8*A) ∧
    (f=0 ↔ q₀=A/10) ∧ (f=1 ↔ q₀=8*A) ∧ (f ≤ 0 ↔ q₀ ≤ A/10) ∧ (1 ≤ f ↔ 8*A ≤ q₀) := by
  dsimp only [strip]; rw [max_eq_right hA]
  have ha := hd.trans_le hA
  have hp : 0 < 79*(path B G v r t).1 := by positivity
  simp only [Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp,div_eq_iff hp.ne',zero_mul,one_mul]
  constructor
  · constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  · repeat' apply And.intro
    all_goals constructor <;> intro h <;> linarith

lemma swap {B G v d r : ℝ} (hd : 0 < d) (hB : 0 < B) (hG : 0 ≤ G) (hG' : G ≤ 1/100)
    (hr : 57/100 ≤ r) (hr' : r ≤ 63/100) (hv : 99/100 ≤ v) (hv' : v ≤ 1)
    (he : Real.exp (-(B*(d/32))) ≤ d/100) (t : ℕ) (plus : Bool)
    (hA : d ≤ (path B G v r t).1) (hA' : (path B G v r t).1 ≤ 1/200)
    (hband : strip B G v d t plus r ∈ Icc 0 1) :
    let A := (path B G v r t).1
    let a := (path B G v r (t+1)).1
    a ≤ (1+9*G)*A ∧ A/10 ≤ hot B G v t r plus ∧
    (strip B G v d t plus r=0 → strip B G v d (t+1) (!plus) r ≤ 0) ∧
    (strip B G v d t plus r=1 → 1 ≤ strip B G v d (t+1) (!plus) r) := by
  let A := (path B G v r t).1
  let h := (path B G v r t).2
  let a := (path B G v r (t+1)).1
  let h' := (path B G v r (t+1)).2
  let p := q B (A+h)
  let m := q B (A-r*h)
  have hh : h'=h-v*(r*m-p) := rfl
  have ha : a=A+G*(p+m) := rfl
  have ht := strip_cases (B:=B) (G:=G) (r:=r) (v:=v) (plus:=plus) hd hA
  have hnext := strip_cases (B:=B) (G:=G) (r:=r) (v:=v) (plus:=!plus) hd (hA.trans (axial hG t).1)
  obtain ⟨hq,hq'⟩ := ht.1.mp hband
  have hexp : Real.exp (-(B*(A/32))) ≤ A/100 :=
    ((Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (show d/32 ≤ A/32 by linarith) hB.le))).trans he).trans (by linarith)
  have hr₀ : 0 < r := by linarith
  have hv₀ : 0 ≤ v := by linarith
  have hprod : 1/2 ≤ v*r := by nlinarith only [mul_le_mul hv hr (by norm_num) hv₀]
  have hprod' : v*r ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left hr' hv₀,hv']
  have goal (out : a ≤ (1+9*G)*A ∧
      (hot B G v t r plus=A/10 → hot B G v (t+1) r (!plus) ≤ a/10) ∧
      (hot B G v t r plus=8*A → 8*a ≤ hot B G v (t+1) r (!plus))) :
      a ≤ (1+9*G)*A ∧ A/10 ≤ hot B G v t r plus ∧
      (strip B G v d t plus r=0 → strip B G v d (t+1) (!plus) r ≤ 0) ∧
      (strip B G v d t plus r=1 → 1 ≤ strip B G v d (t+1) (!plus) r) :=
    ⟨out.1,hq,fun h₁ => hnext.2.2.2.1.mpr (out.2.1 (ht.2.1.mp h₁)),
      fun h₁ => hnext.2.2.2.2.mpr (out.2.2 (ht.2.2.1.mp h₁))⟩
  apply goal
  cases plus with
  | true =>
    have hp' : v*r^2 ≤ 1 := by
      have hl : r^2 ≤ 1 := by nlinarith only [pow_le_pow_left₀ hr₀.le (show r ≤ 1 by linarith) 2]
      nlinarith only [mul_le_mul_of_nonneg_left hl hv₀,hv']
    change A/10 ≤ p at hq
    change p ≤ 8*A at hq'
    have ff := forward (z:=-h) (r:=r) (d:=v*r) (v:=v*r^2) (hd.trans_le hA) hA' hB
      (by linarith) (by linarith) hprod hprod' (by positivity) hp' hG hG' hexp
      (by rw [sub_neg_eq_add]; exact hq) (by rw [sub_neg_eq_add]; exact hq')
    simp only [sub_neg_eq_add,mul_neg,neg_mul,neg_neg,← sub_eq_add_neg] at ff
    have hy : r*h'=r*h+v*r*p-v*r^2*m := by rw [hh]; ring
    change a ≤ _ ∧ (p=_ → q B (a-r*h') ≤ _) ∧ (p=_ → _ ≤ q B (a-r*h'))
    rw [hy,ha]
    exact ⟨ff.2.1,ff.2.2.1,ff.2.2.2⟩
  | false =>
    have hi : 1/2 ≤ 1/r := by rw [le_div_iff₀ hr₀]; linarith
    have hi' : 1/r ≤ 2 := by rw [div_le_iff₀ hr₀]; linarith
    have hid : 1/r*(r*h)=h := by field_simp
    have ff := forward (z:=r*h) (r:=1/r) (d:=v*r) (v:=v) (hd.trans_le hA) hA' hB
      hi hi' hprod hprod' hv₀ hv' hG hG' hexp hq hq'
    have hy : -(1/r)*(r*h)+v*r*m-v*p = -h' := by rw [neg_mul,hid,hh]; ring
    rw [hid] at ff
    change _ ≤ A+G*(m+p) ∧ _ ∧
      (m=A/10 → q B (A+G*(m+p)-(-(1/r)*(r*h)+v*r*m-v*p)) ≤ _) ∧
      (m=8*A → _ ≤ q B (A+G*(m+p)-(-(1/r)*(r*h)+v*r*m-v*p))) at ff
    rw [hy,sub_neg_eq_add,add_comm m p,← ha] at ff
    exact ⟨ff.2.1,ff.2.2.1,ff.2.2.2⟩

end LongTails.Proofs.SeparableLogisticPlanarAlternation
