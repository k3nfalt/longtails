import LongTails.Proofs.PowerMarginAlerts
import LongTails.Proofs.PowerMarginFacets

namespace LongTails.Proofs.PowerMarginLabels

open Finset Real PowerMarginRectangle PowerMarginPartition DuelingBinaryTesting
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Setups.PowerMarginConvex
open PowerMarginFacets PowerMarginAlerts PowerMarginLink PowerMarginExecution
open scoped RealInnerProductSpace

variable {k d : ℕ} [NeZero k] {p : Params} {a : ℝ}

noncomputable def label (M : ℕ) (z : Bool → Ball d) (x : Profile k d) :=
  (tag M (z true) x,tag M (z false) x)

lemma label_stable (M : ℕ) (z : Bool → Ball d) : Stable (label (k:=k) M z) := by
  intro x y h i
  exact Prod.ext (tag_stable M (z true) x y (congrArg Prod.fst h) i)
    (tag_stable M (z false) x y (congrArg Prod.snd h) i)

lemma label_close (hd : 0 < d) {M : ℕ} (hM : 0 < M) (z : Ball d)
    {x y : Profile k d} (h : tag M z x = tag M z y) :
    |height x z.val-height y z.val| ≤ 1/M := by
  have h₁ := tag_height hd M z x
  rw [h] at h₁
  have h₂ := tag_height hd M z y
  rw [le_div_iff₀ (Nat.cast_pos.mpr hM),← abs_of_pos (Nat.cast_pos.mpr hM : (0:ℝ) < M),← abs_mul]
  exact abs_le.mpr (by constructor <;> linarith)

lemma alert_close (z : Bool → Ball d) (m : Fin k → Point d) (η : ℝ)
    {x y : Profile k d} (hx : alert z m η x = ⊤) (hy : alert z m η y = ⊤) (b : Bool) :
    |height x (z b).val - height y (z b).val| ≤ 2*η := by
  have h (x y : Profile k d) (hx : alert z m η x = ⊤) (hy : alert z m η y = ⊤) :
      height x (z b).val - height y (z b).val ≤ 2*η := by
    obtain ⟨i,hi⟩ := minimizing y (z b).val
    linarith only [hi,low x (z b).val i,(abs_le.mp (quiet z m η hx i b)).2,
      (abs_le.mp (quiet z m η hy i b)).1]
  exact abs_sub_le_iff.mpr ⟨h x y hx hy,h y x hy hx⟩

noncomputable def prob (hψ : Transfer p (power p)) (a : ℝ) (z : Bool → Ball p.d)
    (x : Profile k p.d) : ℝ := chance hψ (facet a x) (z true,z false)

lemma modulus (hp : parameterRange p) (hψ : Transfer p (power p)) (hβ : p.β ≤ 1)
    (ha : 0 ≤ a) (hρ : 2*a ≤ p.ρ)
    {z : Bool → Ball p.d} {x y : Profile k p.d} {s : ℝ}
    (hh : ∀ b, |height x (z b).val - height y (z b).val| ≤ s) :
    |prob hψ a z x - prob hψ a z y| ≤ p.κ*(2*a*s)^p.β := by
  let g (x : Profile k p.d) := facet a x (z true).val - facet a x (z false).val
  have hn (x : Profile k p.d) (b) : |height x (z b).val| ≤ 1 := by
    obtain ⟨i,h⟩ := minimizing x (z b).val
    rw [h]
    exact PowerMarginFacets.range (NeZero.pos _) x i _
  have hq (x : Profile k p.d) : |g x| ≤ p.ρ := by
    unfold g facet
    rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg ha]
    have ht := abs_sub (height x (z true).val) (height x (z false).val)
    linarith only [mul_le_mul_of_nonneg_left
      (ht.trans (add_le_add (hn x true) (hn x false))) ha,hρ]
  have hg : |g x - g y| ≤ 2*a*s := by
    have he : g x - g y = -a * ((height x (z true).val - height y (z true).val) -
        (height x (z false).val - height y (z false).val)) := by unfold g facet; ring
    rw [he,abs_mul,abs_neg,abs_of_nonneg ha]
    linarith only [mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add (hh true) (hh false))) ha]
  have ht := power_continuity hp (hq x) (hq y) hg
  rw [min_eq_left hβ] at ht
  change |(1+power p (g x))/2 - (1+power p (g y))/2| ≤ _
  rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  linarith only [ht]

noncomputable def fee (p : Params) (k M : ℕ) (a B η t : ℝ) :=
  p.κ*(2*a)^p.β*(8*(2*η)^p.β*log (↑(((2*M+1)*k)^2:ℕ):ℝ) +
  (1/(M:ℝ))^p.β*B+4*(↑(k*4:ℕ)*t))

lemma next_limit (hp : parameterRange p) (hψ : Transfer p (power p)) (hβ : p.β ≤ 1)
    (ha : 0 < a) (hρ : 2*a ≤ p.ρ)
    {M : ℕ} (hM : 0 < M) {η t : ℝ} (hη : 0 ≤ η) (ht : 0 < t)
    (hcost : 8*log (↑(((2*M+1)*k)^2:ℕ):ℝ) - 4*log t ≤ p.d*η^2)
    {B b : ℝ} {u v : Profile k p.d → ℝ}
    (hu : ∀ m, Limit m b u) (hv : ∀ m, Limit m b v)
    (hb : ∀ x, |u x-v x| ≤ B) (z : Bool → Ball p.d)
    (m : Fin k → Point p.d) :
    Limit m (b+fee p k M a B η t) (fun x => mix (prob hψ a z x) (u x) (v x)) := by
  intro R hr
  let J := Token k M × Token k M
  have hc : Fintype.card J = ((2*M+1)*k)^2 := by simp [J,Token,sq]
  have hk := hp.2.2.1
  let c := p.κ*(2*a)^p.β
  have hcp : 0 < c := by unfold c; positivity
  have hcu : c ≤ 1 := margin_le_one hψ ⟨by positivity,hρ⟩
  let r := fun x : Profile k p.d => (prob hψ a z x - (1-c)/2)/c
  have hp' (x : Profile k p.d) : r x ∈ Set.Icc 0 1 := by
    let g := facet a x (z true).val - facet a x (z false).val
    have hg : |g| ≤ 2*a := by
      have hn (b : Bool) : |height x (z b).val| ≤ 1 := by
        obtain ⟨i,h⟩ := minimizing x (z b).val
        rw [h]
        exact PowerMarginFacets.range (NeZero.pos _) x i _
      unfold g facet
      rw [← mul_sub,abs_mul,abs_neg,abs_of_nonneg ha.le]
      linarith only [mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hn true) (hn false))) ha.le]
    have he : |power p g| ≤ c := by
      have hh := mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg g) hg hp.2.1.1.le) hk.le
      have hn : 0 ≤ p.κ*|g|^p.β := by positivity
      rw [power,ite_eq_left (hg.trans hρ)]
      split <;> simpa only [abs_neg,abs_of_nonneg hn] using hh
    change ((1+power p g)/2 - (1-c)/2)/c ∈ Set.Icc 0 1
    exact ⟨div_nonneg (by linarith [(abs_le.mp he).1]) hcp.le,
      (div_le_one hcp).mpr (by linarith [(abs_le.mp he).2])⟩
  have hm' {x y : Profile k p.d} {s : ℝ}
      (hh : ∀ b, |height x (z b).val - height y (z b).val| ≤ s) :
      |r x-r y| ≤ s^p.β := by
    have hs := (abs_nonneg _).trans (hh true)
    have hh' := modulus hp hψ hβ ha.le hρ hh
    rw [Real.mul_rpow (by positivity) hs,← mul_assoc,mul_comm _ (s^p.β)] at hh'
    unfold r
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hcp,div_le_iff₀ hcp]
    exact hh'
  have hm := alert_step z m η hr hu hv r hp' hb
    (show 0 ≤ (1/(M:ℝ))^p.β by positivity)
    (show 0 ≤ (2*η)^p.β by positivity)
    ht hη (J := J) (hc ▸ hcost)
    (fun x hx y hy => hm' (alert_close z m η hx hy))
    (label M z) (label_stable M z)
    (fun x y h => hm' (fun b => by
      apply label_close (NeZero.pos _) hM
      cases b
      · exact congrArg Prod.snd h
      · exact congrArg Prod.fst h))
  rw [hc] at hm
  have he (x : Profile k p.d) :
      mix (prob hψ a z x) (u x) (v x) - rent m x =
      c*(mix (r x) (u x) (v x) - rent m x) + (1-c)/2*((u x-rent m x)+(v x-rent m x)) := by
    unfold mix r
    field_simp
    ring
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
  change _ ≤ R.card*(4*charge R+(b+c*_))
  linarith only [mul_le_mul_of_nonneg_left hm hcp.le,
    mul_le_mul_of_nonneg_left (add_le_add (hu m R hr) (hv m R hr)) (sub_nonneg.mpr hcu)]

end LongTails.Proofs.PowerMarginLabels
