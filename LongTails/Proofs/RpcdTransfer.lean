import LongTails.Proofs.RpcdFlow
import LongTails.Proofs.RpcdPeak

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

def loss (A : Hessian n) (x : Point n) : ℝ :=
  av univ (fun l => squaredDistance (x - sweep A x l))

def epoch (A : Hessian n) (f : Point n → ℝ) (x : Point n) : ℝ :=
  av univ (fun l => f (sweep A x l))

def weight (A : Hessian n) (s b : ℝ) (x : Point n) : ℝ :=
  (1+s) * squaredDistance x + (1+b) * quad (gram A s) x

lemma epoch_mono {f g : Point n → ℝ} (h : ∀ x, f x ≤ g x) (A : Hessian n) (x : Point n) :
    epoch A f x ≤ epoch A g x := expect_le_expect fun _ _ => h _

lemma epoch_weight (A : Hessian n) (s b : ℝ) (x : Point n) :
    epoch A (weight A s b) x = (1+s) * epoch A squaredDistance x +
      (1+b) * epoch A (quad (gram A s)) x := by
  simp only [epoch, weight, av, expect_add_distrib, ← mul_expect]

lemma epoch_gram (A : Hessian n) (s : ℝ) (x : Point n) :
    epoch A (quad (gram A s)) x = epoch A (quad A) x - s * epoch A squaredDistance x := by
  simp only [epoch, quad_gram, av, expect_sub_distrib, ← mul_expect]

lemma Model.epoch_loss (h : Model A s) (x : Point n) :
    epoch A (quad A) x + loss A x = quad A x := by
  unfold epoch loss av
  rw [← expect_add_distrib]
  exact (expect_congr rfl fun l hl => h.account x (words_mem.mp hl).1).trans
    (expect_const (words_nonempty _) _)

lemma Model.epoch_cross (h : Model A s) (x : Point n) (b : ℝ) :
    epoch A (weight A s b) x = quad (gram A s) x - (1-s) * squaredDistance x +
      2 * (x ⬝ᵥ center A x univ) + b * epoch A (quad (gram A s)) x := by
  have he : loss A x = squaredDistance x + epoch A squaredDistance x -
      2 * (x ⬝ᵥ center A x univ) := by
    have hh (l : List (Fin n)) :
        squaredDistance (x - sweep A x l) = squaredDistance x + squaredDistance (sweep A x l) -
          2 * (x ⬝ᵥ sweep A x l) := by
      rw [square_dot, square_dot, square_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_comm (sweep A x l) x]
      ring
    simp only [loss, hh, epoch, center, avgVec, av, expect_sub_distrib, expect_add_distrib,
      expect_const (words_nonempty _), ← mul_expect, dotProduct, expect_sum_comm]
  rw [epoch_weight, epoch_gram, quad_gram]
  linarith [h.epoch_loss x]

lemma young_cross (x e k : ℝ) (hk : 0 < k) :
    2*x*e ≤ k*x^2 + k⁻¹*e^2 := by
  field_simp
  nlinarith [sq_nonneg (k*x-e)]

lemma Model.cross (h : Model A s) (d : Spectrum (gram A s)) (x : Point n)
    {k : ℝ} (hk : 0 < k) :
    2 * (x ⬝ᵥ center A x univ) ≤ (2*(1-s)+k) * squaredDistance x +
      k⁻¹ * squaredDistance (offset A s d x 1) := by
  rw [← d.parseval, ← d.iso x, dotProduct, squaredDistance, squaredDistance,
    mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let u := d.U.mulVec x i
  let e := offset A s d x 1 i
  have he : d.U.mulVec (center A x univ) i = e + profile s (d.v i) 1 * u := by
    simp [e, u, offset, flow_end]
  rw [he]
  have hm := (profile_mem h.pos.le h.le (d.pos i)).2
  change 2 * (u * (e + _ * u)) ≤ (2*(1-s)+k) * u^2 + k⁻¹ * e^2
  linarith [young_cross u e k hk, mul_le_mul_of_nonneg_right hm (sq_nonneg u)]

lemma Model.amplify (h : Model A s) (hs : 9/10 ≤ s)
    (d : Spectrum (gram A s)) (x : Point n) {b k : ℝ} (hb : 0 ≤ b) (hk : 0 < k) :
    b * quad (gram A s) (center A x univ) ≤
      (b + b^2*k) * (s * amplitude)^2 * quad (gram A s) x +
      (b + k⁻¹) * ∑ i, d.v i * (offset A s d x 1 i)^2 := by
  rw [d.form, d.form x, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let u := d.U.mulVec x i
  let e := offset A s d x 1 i
  let m := profile s (d.v i) 1
  have he : d.U.mulVec (center A x univ) i = e + m * u := by
    simp [e, u, m, offset, flow_end]
  have hm : m^2 ≤ (s*amplitude)^2 := by
    obtain ⟨hl,hu⟩ := profile_mem h.pos.le h.le (d.pos i)
    have ht : m ≤ s*amplitude := hu.trans (by nlinarith [amplitude_range.1])
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (show -(s*amplitude) ≤ m from hl))]
  have hh : b * (e+m*u)^2 ≤ (b+b^2*k)*(s*amplitude)^2*u^2 + (b+k⁻¹)*e^2 := by
    linarith [young_cross (b*m*u) e k hk,
      mul_le_mul_of_nonneg_left hm (show 0 ≤ (b+b^2*k)*u^2 by positivity)]
  rw [he]
  change b * (d.v i * (e+m*u)^2) ≤ _ * (d.v i * u^2) + _ * (d.v i * e^2)
  linarith [mul_le_mul_of_nonneg_left hh (d.pos i)]

lemma weight_ceiling {b : ℝ} (hb : 1 ≤ s*b) (x : Point n) :
    weight A s b x ≤ (1+b) * quad A x := by
  rw [weight, quad_gram]
  have hx : 0 ≤ squaredDistance x := sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right hb hx]

lemma Model.transfer (h : Model A s) (hs : 9/10 ≤ s)
    {b k : ℝ} (hb : 0 ≤ b) (hk : 0 < k) (x : Point n) :
    epoch A (weight A s b) x ≤ (1-s+k) * squaredDistance x +
      (1+(b+b^2*k)*(s*amplitude)^2) * quad (gram A s) x +
      b*(1-s)*loss A x + (b+k⁻¹)*(1-s)^2/2 * quad A x := by
  obtain ⟨d⟩ := spectrum_exists (B := gram A s) h.psd
  have he := mul_le_mul_of_nonneg_left (h.mean_error d x)
    (show 0 ≤ b+k⁻¹ by positivity)
  have he' : 0 ≤ b * squaredDistance (offset A s d x 1) :=
    mul_nonneg hb (sum_nonneg fun _ _ => sq_nonneg _)
  have hv : epoch A (quad (gram A s)) x - quad (gram A s) (center A x univ) ≤
      (1-s) * loss A x := h.spread x univ
  rw [h.epoch_cross]
  linarith only [h.cross d x hk, h.amplify hs d x hb hk, he, he',
    mul_le_mul_of_nonneg_left hv hb]

lemma Model.contract (h : Model A s) (hs : 9/10 ≤ s)
    {b k t q : ℝ} (hb : 0 ≤ b) (hk : 0 < k) (hbs : 1 ≤ s*b)
    (ht : t = b*(1-s) + (b+k⁻¹)*(1-s)^2/2)
    (hx : (1-s+k+s*t)*(1+b) ≤ q*(1+b+(1-s)*b)*(1+s))
    (hy : 1+(b+b^2*k)*(s*amplitude)^2+t ≤ q*(1+b+(1-s)*b)) (x : Point n) :
    epoch A (weight A s b) x ≤ q * weight A s b x := by
  have hu : epoch A (weight A s b) x ≤ (1+b) * epoch A (quad A) x := by
    have hh := epoch_mono (A := A) (f := weight A s b)
      (g := fun w => (1+b)*quad A w) (weight_ceiling hbs) x
    simpa only [epoch, av, ← mul_expect] using hh
  have hw : epoch A (weight A s b) x + b*(1-s)*epoch A (quad A) x ≤
      (1-s+k+s*t) * squaredDistance x +
        (1+(b+b^2*k)*(s*amplitude)^2+t) * quad (gram A s) x := by
    have hh := h.transfer hs hb hk x
    rw [show loss A x = quad A x - epoch A (quad A) x by linarith [h.epoch_loss x]] at hh
    rw [ht, quad_gram]
    rw [quad_gram] at hh
    linarith only [hh]
  have hn : 0 ≤ squaredDistance x := sum_nonneg fun _ _ => sq_nonneg _
  have hp := quad_nonneg (A := gram A s) h.psd x
  have hm := mul_nonneg hb (sub_nonneg.mpr h.le)
  have hu' := mul_le_mul_of_nonneg_left hu hm
  have hz : 0 < 1+b+(1-s)*b := by nlinarith
  apply le_of_mul_le_mul_left _ hz
  have hv : q * weight A s b x =
      q * ((1+s) * squaredDistance x + (1+b) * quad (gram A s) x) := rfl
  rw [hv]
  linarith only [hu', mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+b by positivity),
    mul_le_mul_of_nonneg_right hx hn,
    mul_le_mul_of_nonneg_right hy (mul_nonneg (show 0 ≤ 1+b by positivity) hp)]

end LongTails.Proofs.Rpcd

end

noncomputable section

open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent
open scoped BigOperators

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

lemma sq_pos (x : Point n) : 0 ≤ squaredDistance x := sum_nonneg fun _ _ => sq_nonneg _

lemma Model.cap (h : Model A s) (x : Point n) :
    quad A x ≤ (s + n*(1-s)) * squaredDistance x := by
  let B := gram A s
  have hh : squaredDistance (B.mulVec x) ≤ n * ((1-s) * quad B x) := by
    refine le_trans (sum_le_sum (s := univ) (fun i _ => h.row_bound x i)) ?_
    simp [B]
  have hx : (quad B x)^2 ≤ squaredDistance x * squaredDistance (B.mulVec x) :=
    sum_mul_sq_le_sq_mul_sq univ x (B.mulVec x)
  have he : quad B x ≤ n * (1-s) * squaredDistance x := by
    have hu := mul_le_mul_of_nonneg_left hh (sq_pos x)
    rcases (quad_nonneg (A := B) h.psd x).eq_or_lt with hz|hz
    · rw [← hz]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.le)) (sq_pos x)
    · apply le_of_mul_le_mul_left _ hz
      linarith
  unfold B at he
  rw [quad_gram] at he
  linarith

lemma Model.epoch_energy (h : Model A s) (x : Point n) :
    epoch A (quad A) x ≤ quad A x :=
  (le_add_of_nonneg_right (show 0 ≤ loss A x from expect_nonneg fun _ _ => sq_pos _)).trans
    (h.epoch_loss x).le

lemma Model.epoch_pos (h : Model A s) (x : Point n) :
    0 ≤ epoch A (quad (gram A s)) x :=
  expect_nonneg fun _ _ => quad_nonneg (A := gram A s) h.psd _

lemma Model.epoch_X (h : Model A s) (x : Point n) :
    epoch A squaredDistance x ≤ quad A x / s := by
  have hh := h.epoch_pos x
  rw [epoch_gram] at hh
  exact (le_div_iff₀ h.pos).mpr (by linarith [h.epoch_energy x])

lemma Model.first_H (h : Model A s) (hs : 9/10 ≤ s) (x : Point n) :
    epoch A (quad (gram A s)) x ≤
      2 * (s * amplitude) * squaredDistance x + ((1-s)+(1-s)^2) * quad A x := by
  obtain ⟨d⟩ := spectrum_exists (B := gram A s) h.psd
  have he : quad (gram A s) (center A x univ) ≤ 2 * (s * amplitude) * squaredDistance x +
      2 * ∑ i, d.v i * (offset A s d x 1 i)^2 := by
    rw [d.form, ← d.iso x, squaredDistance, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    let u := d.U.mulVec x i
    let e := offset A s d x 1 i
    let m := profile s (d.v i) 1
    have hh : d.U.mulVec (center A x univ) i = e + m * u := by
      simp [e, u, m, offset, flow_end]
    have hm : |m| ≤ s*amplitude := by
      obtain ⟨hl,hu⟩ := profile_mem h.pos.le h.le (d.pos i)
      exact abs_le.mpr ⟨hl,hu.trans (by nlinarith [amplitude_range.1])⟩
    have hw : d.v i * m^2 ≤ s*amplitude := by
      have hv : |d.v i * m| ≤ 1 := profile_scale h.pos.le h.le (d.pos i)
      rw [abs_mul, abs_of_nonneg (d.pos i)] at hv
      have hm' := mul_le_mul_of_nonneg_right hv (abs_nonneg m)
      rw [mul_assoc, ← sq, sq_abs, one_mul] at hm'
      exact hm'.trans hm
    rw [hh]
    change d.v i * (e+m*u)^2 ≤ 2 * (s*amplitude) * u^2 + 2 * (d.v i * e^2)
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg u),
      mul_nonneg (d.pos i) (sq_nonneg (e-m*u))]
  have hv : epoch A (quad (gram A s)) x - quad (gram A s) (center A x univ) ≤
      (1-s) * loss A x := h.spread x univ
  have hl : loss A x ≤ quad A x := by
    refine le_trans ?_ (expect_const (words_nonempty (univ : Finset (Fin n))) (quad A x)).le
    exact expect_le_expect fun l hl => h.budget x (words_mem.mp hl).1
  linarith only [he, hv, h.mean_error d x, sq_pos (offset A s d x 1),
    mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h.le)]

lemma Model.last_X (h : Model A s) (hl : s < 1) (x : Point n) :
    (1+s) * epoch A squaredDistance x ≤
      (1-s)*(2+s/2)*squaredDistance x + (1+(1-s)/2)*quad (gram A s) x := by
  have ha := sub_pos.mpr hl
  obtain ⟨d⟩ := spectrum_exists (B := gram A s) h.psd
  have he := h.epoch_cross x 0
  rw [epoch_weight] at he
  have hm : (1-s)⁻¹ * squaredDistance (offset A s d x 1) ≤ (1-s) * quad A x / 2 := by
    have hh : 0 ≤ ∑ i, d.v i * (offset A s d x 1 i)^2 :=
      sum_nonneg fun i _ => mul_nonneg (d.pos i) (sq_nonneg _)
    rw [inv_mul_le_iff₀ ha]
    linarith [h.mean_error d x]
  linarith only [he, hm, h.cross d x ha, h.epoch_pos x,
    congrArg (fun z => (1-s)*z) (quad_gram A s x)]

end LongTails.Proofs.Rpcd

end

noncomputable section

open scoped BigOperators
open Matrix Finset Real LongTails.Setups.PermutationCoordinateDescent

namespace LongTails.Proofs.Rpcd

variable {n : ℕ} {A : Hessian n} {s : ℝ}

def terminal (a : ℝ) : ℝ := (1+a/2) / ((2-a)*(1+boost a))

def potential (A : Hessian n) (s : ℝ) (x : Point n) : ℝ :=
  terminal (1-s) * weight A s (boost (1-s)) x

lemma terminal_pos {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/10) : 0 < terminal a := by
  have hh : 0 < 2-a := by linarith
  unfold terminal boost
  positivity

lemma Model.rate (h : Model A s) (hs : 9/10 ≤ s) (hl : s < 1) (x : Point n) :
    epoch A (potential A s) x ≤ factor (1-s) * potential A s x := by
  have ha := sub_pos.mpr hl
  have hu : 1-s ≤ 1/10 := by linarith
  have hb : 13/4 ≤ boost (1-s) := le_add_of_nonneg_left (by positivity)
  have he := h.contract hs (show 0 ≤ boost (1-s) by linarith)
    (show 0 < slack (1-s) by unfold slack; positivity) (by nlinarith)
    (t := charge (1-s)) rfl (q := factor (1-s))
    (by simpa only [sub_sub_cancel] using factor_low ha hu)
    (by simpa only [sub_sub_cancel] using factor_high ha hu) x
  have hm := mul_le_mul_of_nonneg_left he (terminal_pos ha hu).le
  rw [mul_left_comm (terminal (1-s)) (factor (1-s))] at hm
  simpa only [potential, epoch, av, ← mul_expect] using hm

lemma Model.finish (h : Model A s) (hs : 9/10 ≤ s) (hl : s < 1) (x : Point n) :
    epoch A squaredDistance x ≤ potential A s x := by
  have ha := sub_pos.mpr hl
  have hb : 0 < 1+boost (1-s) := by unfold boost; positivity
  have hp := h.pos
  have hw : (1-s)*(2+s/2)*(1+boost (1-s)) ≤ (1+(1-s)/2)*(1+s) := by
    have hc : (1-s)*(1+boost (1-s)) ≤ 11/20 := by
      unfold boost
      field_simp
      linarith
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 2+s/2 by positivity),
      mul_nonneg ha.le (show 0 ≤ 1+s by positivity)]
  unfold potential terminal weight
  rw [show 2-(1-s) = 1+s by ring, div_mul_eq_mul_div]
  apply (le_div_iff₀ (mul_pos (by positivity) hb)).mpr
  linarith only [mul_le_mul_of_nonneg_right hw (sq_pos x),
    mul_le_mul_of_nonneg_right (h.last_X hl x) hb.le]

lemma terminal_bound {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/10) :
    terminal a * (1+boost a) ≤ 3/5 ∧
    terminal a * (2-a)/(1-a) ≤ 9*a ∧ terminal a * (2-a) ≤ 1/4 := by
  have hp : 0 < 2-a := by linarith
  have hs : 0 < 1-a := by linarith
  have hm : 0 < 1+boost a := by unfold boost; positivity
  have he : terminal a * (2-a) = (1+a/2)/(1+boost a) := by
    unfold terminal
    field_simp
  rw [he]
  refine ⟨?_,?_,?_⟩
  · unfold terminal
    field_simp
    linarith
  · unfold boost
    field_simp
    nlinarith [mul_nonneg ha.le (show 0 ≤ 1/10-a by linarith)]
  · unfold boost
    field_simp
    nlinarith [mul_nonneg ha.le (show 0 ≤ 1/10-a by linarith)]

lemma Model.start (h : Model A s) (hs : 9/10 ≤ s) (hl : s < 1) (x : Point n) :
    epoch A (potential A s) x ≤ (1+10*n*(1-s)^2) * squaredDistance x := by
  let a := 1-s
  let b := boost a
  let r := terminal a
  have ha : 0 < a := sub_pos.mpr hl
  have hu : a ≤ 1/10 := by unfold a; linarith
  have hp := h.pos
  have hr : 0 < r := terminal_pos ha hu
  have hb : 0 < 1+b := by unfold b boost; positivity
  have hx := sq_pos x
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hx' : r*(1+s)*epoch A squaredDistance x ≤ (1/4 + 9*n*a^2)*squaredDistance x := by
    obtain ⟨_,hv,hw⟩ := terminal_bound ha hu
    change r*(2-a)/(1-a) ≤ _ at hv
    change r*(2-a) ≤ _ at hw
    rw [show 1-a = s by unfold a; ring, show 2-a = 1+s by unfold a; ring] at hv
    rw [show 2-a = 1+s by unfold a; ring] at hw
    have hm := (h.epoch_X x).trans (div_le_div_of_nonneg_right (h.cap x) hp.le)
    change epoch A squaredDistance x ≤ (s+n*a)*squaredDistance x / s at hm
    have he := mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hm) (show 0 ≤ r*(1+s) by positivity)
    field_simp at hv
    apply le_of_mul_le_mul_left _ hp
    linarith only [he, mul_le_mul_of_nonneg_right hw (mul_nonneg hp.le hx),
      mul_le_mul_of_nonneg_right hv (show 0 ≤ (n:ℝ)*a*squaredDistance x by positivity)]
  have hh : epoch A (quad (gram A s)) x ≤ (3/4 + 11/10*n*a^2)*squaredDistance x := by
    have he := h.first_H hs x
    have hm : 2*(s*amplitude) ≤ 3/5 := by nlinarith [amplitude_range.2]
    have hc : (a+a^2)*s ≤ 3/20 := by nlinarith [show s = 1-a by unfold a; ring]
    have hd : (a+a^2)*a ≤ 11/10*a^2 := by
      linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg a)]
    change _ ≤ 2*(s*amplitude)*squaredDistance x + (a+a^2)*quad A x at he
    have he' : quad A x ≤ (s+n*a)*squaredDistance x := h.cap x
    linarith only [he, mul_le_mul_of_nonneg_right hm hx, mul_le_mul_of_nonneg_right hc hx,
      mul_le_mul_of_nonneg_right hd (mul_nonneg hn hx),
      mul_le_mul_of_nonneg_left he' (show 0 ≤ a+a^2 by positivity)]
  have hf : r*(1+b) ≤ 3/5 := (terminal_bound ha hu).1
  have ht : epoch A (potential A s) x = r * epoch A (weight A s b) x := by
    simp only [epoch, potential, av, ← mul_expect, r, b, a]
  rw [ht, epoch_weight]
  change _ ≤ (1+10*n*a^2)*squaredDistance x
  linarith only [hx', mul_le_mul_of_nonneg_right hf (h.epoch_pos x), hh, hx,
    show 0 ≤ (n:ℝ)*a^2*squaredDistance x by positivity]

end LongTails.Proofs.Rpcd

end
