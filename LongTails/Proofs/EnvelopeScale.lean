import LongTails.Algorithms.AdaptiveSaddle
import Mathlib.Tactic

namespace LongTails.Proofs.EnvelopeScale

open LongTails.Setups.EnvelopeSaddle LongTails.Algorithms.AdaptiveSaddle
open Set Classical

noncomputable section

def root (p : Bounds) : ℝ :=
  if h : ∃ s : ℝ, 0 < s ∧ s * p.ℓ s = p.δ ^ 2 then h.choose else 0

def level (p : Bounds) : ℝ := min p.ε (root p)

def rate (p : Bounds) : ℝ := Real.sqrt (p.ℓ (level p) / level p ^ 3)

def unitDrop (p : Bounds) : ℝ := (rate p)⁻¹

variable {p : Bounds}

lemma continuous_product (hp : Regular p) {b : ℝ} (hb : 0 < b) :
    ContinuousOn (fun s => s * p.ℓ s) (Icc 0 b) := by
  have bound {s r : ℝ} (hs : s ∈ Icc 0 b) (hr : r ∈ Icc 0 b) (hl : s ≤ r) :
      dist (s * p.ℓ s) (r * p.ℓ r) ≤ 2 * p.ℓ b * dist s r := by
    have hm := hp.mono hs.1 hr.1 hl
    have hn : 0 ≤ p.ℓ s := hp.nonneg.trans (hp.mono (show (0 : ℝ) ∈ Set.Ici 0 by simp) hs.1 hs.1)
    have hmul := mul_le_mul hl hm hn hr.1
    have hh : s * p.ℓ r ≤ r * p.ℓ s := by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h, zero_mul]
        exact mul_nonneg hr.1 hp.nonneg
      exact hp.ratio s r h hl
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hmul),
      abs_of_nonpos (sub_nonpos.mpr hl)]
    have he := hp.mono hr.1 hb.le hr.2
    linarith [mul_le_mul_of_nonneg_left (add_le_add (hm.trans he) he) (sub_nonneg.mpr hl)]
  have h : LipschitzOnWith ⟨2 * p.ℓ b, mul_nonneg (by norm_num) (hp.pos _ hb).le⟩
      (fun s => s * p.ℓ s) (Icc 0 b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs r hr
    rcases le_total s r with hl | hl
    · exact bound hs hr hl
    rw [dist_comm, dist_comm s r]
    exact bound hr hs hl
  exact h.continuousOn

lemma root_spec (hp : Regular p) : 0 < root p ∧ root p * p.ℓ (root p) = p.δ ^ 2 := by
  let b := max 1 (p.δ ^ 2 / p.ℓ 1)
  have hb : 1 ≤ b := le_max_left _ _
  have hb₀ : 0 ≤ b := by linarith
  have h₁ := hp.pos 1 one_pos
  have hδ := hp.curv
  have hu : p.δ ^ 2 ≤ b * p.ℓ b :=
    ((div_le_iff₀ h₁).mp (le_max_right 1 _)).trans
      (mul_le_mul_of_nonneg_left (hp.mono (show (1 : ℝ) ∈ Ici 0 by simp) hb₀ hb) hb₀)
  have hc : ContinuousOn (fun s => s * p.ℓ s) (Icc 0 b) :=
    continuous_product hp (by linarith)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hb₀ hc
    (show p.δ ^ 2 ∈ Icc (0 * p.ℓ 0) (b * p.ℓ b) from ⟨by nlinarith, hu⟩)
  change x * p.ℓ x = p.δ ^ 2 at he
  have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (by intro h; rw [← h] at he; nlinarith)
  have hex : ∃ s : ℝ, 0 < s ∧ s * p.ℓ s = p.δ ^ 2 := ⟨x, hx₀, he⟩
  rw [root, dite_eq_left hex]
  exact hex.choose_spec

lemma root_unique (hp : Regular p) {s : ℝ} (h : 0 < s) (he : s * p.ℓ s = p.δ ^ 2) :
    s = root p := by
  obtain ⟨hr, he'⟩ := root_spec hp
  have hs {s r : ℝ} (h : 0 < s) (hl : s < r) : s * p.ℓ s < r * p.ℓ r :=
    (mul_lt_mul_of_pos_right hl (hp.pos s h)).trans_le
      (mul_le_mul_of_nonneg_left (hp.mono h.le (h.trans hl).le hl.le) (h.trans hl).le)
  rcases lt_trichotomy s (root p) with hl | hl | hl
  · linarith [hs h hl]
  · exact hl
  · linarith [hs hr hl]

lemma level_pos (hp : Regular p) : 0 < level p := lt_min hp.grad (root_spec hp).1

lemma rate_pos (hp : Regular p) : 0 < rate p :=
  Real.sqrt_pos.mpr (div_pos (hp.pos _ (level_pos hp)) (pow_pos (level_pos hp) _))

lemma rate_sq (hp : Regular p) : rate p ^ 2 * level p ^ 3 = p.ℓ (level p) := by
  have ht := level_pos hp
  rw [rate, Real.sq_sqrt (div_pos (hp.pos _ ht) (pow_pos ht _)).le, div_mul_cancel₀ _ (by positivity)]

lemma threshold (hp : Regular p) :
    level p ^ 2 * rate p ≤ p.δ ∧ (level p = p.ε ∨ level p ^ 2 * rate p = p.δ) := by
  have ht := level_pos hp
  have hd := hp.curv
  have hr := rate_pos hp
  have hs : (level p ^ 2 * rate p) ^ 2 = level p * p.ℓ (level p) := by
    calc
      _ = level p * (rate p ^ 2 * level p ^ 3) := by ring
      _ = _ := by rw [rate_sq hp]
  obtain ⟨hu, he⟩ := root_spec hp
  have hl : level p ≤ root p := min_le_right _ _
  constructor
  · apply (sq_le_sq₀ (by positivity) hd.le).mp
    rw [hs, ← he]
    exact mul_le_mul hl (hp.mono ht.le hu.le hl) (hp.pos _ ht).le hu.le
  · rcases le_total p.ε (root p) with h | h
    · exact Or.inl (min_eq_left h)
    · right
      have hl' : level p = root p := min_eq_right h
      have hsq : (level p ^ 2 * rate p) ^ 2 = p.δ ^ 2 := by rw [hs, hl', he]
      exact (sq_eq_sq₀ (by positivity) hd.le).mp hsq

lemma target_pos (hp : Regular p) {h : ℝ} (hh : 0 < h) : 0 < target p.toPublic h :=
  lt_min hp.grad (Real.sqrt_pos.mpr (mul_pos hp.curv hh))

lemma target_curv (hp : Regular p) {h : ℝ} (hh : 0 < h) :
    target p.toPublic h ^ 2 ≤ p.δ * h := by
  have hd := hp.curv
  exact (pow_le_pow_left₀ (target_pos hp hh).le
    (show target p.toPublic h ≤ Real.sqrt (p.δ * h) from min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (by positivity))

lemma target_scale (hp : Regular p) {h : ℝ} (hh : 0 < h) (hsmall : h ≤ unitDrop p) :
    let s := target p.toPublic h
    s ≤ level p ∧ p.ℓ (level p) ≤ s ^ 3 / h ^ 2 := by
  let s := target p.toPublic h
  let t := level p
  have ht : 0 < t := level_pos hp
  have hs : 0 < s := target_pos hp hh
  have hr := rate_pos hp
  have hd := hp.curv
  have ha : h * rate p ≤ 1 := by
    simpa only [unitDrop, inv_mul_cancel₀ hr.ne'] using mul_le_mul_of_nonneg_right hsmall hr.le
  have hst : s ≤ t := by
    rcases (threshold hp).2 with he | he
    · exact (min_le_left p.ε _).trans_eq he.symm
    · apply (sq_le_sq₀ hs.le ht.le).mp
      apply (target_curv hp hh).trans
      rw [← he]
      unfold t
      nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (level p))]
  refine ⟨hst, (le_div_iff₀ (pow_pos hh 2)).mpr ?_⟩
  have hlow : t ^ 2 * (h * rate p) ≤ s ^ 2 := by
    unfold s target
    rcases le_total p.ε (Real.sqrt (p.δ * h)) with h₁ | h₁
    · rw [min_eq_left h₁]
      exact (mul_le_of_le_one_right (sq_nonneg _) ha).trans
        (pow_le_pow_left₀ ht.le (min_le_left _ _) _)
    · rw [min_eq_right h₁, Real.sq_sqrt (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right (threshold hp).1 hh.le, show t = level p from rfl,
        show t ^ 2 * rate p = level p ^ 2 * rate p from rfl]
  have hsq := pow_le_pow_left₀ (by positivity) hlow 2
  have hmul := mul_le_mul_of_nonneg_right hst (pow_pos hs 3).le
  rw [← rate_sq hp]
  apply le_of_mul_le_mul_left _ ht
  change t * (rate p ^ 2 * t ^ 3 * h ^ 2) ≤ t * s ^ 3
  nlinarith only [hsq, hmul]

lemma envelope (hp : Regular p) {h : ℝ} (hh : 0 < h) (hsmall : h ≤ unitDrop p)
    {r : ℝ} (hr : 0 ≤ r) :
    p.ℓ r ≤ (model p.toPublic h).L₀ + (model p.toPublic h).L₁ * r := by
  let s := target p.toPublic h
  let M := s ^ 3 / h ^ 2
  have hs : 0 < s := target_pos hp hh
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨hle, hbound⟩ := target_scale hp hh hsmall
  have he : p.ℓ s ≤ M := (hp.mono hs.le (level_pos hp).le hle).trans hbound
  change p.ℓ r ≤ M + M / s * r
  rcases le_total r s with hl | hl
  · exact (hp.mono hr hs.le hl).trans (he.trans (le_add_of_nonneg_right (by positivity)))
  · have hi := (hp.ratio s r hs hl).trans (mul_le_mul_of_nonneg_left he hr)
    apply le_add_of_nonneg_of_le hM.le
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hs).mpr (by linarith)

end

end LongTails.Proofs.EnvelopeScale
