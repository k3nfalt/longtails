import LongTails.Proofs.SaddleHardness
import LongTails.Proofs.EnvelopeSearch

namespace LongTails.Proofs.SaddleCalibration

open LongTails.Setups.EnvelopeSaddle SaddleSimulation SaddleAveraging
open EnvelopeScale EnvelopeSearch SaddleHardness

noncomputable section

def base (p : Params) : Bounds := ⟨p.toProfile, 1⟩

def hard (p : Params) := miss (base p) (fun f => spec.admissible p f (exactOracle (base p) f))

variable {p : Params}

lemma central (hp : Shape p.toProfile) : band p (p.ε ^ 2 / p.δ) := by
  have he := hp.grad
  have hd := hp.curv
  have h : (1 : ℝ) ≤ 2 ^ p.K := one_le_pow₀ (by norm_num)
  exact ⟨div_le_self (by positivity) h, le_mul_of_one_le_right (by positivity) h⟩

lemma calibrated (hp : Shape p.toProfile) (hB : 1 ≤ p.B) (hd : 4 * p.B ^ 4 ≤ p.d) :
    ∃ c : ℝ, 0 < c ∧ complexity (instanceBounds p (p.ε ^ 2 / p.δ) c) = p.B ∧
      sufficient (instanceBounds p (p.ε ^ 2 / p.δ) c) := by
  let D := p.ε ^ 2 / p.δ
  let t := p.ε / Real.sqrt p.B
  let c := p.δ ^ 2 / (t * p.ℓ t)
  let q := instanceBounds p D c
  have he := hp.grad
  have hδ := hp.curv
  have h₁ : (1 : ℝ) ≤ p.B := by exact_mod_cast hB
  have h₀ : (0 : ℝ) < p.B := by linarith
  have hs : 1 ≤ Real.sqrt p.B := Real.one_le_sqrt.mpr h₁
  have hs' := Real.sq_sqrt h₀.le
  have ht : 0 < t := by unfold t; positivity
  have hc : 0 < c := div_pos (by positivity) (mul_pos ht (hp.pos _ ht))
  have hr : Regular q := regular hp (by unfold D; positivity) hc
  have htq : t * q.ℓ t = q.δ ^ 2 := by
    change t * (c * p.ℓ t) = p.δ ^ 2
    have := hp.pos _ ht
    unfold c
    field_simp
  have hl : level q = t := by
    unfold level
    rw [← root_unique hr ht htq]
    exact min_eq_right (div_le_self he.le hs)
  have hrq : rate q * t ^ 2 = p.δ := by
    apply (sq_eq_sq₀ (mul_nonneg (rate_pos hr).le (sq_nonneg _)) hδ.le).mp
    have hr' := rate_sq hr
    rw [hl] at hr'
    calc
      _ = t * (rate q ^ 2 * t ^ 3) := by ring
      _ = _ := by rw [hr']; exact htq
  have heq : q.Δ * rate q = p.B := by
    change p.ε ^ 2 / p.δ * rate q = p.B
    rw [show rate q = p.δ / t ^ 2 from (eq_div_iff (by positivity)).mpr hrq]
    unfold t
    field_simp
    nlinarith
  refine ⟨c, hc, heq, hr, ?_⟩
  have hu : q.ε / level q ≤ (p.B : ℝ) := by
    rw [hl]
    change p.ε / (p.ε / Real.sqrt p.B) ≤ (p.B : ℝ)
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ he.ne']
    nlinarith
  rw [heq]
  calc
    _ ≤ (p.B : ℝ) ^ 2 * ((p.B : ℝ) + p.B) ^ 2 := by
      have h := hr.grad
      have h' := level_pos hr
      gcongr
    _ = 4 * (p.B : ℝ) ^ 4 := by ring
    _ ≤ _ := by exact_mod_cast hd

set_option exponentiation.threshold 512 in
lemma chain_bound (hp : Shape p.toProfile) (hB : 1 ≤ p.B) (hd : 4 * p.B ^ 4 ≤ p.d)
    (A : Alg (base p)) (b : ℕ) (hb : b ≤ p.B / 2 ^ 330) : hard p A b := by
  obtain ⟨c,hc,hT,hs⟩ := calibrated hp hB hd
  let q := instanceBounds p (p.ε ^ 2 / p.δ) c
  have hr : q.Δ * rate q = p.B := hT
  have h : b ≤ ⌊q.Δ * rate q / 2 ^ 330⌋₊ := by
    apply Nat.le_floor
    rw [hr, le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ 330)).mp hb
  obtain ⟨f, hf, hn⟩ := below hs A b h
  exact ⟨f, ⟨_, c, central hp, hc, hT.le, hf⟩, hn⟩

lemma inhabited_regime (K : ℕ) :
    spec.valid (⟨⟨⟨4 * (2 ^ 34) ^ 4, 1, 1⟩, id, 1/2⟩, 2 ^ 34, K⟩ : Params) := by
  refine ⟨⟨zero_lt_one, zero_lt_one, by norm_num, le_rfl, le_rfl, fun _ h => h,
    fun _ _ _ _ h => h, fun s r _ _ => (mul_comm s r).le⟩, le_rfl, by change 0 < 4 * (2 ^ 34 : ℕ) ^ 4; positivity, Or.inl le_rfl⟩

end

end LongTails.Proofs.SaddleCalibration
