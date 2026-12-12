import LongTails.Proofs.RelativeMonotoneGeometry

noncomputable section

open OracleTemplate.HiddenDecompositionResistance

namespace LongTails.Proofs.RelativeMonotone.Data

variable {E D : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {N M : ℕ} (d : Data E N) (J : Slots E N M →ₗᵢ[ℝ] D)

def place (s : Key N M) := J.comp (d.flag.encode s)

def δ (x : D) := d.β * (d.R + ‖x‖)

def safe (s : Key N M) (k : ℕ) (x : D) := Flag.Small s (pull J x) (d.δ x) k

def readout (s : Key N M) (k : ℕ) (x : D) :=
  d.flag.masked s (pull J x) (d.δ x) k

def field (s : Key N M) (x : D) :=
  d.linear (d.place J s) (x - d.place J s d.u)

def sim (s : Key N M) (k : ℕ) (x : D) :=
  d.μ • x + d.place J s (d.B (d.readout J s k x) - d.A d.u)

open Classical in
def reply (s : Key N M) (x : D) :=
  if d.safe J s N x then d.sim J s N x else d.field J s x

lemma readout_mem (s : Key N M) {k : ℕ} (hk : k ≤ N) (x : D) :
    d.readout J s k x ∈ krylov d.A (d.A d.u) k := by
  have h := d.flag.masked_mem s (pull J x) (d.δ x) k
  simpa only [readout, flag, spaces, ite_eq_left hk] using h

lemma sim_prefix (s t : Key N M) {k : ℕ} (hk : k < N) (x : D)
    (he : ∀ i : Fin (N+1), i.val < k+1 → s i = t i) :
    d.sim J s k x = d.sim J t k x := by
  have eq : d.readout J s k x = d.readout J t k x :=
    d.flag.masked_prefix s t _ _ _ fun i hi => he i (by omega)
  rw [sim, sim, eq]
  apply congrArg (fun v => d.μ • x + J v)
  apply d.flag.encode_prefix s t (k+1) he
  simp only [flag, spaces, ite_eq_left (Nat.succ_le_of_lt hk)]
  have h := d.readout_mem J t hk.le x
  have h1 := map_mem_krylov d.A (d.A d.u) k h
  have h2 := (krylov d.A (d.A d.u) (k+1)).smul_mem d.μ
    (krylov_mono d.A (d.A d.u) (Nat.le_succ k) h)
  rw [d.shift (d.readout J t k x)] at h1
  exact Submodule.sub_mem _ ((Submodule.add_mem_iff_right _ h2).mp h1)
    (base_mem_krylov _ _ _)

lemma agree (s : Key N M) {k : ℕ} (hk : k ≤ N) {x : D} (h : d.safe J s k x) :
    d.reply J s x = d.sim J s k x := by
  have hn : d.safe J s N x := fun i hi => h i (hk.trans hi)
  rw [reply, ite_eq_left hn, sim, sim, readout, readout, d.flag.masked_eq _ _ _ hn,
    d.flag.masked_eq _ _ _ h]

lemma close (s : Key N M) {x : D} (h : d.safe J s N x) :
    ‖pull (d.place J s) x - d.readout J s N x‖ ≤ ((N : ℝ)+1) * d.δ x := by
  rw [place, ← d.flag.decode_eq, readout, d.flag.masked_eq _ _ _ h]
  exact d.flag.masked_close _ _ (mul_nonneg d.hβ.le (add_nonneg d.hR.le (norm_nonneg _)))

lemma distance (s : Key N M) {x : D} (h : d.safe J s N x) :
    d.R / 3 ≤ ‖x - d.place J s d.u‖ ∧ (d.R + ‖x‖) / 10 ≤ ‖x - d.place J s d.u‖ := by
  let U := d.place J s
  have h1 := d.far _ (d.readout_mem J s le_rfl x)
  have h2 := norm_sub_le_norm_sub_add_norm_sub d.u (pull U x) (d.readout J s N x)
  have h3 := pull_bound U (x - U d.u)
  rw [map_sub, pull_invert, norm_sub_rev] at h3
  have h4 := norm_le_norm_sub_add x (U d.u)
  rw [LinearIsometry.norm_map, d.size] at h4
  have h5 := d.close J s h
  rw [δ, ← mul_assoc] at h5
  have h6 := mul_le_mul_of_nonneg_right d.small (add_nonneg d.hR.le (norm_nonneg x))
  change d.R / 3 ≤ ‖x - U d.u‖ ∧ _ ≤ ‖x - U d.u‖
  change ‖pull U x - _‖ ≤ _ at h5
  constructor <;> linarith [d.hR]

lemma reply_valid (s : Key N M) (x : D) :
    ‖d.reply J s x - d.field J s x‖ ≤ d.α * ‖d.field J s x‖ := by
  by_cases h : d.safe J s N x
  · let U := d.place J s
    let y := x - U d.u
    let v := d.readout J s N x
    have he : d.reply J s x - d.field J s x =
        U ((d.B (pull U y) - d.H (pull U y)) + d.B (v - pull U x)) := by
      rw [d.agree J s le_rfl h, sim, field, linear_apply, d.shift]
      change d.μ • x + U (d.B v - (d.μ • d.u + d.B d.u)) -
        (d.μ • y + U (d.H (pull U y))) = _
      unfold y
      simp only [map_sub, pull_invert, map_add, map_smul, smul_sub]
      abel
    rw [he, LinearIsometry.norm_map]
    apply (norm_add_le _ _).trans
    apply le_trans _ (d.reserve U y)
    apply add_le_add le_rfl
    apply (d.bnd _).trans
    rw [norm_sub_rev]
    have hc := d.close J s h
    rw [δ, ← mul_assoc] at hc
    have hd := (d.distance J s h).2
    have hs := mul_le_mul_of_nonneg_right d.slack (add_nonneg d.hR.le (norm_nonneg x))
    have ht := mul_le_mul_of_nonneg_left hd
      (mul_nonneg (mul_nonneg d.hα.le d.hc.le) (sq_nonneg d.μ))
    change 2 * ‖pull (d.place J s) x - d.readout J s N x‖ ≤
      d.α * d.c * d.μ ^ 2 * ‖x - d.place J s d.u‖ / 8
    linarith only [hc, hs, ht, norm_nonneg (pull (d.place J s) x - d.readout J s N x)]
  · rw [reply, ite_eq_right h, sub_self, norm_zero]
    exact mul_nonneg d.hα.le (norm_nonneg _)

end LongTails.Proofs.RelativeMonotone.Data
