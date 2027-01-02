import LongTails.Proofs.AdviceBinary
import LongTails.Proofs.AdviceScale
import LongTails.Proofs.AdviceDecisions

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice LongTails.Algorithms.ScheduleAdvice

namespace LongTails.Proofs.ScheduleAdvice

noncomputable section

attribute [local instance 2000] WithLp.measurableSpace

lemma server_allowed (q : Data) : measurableMethod (server q) := by
  unfold server
  split
  · exact method_allowed q
  · intro n
    change Measurable (fun _ : Unit × (Fin n → Reply q) => (q.x0, q.x0))
    exact measurable_const

lemma informed_nonneg (p : Params) (T : ℕ) (hL : 0 < p.data.L) (hR : 0 ≤ p.data.R)
    (r : ℝ) (hr : informedBound p T r) : 0 ≤ r := by
  obtain ⟨A,_,ha⟩ := hr
  have hf := ridge_family p.data (by norm_num : (0 : ℝ) < 1)
    (show |(0 : ℝ)| ≤ p.data.R by simpa using hR)
  obtain ⟨_,u,hm,_,he⟩ := ha _ _ (loss_oracle p hL hf)
  refine le_trans ?_ he
  apply MeasureTheory.integral_nonneg
  intro w
  exact sub_nonneg.mpr (hm (Set.mem_univ _))

lemma server_safe (p : Params) (T : ℕ) (hL : 0 < p.data.L) (hR : 0 ≤ p.data.R) :
    achieves p T (server p.data) (ceiling p T) := by
  unfold server
  split
  · exact blind_upper p T hL (by assumption)
  · have hz : p.data.R = 0 := by linarith
    intro f O h
    obtain ⟨_,hd,hl,⟨u,hm,hr⟩,_⟩ := h
    refine risk_mono (constant_risk _ ?_ hd hl hL hm hr) ?_
    · intro w
      rw [execute_indexed]
      rfl
    · simp [ceiling,hz]

lemma sandwich (p : Params) (T : ℕ) (hL : 0 < p.data.L) (hR : 0 ≤ p.data.R)
    (hd : 2^26 * (T+1) * (clock p T).k^4 ≤ p.data.d.val) :
    achieves p T (server p.data) (ceiling p T) ∧
    ∀ r, informedBound p T r →
      p.data.L * p.data.R^2 / (82944 * ((clock p T).k : ℝ)^2) ≤ r := by
  refine ⟨server_safe p T hL hR, ?_⟩
  rcases hR.eq_or_lt with hz | hp
  · intro r hr
    simpa [← hz] using informed_nonneg p T hL hR r hr
  · exact coefficient p T hL hp hd

lemma price (p : Params) (T : ℕ) (hL : 0 < p.data.L) (hR : 0 ≤ p.data.R)
    (r : ℝ) (hr : informedBound p T r) :
    ceiling p T ≤
      (if 2^26 * (T+1)^5 ≤ p.data.d.val then 1658880 else 32 * (4 : ℝ)^T) * r := by
  have hj := (sound p T).stage
  have hk : 1 ≤ (clock p T).k := by omega
  have hk' : (1 : ℝ) ≤ (clock p T).k := by exact_mod_cast hk
  unfold ceiling
  split
  · rename_i h
    have hu := (sound p T).budget
    unfold stepNo at hu
    have hm : (clock p T).k ≤ T+1 := by omega
    have hd : 2^26 * (T+1) * (clock p T).k^4 ≤ p.data.d.val := by
      refine le_trans ?_ h
      rw [show (T+1)^5 = (T+1) * (T+1)^4 by ring, ← mul_assoc]
      gcongr
    have hlow := (sandwich p T hL hR hd).2 r hr
    have hn : (0 : ℝ) < (clock p T).k := by linarith
    refine le_trans (min_le_right _ _) ?_
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [(div_le_iff₀ (by positivity)).mp hlow]
  · have hs : p.data.L * p.data.R^2 / (64 * (4 : ℝ)^T) ≤ r := by
      rcases hR.eq_or_lt with hz | hp
      · simpa [← hz] using informed_nonneg p T hL hR r hr
      · exact scalar_floor p T hL hp r hr
    refine le_trans (min_le_left _ _) ?_
    linarith only [(div_le_iff₀ (by positivity)).mp hs]

end

end LongTails.Proofs.ScheduleAdvice
