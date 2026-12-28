import LongTails.Proofs.MeanLogisticVolume

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

open Filter

lemma geom (hp : spec.valid p) :
    0 < p.γ ∧ 0 < p.R ∧ 0 < p.ε ∧ 0 < H p := by
  have ⟨_,_,ep,_,gp,gr⟩ := hp.1
  exact ⟨gp, gp.trans_le gr, ep, by unfold H; positivity⟩

lemma controls (hp : spec.valid p) (kp : 0 < K) :
    0 < radius p K ∧ radius p K ≤ 1/10000 ∧
    0 < width p K ∧ width p K ≤ 1/4 ∧ p.n * width p K = radius p K := by
  have gp := (geom hp).1
  have np : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have kl : 1 ≤ (K:ℝ) := by exact_mod_cast kp
  have rp : 0 < radius p K := by unfold radius; positivity
  have rs : radius p K ≤ 1/10000 := by
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ min (p.γ/2) 1 / (100*K))
      (show min (p.γ/2) 1 / (100*K) ≤ 1/100 by
        rw [div_le_iff₀ (by positivity)]
        linarith [min_le_right (p.γ/2) 1]) 2).trans
    norm_num
  unfold width
  exact ⟨rp,rs,by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),
    mul_div_cancel₀ _ (by positivity)⟩

lemma factor_pos (hp : spec.valid p) (kp : 0 < K) : 0 < factor p K := by
  have rp := (controls hp kp).1
  have gr := (geom hp).2.1
  unfold factor
  dsimp
  positivity

lemma single_nonneg (hp : spec.valid p) (T : ℕ) : 0 ≤ single p T := by
  induction T with
  | zero => simp [single]
  | succ T ih =>
    have a := factor_pos hp (show 0 < 1 by decide)
    rw [single,errors]
    positivity

lemma goal_pos (hp : spec.valid p) {δ : ℝ} (dp : 0 < δ) (T : ℕ) :
    0 < cap p T ∧ 0 < ratio p T ∧ 0 < goal p δ T := by
  have ⟨gp,rp,ep,hh⟩ := geom hp
  have a : 0 < reach p T := by unfold reach; positivity
  have b : 0 < extra p := by unfold extra; positivity
  have c : 0 < cap p T := by unfold cap; positivity
  have r : 0 < ratio p T := by unfold ratio; positivity
  exact ⟨c,r,by unfold goal; positivity⟩

lemma eventual_power (i : ℕ) (hi : 0 < i) (x : ℝ) :
    ∀ᶠ m : ℕ in atTop, x ≤ (m:ℝ)^i := by
  filter_upwards [eventually_ge_atTop (⌈x⌉₊+1)] with m hm
  have ge : (⌈x⌉₊:ℝ)+1 ≤ m := by exact_mod_cast hm
  have h := Nat.le_ceil x
  exact (h.trans (by linarith)).trans (le_self_pow₀ (by
    linarith [Nat.cast_nonneg (α:=ℝ) ⌈x⌉₊]) hi.ne')

lemma eventually_ready (hp : spec.valid p) (kp : 0 < K) (J : ℝ) :
    ∀ᶠ m in atTop, ready p m K J := by
  have dp := (controls hp kp).2.2.1
  have gp := (geom hp).1
  filter_upwards [eventually_ge_atTop K,
    eventual_power 8 (by decide) (16/(width p K * (p.γ/2)^2)),
    eventual_power 2 (by decide) (1 / width p K),
    eventual_power 2 (by decide) (10^10*p.R^2 / width p K),
    eventual_power 8 (by decide) (4*J^2 / Real.exp (-H p))] with m a b c d e
  rw [div_le_iff₀ (by positivity)] at b c d e
  exact ⟨a,by linarith only [b],by linarith only [c],by linarith only [d],by linarith only [e]⟩

lemma tuned (hp : spec.valid p) (δ : ℝ) (T : ℕ) : fits p δ T (index p δ T) := by
  classical
  have sch (j : ℕ) (τ : ℝ) : ∀ᶠ m in atTop, schedule p m j τ := by
    induction j generalizing τ with
    | zero => simp [schedule]
    | succ j ih =>
      simp only [schedule]
      exact (eventually_ready hp (Nat.succ_pos _) _).and (ih _)
  have h : ∀ᶠ m in atTop, fits p δ T m := by
    have rp := (geom hp).2.1
    filter_upwards [eventually_ready hp (show 0 < 1 by decide) 0, sch T (goal p δ T),
      eventual_power 8 (by decide) (8/p.R^2),
      eventual_power 8 (by decide) (8*single p T*ratio p T)] with m a b c d
    exact ⟨a,b,(div_le_iff₀ (by positivity)).mp c,d⟩
  rw [index, dite_eq_left h.exists]
  exact Nat.find_spec h.exists

end

end LongTails.Proofs.MeanLogistic
