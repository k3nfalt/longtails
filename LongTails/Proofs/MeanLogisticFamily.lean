import LongTails.Proofs.MeanLogisticFrame

open LongTails.Setups.SeparableLogisticLossGDExpectation
open LongTails.Proofs.SeparableLogisticRareDynamics (softplus)
open scoped RealInnerProductSpace
open Real

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params}

structure Family (p : Params) where
  G : Groups p
  f : Frame p
  a : ℝ
  c : ℝ
  low : 1/16 ≤ a
  high : a ≤ 1/8
  cl : 0 ≤ c
  ch : c ≤ 1/2
  mass : 1/8 ≤ G.m
  order : G.m ≤ G.β

namespace Family

variable (D : Family p)

def q := D.c * D.G.m / D.G.β
def b := √(1 - 4*(p.γ/p.R)^2 - (D.q*D.a)^2)
def A := D.f.vec (2*p.γ) (D.a*p.R) 0 0
def C := D.f.vec (2*p.γ) (-(D.a*p.R)) 0 0
def rare := D.f.vec (-p.γ) 0 (√3*p.γ) 0
def launch := D.f.vec (2*p.γ) (-(D.q*D.a*p.R)) 0 (D.b*p.R)
def rows := D.G.rows D.A D.C D.rare D.launch
def k := D.G.m * D.a^2

lemma freq : 0 < D.G.m ∧ D.G.m ≤ 1 ∧ 0 < D.G.β ∧ 0 < D.G.α := by
  have hm := D.mass
  have hl := D.order
  have hr := D.G.rp
  have hn : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  refine ⟨by linarith, ?_, by linarith, by unfold Groups.α; positivity⟩
  unfold Groups.m
  rw [div_le_iff₀ hn, one_mul]
  exact_mod_cast (show D.G.k ≤ (p.n:ℕ) by rw [← D.G.total]; omega)

lemma q_bounds : 0 ≤ D.q ∧ D.q ≤ 1/2 := by
  have ⟨hm, _, hb, _⟩ := D.freq
  have hc := D.cl
  unfold q
  exact ⟨by positivity, (div_le_iff₀ hb).mpr (mul_le_mul D.ch D.order hm.le (by norm_num))⟩

lemma k_bounds : 1/2048 ≤ D.k ∧ D.k ≤ 1/64 := by
  have ha : 0 ≤ D.a := by linarith [D.low]
  have lo := mul_le_mul D.mass (pow_le_pow_left₀ (by norm_num) D.low 2)
    (by norm_num) D.freq.1.le
  have hi := mul_le_mul D.freq.2.1 (pow_le_pow_left₀ ha D.high 2)
    (sq_nonneg _) zero_le_one
  unfold k
  constructor <;> linarith

lemma b_bounds (gp : 0 < p.γ) (ratio : 8*p.γ ≤ p.R) :
    1/2 ≤ D.b^2 ∧ D.b ≤ 1 ∧
    (2*p.γ)^2 + (D.q*D.a*p.R)^2 + (D.b*p.R)^2 = p.R^2 := by
  have rp : 0 < p.R := by linarith
  have g := pow_le_pow_left₀ (div_pos gp rp).le
    (show p.γ/p.R ≤ 1/8 by rw [div_le_iff₀ rp]; linarith) 2
  have ha := mul_le_mul D.q_bounds.2 D.high (by linarith [D.low]) (by norm_num)
  have h := pow_le_pow_left₀ (mul_nonneg D.q_bounds.1 (by linarith [D.low])) ha 2
  have eq : D.b^2 = 1 - 4*(p.γ/p.R)^2 - (D.q*D.a)^2 :=
    Real.sq_sqrt (by linarith)
  refine ⟨by linarith, by nlinarith [sq_nonneg (p.γ/p.R), sq_nonneg (D.q*D.a)], ?_⟩
  rw [mul_pow D.b, eq]
  field_simp
  ring

lemma valid (gp : 0 < p.γ) (ratio : 8*p.γ ≤ p.R) :
    margin D.rows = p.γ ∧ (⨆ i, ‖D.rows i‖) = p.R := by
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have rp : 0 < p.R := by linarith
  have ht' := congrArg (fun a : ℝ => a*p.γ) ht
  let u := D.f.vec (1/2) 0 (√3/2) 0
  have un : ‖u‖ = 1 := by
    have h : ‖u‖^2 = 1 := by unfold u; rw [Frame.norm]; linarith
    nlinarith [norm_nonneg u]
  constructor
  · apply D.G.margin_eq D.A D.C D.rare D.launch u gp un
    · unfold u A; rw [Frame.dot]; ring
    · unfold u C; rw [Frame.dot]; ring
    · unfold u rare; rw [Frame.dot]; linarith
    · unfold u launch; rw [Frame.dot]; ring
    intro v hv h1 h2 h3
    have h := real_inner_le_norm v u
    rw [hv, un, one_mul] at h
    unfold A at h1; unfold C at h2; unfold rare at h3
    unfold u at h
    rw [Frame.score] at h1 h2 h3 h
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h gp.le]
  · have e : ‖D.launch‖ = p.R := by
      have : ‖D.launch‖^2 = p.R^2 := by
        unfold launch
        rw [Frame.norm, neg_sq, zero_pow (by decide : 2 ≠ 0), add_zero]
        exact (D.b_bounds gp ratio).2.2
      nlinarith [norm_nonneg D.launch]
    have lo : 0 ≤ D.a := by linarith [D.low]
    have h := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right D.high rp.le) 2
    have h' := pow_le_pow_left₀ (by positivity) ratio 2
    refine D.G.radius _ _ _ _ ?_ ?_ ?_ e.le (Or.inr e)
    · unfold A; nlinarith [D.f.norm (2*p.γ) (D.a*p.R) 0 0]
    · unfold C; nlinarith [D.f.norm (2*p.γ) (-(D.a*p.R)) 0 0]
    · unfold rare
      nlinarith [D.f.norm (-p.γ) 0 (√3*p.γ) 0, congrArg (fun a : ℝ => a*p.γ^2) ht]

end Family

end

end LongTails.Proofs.MeanLogistic
