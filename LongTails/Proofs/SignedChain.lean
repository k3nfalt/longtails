import LongTails.Proofs.SignedPath

noncomputable section

open scoped RealInnerProductSpace
open Lower LongTails.Proofs.SignedRelay

namespace LongTails.Proofs.SignedGate

variable {E Y Z : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def paid (τ : ℝ) (h : List ℝ) := τ * variation h ≤ 1/100

lemma terminal (s : Sensor E) {τ : ℝ} (ht : 0 < τ) :
    ∃ (f : Pr E ℝ → ℝ) (g : Pr E ℝ → Pr E ℝ),
      Receiver s f g (τ * 33) (τ / 2) (paid τ) := by
  let f (p : Pr E ℝ) := τ * ramp (1/2) (s.read p.fst)
  let g (p : Pr E ℝ) := τ • ramp' (1/2) (s.read p.fst) • (pr (s.slope p.fst) (0:ℝ))
  have hr : (0:ℝ) < 1/2 := by norm_num
  have hn (p : Pr E ℝ) : ‖(pr (s.slope p.fst) (0:ℝ))‖ ≤ 4 :=
    (norm_mk_le _ _).trans (by simpa using s.bound p.fst)
  have hc : Cvx f g (τ * 33) := by
    have hh := gate (liftFirst s.cvx zero_le_one) hn ht
    norm_num at hh
    exact hh
  have hg (p : Pr E ℝ) : ‖(g p).fst‖ ≤ 4*τ := by
    simp only [g, fst_smul', pr_fst, norm_smul, Real.norm_of_nonneg ht.le,
      Real.norm_of_nonneg (ramp'_nonneg _ _)]
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (ramp'_le _ _) (s.bound _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      ht.le
  refine ⟨f, g, hc, fun p => mul_nonneg ht.le (ramp_nonneg hr _), ?_, ?_⟩
  · intro x hx
    simp only [f, g, pr_fst, ramp_of_nonpos hx, ramp'_of_nonpos hr hx, mul_zero,
      zero_smul, smul_zero, and_self]
  · intro h hh x hx q hq
    unfold paid at hh
    have hp := retained ht.le hg h hq (by rw [pr_fst]; linarith)
    have hu := ramp_ge hr (s.read q.fst)
    unfold f
    linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ ramp (1/2) (s.read q.fst) by linarith) ht.le]

structure Stage where
  space : Type
  [group : NormedAddCommGroup space]
  [inner : InnerProductSpace ℝ space]
  [fin : FiniteDimensional ℝ space]
  d : Device space

attribute [instance] Stage.group Stage.inner Stage.fin

def Stage.ok (L M r : ℝ) (b : Stage) : Prop :=
  b.d.regular L M ∧ b.d.rate ≤ r

def works (τ : ℝ) : List Stage → List ℝ → Prop
  | [] => paid τ
  | b::bs => accepts b.d (works τ bs)

def multiplier (bs : List Stage) : ℝ := (bs.map (fun b => b.d.gain^2)).prod

def charge (τ L M : ℝ) (bs : List Stage) : ℝ :=
  (bs.map (fun b => b.d.rate * overhead L M)).sum + τ*33

lemma charge_nn {τ L M : ℝ} (ht : 0 < τ) (hl : 0 ≤ L) (bs : List Stage) :
    0 ≤ charge τ L M bs := by
  refine add_nonneg (List.sum_nonneg ?_) (by positivity)
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg b.d.rate_pos.le (by unfold overhead; positivity)

lemma charge_bound {τ L M r : ℝ} (hl : 0 ≤ L) (bs : List Stage)
    (hb : ∀ b ∈ bs, Stage.ok L M r b) :
    charge τ L M bs ≤ bs.length * (r * overhead L M) + τ * 33 := by
  induction bs with
  | nil => simp [charge]
  | cons b bs ih =>
    rw [List.forall_mem_cons] at hb
    have hu := mul_le_mul_of_nonneg_right hb.1.2 (by unfold overhead; positivity :
      0 ≤ overhead L M)
    specialize ih hb.2
    simp only [charge, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    linarith

lemma build {τ L M r : ℝ} (ht : 0 < τ) (hl : 0 ≤ L)
    (bs : List Stage) (hb : ∀ b ∈ bs, Stage.ok L M r b)
    (s : Sensor E) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (f : Pr E F → ℝ) (g : Pr E F → Pr E F),
      Receiver s f g (charge τ L M bs) (multiplier bs * (τ/2)) (works τ bs) := by
  induction bs generalizing E with
  | nil =>
    obtain ⟨f,g,h⟩ := terminal s ht
    exact ⟨ℝ, inferInstance, inferInstance, inferInstance, f, g, by
      simpa [charge, multiplier, works] using h⟩
  | cons b bs ih =>
    rw [List.forall_mem_cons] at hb
    obtain ⟨F,i1,i2,i3,f,g,h⟩ := ih hb.2 b.d.out
    have hh := combine s h hb.1.1 hl (charge_nn ht hl bs)
    refine ⟨Pr b.space F, inferInstance, inferInstance, inferInstance, link s b.d f, field s b.d g, ?_⟩
    simpa only [charge, multiplier, List.map_cons, List.sum_cons, List.prod_cons, add_assoc,
      mul_assoc, works] using hh

def provides (v : List ℝ → ℝ) (budget : ℝ) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (f : F → ℝ) (g : F → F) (x : F),
    Cvx f g 1 ∧ f 0 = 0 ∧ (∀ p, 0 ≤ f p) ∧ ‖x‖^2 ≤ budget ∧
      ∀ h : List ℝ, v h ≤ f (evalSteps g x h)

open scoped Classical in
def reward (τ : ℝ) (bs : List Stage) (h : List ℝ) : ℝ :=
  if works τ bs h then multiplier bs * (τ/2) else 0

lemma provides_chain {τ L M r : ℝ} (ht : 0 < τ) (hl : 0 ≤ L)
    (bs : List Stage) (hb : ∀ b ∈ bs, Stage.ok L M r b)
    (hc : bs.length * (r * overhead L M) + τ * 33 ≤ 1) : provides (reward τ bs) 1 := by
  obtain ⟨F,i1,i2,i3,f,g,h⟩ := build ht hl bs hb first
  refine ⟨Pr ℝ F, inferInstance, inferInstance, inferInstance, f, g, pr 1 0,
    h.cvx.mono ((charge_bound hl bs hb).trans hc), ?_, h.nonneg, ?_, ?_⟩
  · exact (h.asleep 0 first.start).1
  · rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  intro l
  unfold reward
  split_ifs with h1
  · exact h.win l h1 1 le_rfl _ (path_exec first g _ l)
  · exact h.nonneg _

end LongTails.Proofs.SignedGate
