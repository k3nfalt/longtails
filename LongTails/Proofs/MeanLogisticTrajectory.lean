import LongTails.Proofs.MeanLogisticPotential

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

open Real

variable {q : ℝ}

def finalLoss (I : Instance p) (q : ℝ) (j : ℕ) (v : Point p) :=
  loss I.val ((stopped I.val (p.n*q))^[j] v)

lemma frozen (I : Instance p) {v : Point p} (hit : loss I.val v ≤ p.ε) (j : ℕ) :
    finalLoss I q j v = loss I.val v := by
  have f : stopped I.val (p.n*q) v = v := ite_eq_left hit
  rw [finalLoss,Function.iterate_fixed f]

lemma continue_eq (I : Instance p) {v : Point p} (miss : p.ε < loss I.val v) (j : ℕ) :
    finalLoss I q (j+1) v = finalLoss I q j (move I q v) := by
  rw [finalLoss,Function.iterate_succ_apply,stopped,ite_eq_right miss.not_ge]
  rfl

lemma outside_step (hp : spec.valid p) (fine : (p.n:ℝ) < 1/√p.ε) (I : Instance p)
    {v : Point p} (far : ¬near I v) (high : 1/2 ≤ load I v) :
    p.ε < loss I.val v := by
  have ep := (geom hp).2.2.1
  have eu : p.ε < 1 := hp.1.2.2.2.1.trans_le (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have sm := (lt_div_iff₀ (by positivity : 0 < √p.ε)).mp fine
  have nu : (p.n:ℝ)*p.ε ≤ 1 := by
    have a : √p.ε ≤ 1 := by nlinarith [sq_sqrt ep.le]
    nlinarith only [mul_le_mul_of_nonneg_right sm.le (sqrt_nonneg p.ε),
      congrArg (fun x => (p.n:ℝ)*x) (sq_sqrt ep.le),a]
  have np : (0:ℝ) < p.n := by positivity
  have he : 4 ≤ H p := by unfold H; rw [le_div_iff₀ ep]; linarith
  by_contra! h
  rw [loss,div_le_iff₀ np] at h
  have light (i) : sigmoid (-⟪v,I.val i⟫) ≤ p.ε/4 := by
    have t : H p < |⟪v,I.val i⟫| := lt_of_not_ge fun e => far ⟨i,e⟩
    have r : H p < ⟪v,I.val i⟫ := by
      rcases lt_abs.mp t with l|l
      · exact l
      have a := Finset.single_le_sum
        (f := fun i => log (1 + exp (-⟪v,I.val i⟫)))
        (fun j _ => log_nonneg (le_add_of_nonneg_right (exp_pos _).le)) (Finset.mem_univ i)
      have b := log_le_log (exp_pos (-⟪v,I.val i⟫))
        (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
      rw [log_exp] at b
      linarith
    rw [sigmoid_def,neg_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    unfold H at r
    rw [div_lt_iff₀ ep] at r
    linarith only [r,mul_le_mul_of_nonneg_left (add_one_le_exp ⟪v,I.val i⟫) ep.le,ep]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => light i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  unfold load at high
  linarith

def room (p : Params) (T j : ℕ) (q : ℝ) (v : Point p) :=
  ‖v‖ + j*(q*p.n*p.R) ≤ q*reach p T

lemma room_start (v : Point p) (hv : v ∈ region p q) (T : ℕ) : room p T T q v := by
  rw [region, Metric.mem_closedBall,dist_zero_right] at hv
  unfold room reach
  linarith

lemma room_here (hp : spec.valid p) (qp : 0 < q) {j : ℕ} {v : Point p} (hv : room p T j q v) :
    v ∈ space p T q := by
  have rp := (geom hp).2.1
  rw [space,Metric.mem_closedBall,dist_zero_right]
  exact (le_add_of_nonneg_right (by positivity)).trans hv

lemma room_next (hp : spec.valid p) (qp : 0 < q) (I : Instance p)
    {j : ℕ} {v : Point p} (hv : room p T (j+1) q v) : room p T j q (move I q v) := by
  have rp := (geom hp).2.1
  have b := norm_add_le (move I q v - v) v
  rw [sub_add_cancel] at b
  unfold room at *
  rw [Nat.cast_succ] at hv
  linarith only [hv,b,move_size hp I v qp,
    mul_le_mul_of_nonneg_left (load_bounds I v).2 (show 0 ≤ q*p.R by positivity)]

lemma spent (hp : spec.valid p) (fine : (p.n:ℝ) < 1/√p.ε) (I : Instance p)
    {u : Point p} (hs : ∀ i, p.γ/2 ≤ ⟪u,I.val i⟫) (qp : 0 < q)
    (big : 8 ≤ q*p.R^2) (j : ℕ) (v : Point p) (hv : room p T j q v) :
    let z := aim p q u
    let d := scaleDist p q
    (v ∉ once I T q j → p.ε/2 < finalLoss I q j v → j*d ≤ ‖v-z‖^2) ∧
    (v ∉ twice I T q j → p.ε < finalLoss I q j v → j*d ≤ ‖v-z‖^2 + 2*d) := by
  intro z d
  have ⟨_,rp,ep,_⟩ := geom hp
  have dp : 0 < d := by unfold d scaleDist; positivity
  induction j generalizing v with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact ⟨fun _ _ => sq_nonneg _,fun _ _ => by positivity⟩
  | succ j ih =>
    have mem := room_here hp qp hv
    have recu := ih _ (room_next hp qp I hv)
    have e := potential hp I hs qp big v
    change ‖move I q v-z‖^2 + 3*d*load I v ≤ ‖v-z‖^2+d/4 at e
    rw [Nat.cast_succ]
    constructor
    · intro no miss
      have far : ¬near I v := fun h => no (Or.inl ⟨mem,h⟩)
      have high : p.ε/2 < loss I.val v := by
        by_contra! h
        rw [frozen I (by linarith : loss I.val v ≤ p.ε)] at miss
        linarith
      have a := high_load hp I v high far
      rw [continue_eq I (outside_step hp fine I far a)] at miss
      have b := recu.1 (fun h => no (Or.inr ⟨mem,h⟩)) miss
      linarith only [e,b,dp,mul_le_mul_of_nonneg_left a dp.le]
    intro no miss
    have high : p.ε < loss I.val v := by
      by_contra! h
      rw [frozen I h] at miss
      linarith
    rw [continue_eq I high] at miss
    by_cases near : near I v
    · have b := recu.1 (fun h => no (Or.inl ⟨mem,near,h⟩)) (by linarith)
      linarith only [e,b,dp,mul_nonneg dp.le (load_bounds I v).1]
    have a := high_load hp I v (by linarith) near
    have b := recu.2 (fun h => no (Or.inr ⟨mem,h⟩)) miss
    linarith only [e,b,dp,mul_le_mul_of_nonneg_left a dp.le]

lemma horizon (hp : spec.valid p) (I : Instance p) (fine : (p.n:ℝ) < 1/√p.ε)
    (time : 32*(p.R/p.γ)^2*(p.n:ℝ) ≤ T) (qp : 0 < q) (big : 8 ≤ q*p.R^2)
    (v : Point p) (hv : v ∈ region p q) :
    (p.ε/2 < finalLoss I q T v → v ∈ once I T q T) ∧
    (p.ε < finalLoss I q T v → v ∈ twice I T q T) := by
  have ⟨gp,rp,_⟩ := geom hp
  obtain ⟨u,hu,hs⟩ := sep I gp
  let z := aim p q u
  let d := scaleDist p q
  have b := spent hp fine I hs qp big T v (room_start v hv T)
  have np : 1 ≤ (p.n:ℝ) := by exact_mod_cast p.n.pos
  have gr := hp.1.2.2.2.2.2
  have high : ‖v-z‖ ≤ 5*q*(p.n:ℝ)*p.R^2/p.γ := by
    apply (norm_sub_le _ _).trans
    unfold z aim
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hu,mul_one]
    rw [region,Metric.mem_closedBall,dist_zero_right] at hv
    have h : q*p.R ≤ q*(p.n:ℝ)*p.R^2/p.γ := by
      rw [le_div_iff₀ gp]
      linarith only [mul_le_mul_of_nonneg_left gr (by positivity : 0 ≤ q*p.R),
        mul_le_mul_of_nonneg_left np (by positivity : 0 ≤ q*p.R^2)]
    exact (add_le_add (hv.trans h) le_rfl).trans_eq (by ring)
  have dp : 0 < d := by unfold d scaleDist; positivity
  have e : (5*q*(p.n:ℝ)*p.R^2/p.γ)^2 = 25*(p.R/p.γ)^2*(p.n:ℝ)*d := by
    unfold d scaleDist
    ring
  have k : 1 ≤ (p.R/p.γ)^2 * (p.n:ℝ) := by nlinarith [hp.1.2.1]
  have h : ‖v-z‖^2 + 2*d < T*d := by
    linarith only [e, pow_le_pow_left₀ (norm_nonneg _) high 2,dp,
      mul_le_mul_of_nonneg_right time dp.le,mul_le_mul_of_nonneg_right k dp.le]
  exact ⟨fun m => Classical.byContradiction fun n => by
    have t : T*d ≤ ‖v-z‖^2 := b.1 n m
    linarith,fun m => Classical.byContradiction fun n => h.not_ge (b.2 n m)⟩

lemma terminal_space (hp : spec.valid p) (I : Instance p) (qp : 0 < q)
    (j : ℕ) (v : Point p) (hv : room p T j q v) :
    (stopped I.val (p.n*q))^[j] v ∈ space p T q := by
  induction j generalizing v with
  | zero => exact room_here hp qp hv
  | succ j ih =>
    by_cases hit : loss I.val v ≤ p.ε
    · have e : stopped I.val (p.n*q) v = v := ite_eq_left hit
      rw [Function.iterate_fixed e]
      exact room_here hp qp hv
    rw [Function.iterate_succ_apply,stopped,ite_eq_right hit]
    exact ih _ (room_next hp qp I hv)

lemma loss_cap (hp : spec.valid p) (I : Instance p) (qp : 1 ≤ q)
    (T : ℕ) (v : Point p) (hv : v ∈ region p q) : finalLoss I q T v ≤ q*cap p T := by
  have rp := (geom hp).2.1
  let w := (stopped I.val (p.n*q))^[T] v
  have h : w ∈ space p T q := terminal_space hp I (by linarith) T v (room_start v hv T)
  rw [space,Metric.mem_closedBall,dist_zero_right] at h
  have row (i) : log (1+exp (-⟪w,I.val i⟫)) ≤ q*cap p T := by
    have ip := (neg_le_abs ⟪w,I.val i⟫).trans ((abs_real_inner_le_norm w (I.val i)).trans
      (mul_le_mul h (row_bound I i) (norm_nonneg _) ((norm_nonneg w).trans h)))
    have a : 1 + exp (-⟪w,I.val i⟫) ≤ 2 * exp (q*reach p T*p.R) := by
      have b := one_le_exp_iff.mpr (mul_nonneg ((norm_nonneg w).trans h) rp.le)
      linarith only [b,exp_le_exp.mpr ip]
    have e := log_le_log (by positivity) a
    rw [log_mul (by norm_num) (by positivity),log_exp] at e
    unfold cap
    linarith only [e,qp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [finalLoss,loss,div_le_iff₀ (by positivity),mul_comm (q*cap p T)]
  simpa [w] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)

end

end LongTails.Proofs.MeanLogistic
