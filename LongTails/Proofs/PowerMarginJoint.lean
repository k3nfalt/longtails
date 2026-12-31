import LongTails.Proofs.PowerMarginEnvelope

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace LongTails.Proofs.PowerMarginCoding

open PowerMarginMarks Finset Real PowerMarginResidual PowerMarginHistory PowerMarginMistakes
open PowerMarginPrediction DuelingBinaryTesting EuclideanGridNet PowerMarginShell
open PowerMarginReveal PowerMarginEnvelope

variable {S I : Type*} [Fintype I] {n : ℕ}

structure Direction (n : ℕ) (I : Type*) [Fintype I] (τ : ℝ) where
  a : I → Point n
  w : I → ℝ
  norm : ∀ i, ‖a i‖ ∈ Set.Icc (1/3:ℝ) 1
  nonneg : ∀ i, 0 ≤ w i
  total : (∑ i, w i) ∈ Set.Icc (1/2:ℝ) 1
  transfer : ∀ (t : I → ℝ) (g : Point n → ℝ), Integrable g (stdGaussian (Point n)) → (∀ x, 0 ≤ g x) →
      (∀ i x, ‖width n • x - a i‖ < τ → t i ≤ g x) →
      (∑ i, w i * t i) ≤ ∫ x, g x ∂stdGaussian (Point n)

lemma recover (hn : 0 < n) {τ : ℝ} (D : Direction n I τ) (step : S → Bool → S)
    (p : I → S → ℝ) (test : I → S → Bool)
    (out : S → Point n) (ho : ∀ s, ‖out s‖ ≤ 1)
    (ht : ∀ θ s, test θ s → 1/16 ≤ ⟪out s, D.a θ⟫)
    (W : Point n →L[ℝ] Point n)
    (q : S → Bool → Point n × Point n)
    (guess : S → Point n → ℝ) (hg : ∀ s m, guess s m ∈ Set.Icc (1/4 : ℝ) (3/4))
    {r η δ : ℝ} (hr : 0 < r) (hη : 0 < η) (hτ : τ ≤ 1/64) (hτ' : τ ≤ η*(16*r))
    (hp : ∀ θ s, p θ s ∈ Set.Icc (0 : ℝ) 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (hme : ∀ θ s m, 8*(p θ s - guess s m)^2 ≤ μ)
    (he : ∀ θ s m, δ < |p θ s - guess s m| → ∃ j t, 1 ≤ t ∧ |p θ s - guess s m| ≤ δ*t ∧
      hits W r (q s j) ∧ 2*(t*η)*(16*r) ≤ |⟪D.a θ - m, (q s j).1⟫|)
    (k N : ℕ) (s : S)
    (hc : N * (12 * δ^2) + 32/η^2 + 8*k + 8 ≤ (n:ℝ)/1024) :
    (∑ i, D.w i * score step (p i) q W r (4*μ) k (test i) N s []) ≤ (∑ i, D.w i)/8 := by
  let F := fun l t z i => score step (p i) q W r (4*μ) k (test i) l t z
  let c := fun (l : ℕ) (z : List (Point n × Point n)) => l*(12*δ^2)+8*((k:ℝ)-z.length)-n/1024
  have h₁ (l : ℕ) (t : S) (u : State n) (hs : Valid W r u) (hk : u.l.length ≤ k) :
      cost D.a τ η (fun i => F l t u.l i ^2) u ≤ exp (c l u.l+n*‖u.z‖^2) := by
    induction l generalizing t u with
    | zero =>
      refine le_trans (endpoint D.a τ η _ hs hτ hn (out t) (ho t) ?_) ?_
      · intro i
        simp only [F,score,paths]
        split
        next hit =>
          refine ⟨pow_le_one₀ (le_max_left _ _) (max_le zero_le_one
            (sub_le_self _ (mass_nonneg _ _ (by positivity) _ _ _))),fun _ => ht i t hit⟩
        · norm_num
      · have h' : (u.l.length:ℝ) ≤ k := by exact_mod_cast hk
        apply exp_le_exp.mpr
        simp only [c,Nat.cast_zero]
        linarith
    | succ l ih =>
      rcases lt_or_eq_of_le hk with hk'|hk'
      case inr =>
        have hzero (i : I) := score_zero step q W r (4*μ) k (test i) (hp i) (by positivity)
          (l+1) t u.l hk' hs.sep hs.seen
        refine le_trans (integral_nonpos (fun g => above _ _ _ _ _ _ le_rfl (fun i _ => ?_))) (exp_pos _).le
        simp [F,hzero]
      let g := guess t u.m
      let V := fun z i => mix g (F l (step t true) z i ^2) (F l (step t false) z i ^2)
      have hv z i : 0 ≤ V z i :=
        add_nonneg (mul_nonneg (show 0 ≤ g by unfold g; linarith [(hg t u.m).1]) (sq_nonneg _))
          (mul_nonneg (show 0 ≤ 1-g by unfold g; linarith [(hg t u.m).2]) (sq_nonneg _))
      have hstep (v : State n) (h : Valid W r v) (hk : v.l.length ≤ k) :
          cost D.a τ η (V v.l) v ≤ exp (c l v.l+n*‖v.z‖^2) :=
        cost_mix _ _ _ _ h (hg t u.m) _ (ih _ _ h hk) (ih _ _ h hk)
      have hc' : exp (c (l+1) u.l+n*‖u.z‖^2) = exp (12*δ^2) * exp (c l u.l+n*‖u.z‖^2) := by
        rw [← exp_add]
        congr 1
        simp only [c,Nat.cast_add,Nat.cast_one]
        ring
      rw [hc']
      by_cases h : ∃ j, hits W r (q t j) ∧ 16*r ≤ ‖u.R (q t j).1‖
      · obtain ⟨j,hj,hl⟩ := h
        refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by positivity)))
        refine long_bound _ _ _ _ hs hj hr hl hn hμ (V u.l) (V (q t j :: u.l)) (hv _)
          (fun i => disclose step q W r k (test i) (hp i) hμ l t u.l (hg t u.m) (hme i t u.m) j)
          (hstep u hs hk) ?_
        intro y
        let v := reveal u (q t j) y
        have heq : c l v.l = c l u.l - 8 := by
          simp only [c,v,reveal,List.length_cons,Nat.cast_add,Nat.cast_one]
          ring
        rw [← heq]
        exact hstep v (reveal_valid hs hj hr hl y).1 (by simpa [v,reveal] using hk')
      · refine short_bound _ _ _ _ hs hη (V u.l) (hv _) (fun j => (q t j).1) (fun i => p i t-g)
          ?_ ?_ (exp_pos _).le (hstep u hs hk) (fun j b => hstep _ (move_valid hs _ _) hk)
        · intro i
          rw [add_mul,one_mul]
          exact score_bound step q W r (4*μ) k (test i) (hp i) (by positivity) l t u.l u.l (hg t u.m) (Or.inl rfl)
        · intro i y hy hd
          obtain ⟨j,w,hw,h',hj,hd'⟩ := he i t u.m hd
          have hl := (not_le.mp (fun hh => h ⟨j,hj,hh⟩)).le
          obtain ⟨b,hb⟩ := move_step hs hj.1 hl hw hr hη (hy.le.trans hτ') hd'
          exact ⟨j,b,w,hw,h',hb⟩
  let U := fun i => F N s [] i ^2
  have h₀ := valid_begin W r
  have hh := D.transfer (fun i => exp (-(32/η^2))*U i)
    _ (PowerMarginEnvelope.integrable D.a τ η U h₀)
    (PowerMarginEnvelope.nonneg _ _ _ _ _) (fun i x hx => by
      refine le_trans ?_ (below _ _ _ _ (beginAt n) x (i := i) hx)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hz : ‖width n • x‖ ≤ 2 := by
        linarith only [hx,hτ,norm_sub_norm_le (width n • x) (D.a i),(D.norm i).2]
      simp only [beginAt,sub_zero]
      refine exp_le_exp.mpr ?_
      rw [neg_mul,neg_le_neg_iff,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (width n • x)]) (by positivity))
  have h₂ := hh.trans (h₁ N s (beginAt n) h₀ (Nat.zero_le _))
  simp only [beginAt,c,List.length_nil,Nat.cast_zero,norm_zero,mul_left_comm (D.w _) (exp _),← mul_sum] at h₂
  have he' : (∑ i, D.w i * U i) ≤ 1/128 := by
    apply le_of_mul_le_mul_left _ (exp_pos (-(32/η^2)))
    refine h₂.trans ?_
    have hv : exp (-8) ≤ 1/128 := by
      rw [exp_neg,inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      rw [show (8:ℝ) = ↑(8:ℕ)*1 by norm_num,exp_nat_mul]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hc]
  have hl := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (show F N s [] i ≤ 4 * U i + 1/16 by unfold U; nlinarith [sq_nonneg (F N s [] i - 1/8)]) (D.nonneg i)
  simp only [mul_add,mul_left_comm (D.w _) 4, sum_add_distrib,← mul_sum,← sum_mul] at hl
  change (∑ i, D.w i * F N s [] i) ≤ _
  linarith only [he',hl,D.total.1]

end LongTails.Proofs.PowerMarginCoding


namespace LongTails.Proofs.PowerMarginJoint
open PowerMarginWindows PowerMarginHistory PowerMarginCoding EuclideanGridNet
open PowerMarginMarks Finset Real DuelingBinaryTesting

variable {S I : Type*} [Fintype I] {n : ℕ} {Θ J : Type*} [Fintype Θ] [Fintype J]
variable {E : Type*}

lemma joint_test {α : ℝ} (A : Direction n I α) (hα : α ≤ 1/64) (w : Θ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hw₁ : (∑ i, w i) ∈ Set.Icc (3/4:ℝ) 1)
    (W : Θ → Point n →L[ℝ] Point n) {r : ℝ}
    (h : ∀ (l : List (Point n × Point n)), separated r l → ∀ t : Θ → Bool,
      (∀ i, t i → ∀ z ∈ l, hits (W i) r z) →
      (∑ i, if t i then w i else 0) ≤ exp (-(n:ℝ) * l.length / 2))
    (hn : 0 < n) (step : S → Bool → S) (q : S → Bool → Point n × Point n)
    (p : Θ → I → S → ℝ) (test : I → S → Bool)
    (hp : ∀ i θ s, p i θ s ∈ Set.Icc (0 : ℝ) 1)
    (out : S → Point n) (ho : ∀ s, ‖out s‖ ≤ 1)
    (ht : ∀ θ s, test θ s → 1/16 ≤ ⟪out s, A.a θ⟫)
    (m₀ : E) (v : Θ → E → ℝ) {R : ℝ} (hv : ∀ i, v i m₀ ≤ R) (hnn : ∀ i m, 0 ≤ v i m)
    (u : S → E → J → Bool → E)
    (g : I → S → E → ℝ)
    (hg : ∀ θ s m, g θ s m ∈ Set.Icc (1/4 : ℝ) (3/4))
    (f : Θ → S → Point n → ℝ)
    (hf : ∀ i s m, f i s m ∈ Set.Icc (1/4 : ℝ) (3/4))
    {η τ L δ D : ℝ} (hr : 0 < r) (hη : 0 < η) (hτ : 0 < τ) (hα' : α ≤ η*(16*r))
    (he : ∀ i θ s m, D < |p i θ s - g θ s m| → ∃ j b t, 1 ≤ t ∧
      |p i θ s - g θ s m| ≤ D*t ∧ v i (u s m j b) + t*τ^2 ≤ v i m)
    {μ : ℝ} (hμ : 0 ≤ μ) (hme : ∀ i θ s m, 8*(p i θ s - f i s m)^2 ≤ μ)
    (hd : ∀ i θ s m, δ < |p i θ s - f i s m| → ∃ j t, 1 ≤ t ∧
      |p i θ s - f i s m| ≤ δ*t ∧ hits (W i) r (q s j) ∧
      2*(t*η)*(16*r) ≤ |⟪A.a θ - m, (q s j).1⟫|)
    (k N : ℕ) (s : S)
    (hc : N * (12 * δ^2) + 32/η^2 + 8*k + 8 ≤ (n:ℝ)/1024)
    (hμ' : 2*N*(4*μ)*exp (-L) ≤ 1)
    (hc' : N * (8 * D^2 + Fintype.card (J × Bool) * D^2) + 8/τ^2 * R +
      k * L + 9 ≤ (n:ℝ)*k/2) :
    (∑ a : Θ × I, w a.1 * A.w a.2 * acceptance step (p a.1 a.2) (test a.2) N s) ≤
      (∑ a : Θ × I, w a.1 * A.w a.2) / 4 := by
  classical
  let Y := S × List (Point n × Point n)
  let a : Y := (s,[])
  let P := fun i θ (b : Y) => p i θ b.1
  let many := fun i (b : Y) => decide (b.2.length ≤ 2*N ∧ 1/4 ≤ mass (W i) r (4*μ) k b.2.reverse [])
  let F := fun i θ => score step (p i θ) q (W i) r (4*μ) k (test θ) N s []
  let G := fun i θ => acceptance (PowerMarginMarks.append step q) (P i θ) (many i) N a
  have h₁ (θ) : (∑ i, w i * G i θ) ≤ 1/16 := by
    refine sparse_history w hw hw₁.2 W h _ (fun i => P i θ) many m₀ v hv hnn
      (fun z => u z.1) (fun z => g θ z.1) (fun b => hg θ b.1)
      hτ (δ := D) (fun i b => he i θ b.1) k N a (by positivity) hμ' ?_ hc'
    intro b
    by_cases hl : b.2.length ≤ 2*N
    · exact ⟨b.2.reverse, by simpa, fun i hh => (of_decide_eq_true hh).2⟩
    · exact ⟨[],by simp, fun i hh => (hl (of_decide_eq_true hh).1).elim⟩
  have h₂ (i) : (∑ θ, A.w θ * F i θ) ≤ (∑ θ, A.w θ)/8 := by
    exact recover hn A step (p i) test out ho ht (W i) q (f i) (hf i) hr hη hα hα' (hp i) hμ (hme i)
      (δ := δ) (hd i) k N s hc
  have h₃ (i θ) : acceptance step (p i θ) (test θ) N s ≤ 4/3 * F i θ + G i θ := by
    have h₄ : 3/4 * acceptance step (p i θ) (test θ) N s ≤ F i θ + 3/4 * G i θ :=
      PowerMarginMarks.transfer step q (W i) r (4*μ) k (test θ) (hp i θ) N s (many i)
        (fun z l hl hm => by simpa [many,hl] using hm)
    linarith only [h₄]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hw' := A.nonneg
  refine le_trans (b := ∑ i, ∑ θ, w i * A.w θ * (4/3 * F i θ + G i θ))
    (sum_le_sum fun i _ => sum_le_sum fun θ _ =>
      mul_le_mul_of_nonneg_left (h₃ i θ) (mul_nonneg (hw i) (hw' θ))) ?_
  simp only [mul_add, sum_add_distrib, mul_assoc (w _),mul_left_comm (A.w _) (4/3:ℝ),
    ← mul_sum, mul_left_comm (w _) (4/3:ℝ),← sum_mul]
  have h₄ := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h₂ i) (hw i)
  rw [← sum_mul] at h₄
  have h₅ := sum_le_sum (s := univ) fun θ _ => mul_le_mul_of_nonneg_left (h₁ θ) (hw' θ)
  simp only [mul_sum,← sum_mul] at h₅
  rw [sum_comm] at h₅
  simp only [mul_left_comm (A.w _) (w _),← mul_sum] at h₅
  have hw₂ := mul_le_mul_of_nonneg_left hw₁.1 (sum_nonneg (s := univ) fun θ _ => hw' θ)
  linarith only [h₄,h₅,hw₂]

end LongTails.Proofs.PowerMarginJoint
