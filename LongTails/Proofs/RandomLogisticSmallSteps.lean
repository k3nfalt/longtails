import LongTails.Proofs.RandomLogisticScales
import LongTails.Proofs.RandomLogisticBarrier

open LongTails.Setups.RandomStartLogistic
open LongTails.Proofs.SeparableLogisticRareDynamics (softplus softplus_nonneg softplus_tail softplus_anti)
open scoped RealInnerProductSpace
open Real

namespace LongTails.Proofs.RandomLogistic

noncomputable section

variable {p : Params}

namespace Plan

variable (P : Plan p) (f : Frame p)

def edge (p : Params) := √(p.R^2-p.γ^2)
def left := f.vec p.γ (edge p) 0 0
def right := f.vec p.γ (-edge p) 0 0
def center := f.vec p.γ 0 0 0
def balanced := P.G.rows (left f) (right f) (center f) (center f)

lemma balanced_valid (hp : spec.valid p) :
    margin (P.balanced f) = p.γ ∧ (⨆ i, ‖P.balanced f i‖) = p.R := by
  have ⟨gp,ratio,rp,_⟩ := data_bounds hp
  have gr : p.γ ≤ p.R := by linarith
  have h : (edge p)^2 = p.R^2-p.γ^2 := sq_sqrt (by nlinarith)
  constructor
  · let u := f.vec 1 0 0 0
    have hu : ‖u‖ = 1 := by
      have : ‖u‖^2 = 1 := by simp [u,Frame.norm]
      nlinarith [norm_nonneg u]
    apply P.G.margin_eq _ _ _ _ u gp hu
    · simp [left,u,Frame.dot]
    · simp [right,u,Frame.dot]
    · simp [center,u,Frame.dot]
    · simp [center,u,Frame.dot]
    intro v hv _ _ hc
    have h' := real_inner_le_norm v u
    rw [hv,hu,one_mul] at h'
    simp [center, Frame.score] at hc
    simp [u,Frame.score] at h'
    linarith [mul_le_mul_of_nonneg_right h' gp.le]
  · have hl : ‖left f‖ = p.R := by
      have he : ‖left f‖^2 = p.R^2 := by rw [left,Frame.norm]; linarith
      nlinarith [norm_nonneg (left f)]
    have hr : ‖right f‖ ≤ p.R := by
      have he : ‖right f‖^2 = p.R^2 := by rw [right,Frame.norm]; linarith
      nlinarith
    have hc : ‖center f‖ ≤ p.R := by
      have he : ‖center f‖^2 = p.γ^2 := by simp [center,Frame.norm]
      nlinarith
    exact P.G.radius _ _ _ _ hl.le hr hc hc (Or.inl hl)

lemma balanced_score (w : Point p) :
    log 2 - p.γ * f.coord w 0 / 2 ≤ loss (P.balanced f) w := by
  have val : loss (P.balanced f) w = P.G.m*softplus ⟪w,left f⟫ +
      P.G.m*softplus ⟪w,right f⟫ + P.G.α*softplus ⟪w,center f⟫ +
      P.G.β*softplus ⟪w,center f⟫ := P.G.average _ _ _ _ (fun v => softplus ⟪w,v⟫)
  rw [val]
  have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
  have eq : P.G.m + P.G.m + P.G.α + P.G.β = 1 := by
    unfold Groups.m Groups.α Groups.β
    rw [← add_div, ← add_div, ← add_div, div_eq_iff np.ne', one_mul]
    exact_mod_cast P.G.total
  have hm : 0 ≤ P.G.m := by linarith [P.mass]
  have hr : 0 ≤ P.G.α := by unfold Groups.α; positivity
  have hb := hm.trans P.order
  have a := mul_le_mul_of_nonneg_left (Family.tangent ⟪w,left f⟫) hm
  have b := mul_le_mul_of_nonneg_left (Family.tangent ⟪w,right f⟫) hm
  have c := mul_le_mul_of_nonneg_left (Family.tangent ⟪w,center f⟫) hr
  have d := mul_le_mul_of_nonneg_left (Family.tangent ⟪w,center f⟫) hb
  simp only [left,right,center,Frame.score] at a b c d ⊢
  linarith only [a,b,c,d,congrArg (fun t => t * (log 2 - p.γ*f.coord w 0/2)) eq]

lemma balanced_lower (hp : spec.valid p) (near : 1/2048 ≤ p.ε)
    (w : Point p) (hw : f.coord w 0 ≤ 0) (η : ℝ) (ep : 0 < η)
    (small : η*p.R^2 ≤ 2^40*L p) (t : ℕ) (ht : t < depth p) :
    p.ε < loss (P.balanced f) ((step (P.balanced f) η)^[t] w) := by
  have ⟨gp,_,rp,eu,el,_,_,mp⟩ := data_bounds hp
  have hl : L p ≤ 12 := by
    have he : 2/p.ε ≤ (2:ℝ)^12 := (div_le_iff₀ eu).mpr (by linarith)
    have h := log_le_log (by positivity) he
    rw [log_pow] at h
    unfold L; linarith [Real.log_two_lt_d9]
  have mb : M p ≤ 32768 :=
    (min_le_right _ _).trans ((div_le_iff₀ eu).mpr (by linarith))
  have sb : (t:ℝ)*η*p.γ^2 < log 2-p.ε := by
    have time := short hp ht
    have ht' : (t:ℝ)*(p.γ/p.R)^2 < (log 2-p.ε)/2^80 := by
      linarith only [time,mul_le_mul_of_nonneg_left mb (sub_pos.mpr el).le,el]
    have eq : (t:ℝ)*η*p.γ^2 = η*p.R^2 * ((t:ℝ)*(p.γ/p.R)^2) := by field_simp
    rw [eq]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show η*p.R^2 ≤ 2^44 by linarith) (by positivity))
    linarith
  have hb (j : ℕ) : f.coord ((step (P.balanced f) η)^[j] w) 0 ≤ j*η*p.γ := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Function.iterate_succ_apply', Frame.step_coord, Nat.cast_succ]
      let v := (step (P.balanced f) η)^[j] w
      have hi (i : Fin p.n) : f.coord (P.balanced f i) 0 = p.γ := by
        obtain ⟨k, rfl⟩ := P.G.idx.surjective i
        rcases k with k|k|k|k <;> simp [balanced,Groups.rows,left,right,center,Frame.eval]
      have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
        mul_le_mul_of_nonneg_right (sigmoid_le_one (-⟪v,P.balanced f i⟫)) gp.le
      simp only [one_mul, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
      have np : (0:ℝ) < p.n := by exact_mod_cast p.n.pos
      have hd := (div_le_iff₀ np).mpr (hs.trans_eq (mul_comm _ _))
      simp only [hi]
      unfold v at hd
      linarith only [ih, mul_le_mul_of_nonneg_left hd ep.le]
  apply lt_of_lt_of_le _ (P.balanced_score f _)
  linarith only [sb, mul_le_mul_of_nonneg_left (hb t) gp.le,el]

end Plan

lemma tail_target (hp : spec.valid p) (fine : p.ε ≤ 1/2048) :
    16*p.ε < exp (-(L p/2)) := by
  have ep := (data_bounds hp).2.2.2.1
  have e : exp (-(L p/2)) ^ 2 = p.ε/2 := by
    rw [sq, ← exp_add, show -(L p/2) + -(L p/2) = -L p by ring,
      exp_neg, L, exp_log (by positivity), inv_div]
  nlinarith [mul_le_mul_of_nonneg_left fine ep.le, exp_pos (-(L p/2))]

lemma Family.slow (D : Family p) (P : Plan p) (eq : D.G = P.G) (hp : spec.valid p)
    (fine : p.ε ≤ 1/2048) (w : Point p) (hw : D.f.coord w 2 ≤ 0)
    (η : ℝ) (ep : 0 < η) (small : η*p.R^2 ≤ 2^40*L p)
    (t : ℕ) (ht : t < depth p) :
    p.ε < loss D.rows ((step D.rows η)^[t] w) := by
  let B := η*p.R^2
  let v := (step D.rows η)^[t] w
  have ⟨gp,_,rp,_,_,hl,_⟩ := data_bounds hp
  have bp : 0 < B := by unfold B; positivity
  have z : D.Z B w ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hw) bp.le
  have hz : D.Z B v ≤ 3/2^60 := by
    have time := work hp P ht
    rw [← eq] at time
    have h := (D.progress rp bp rfl w t).1
    unfold v
    linarith only [time,h,z]
  by_contra! hit
  obtain ⟨ha,hc,hr⟩ := D.needed hit
  have common (s : ℝ) (h : D.G.m*softplus s ≤ p.ε) : L p/2 ≤ s := by
    by_contra! low
    have he := (softplus_tail (show 0 ≤ L p/2 by linarith)).trans (softplus_anti low.le)
    linarith only [tail_target hp fine,h,he,
      mul_le_mul_of_nonneg_right D.mass (softplus_nonneg s)]
  have h1 := common _ ha
  have h2 := common _ hc
  have sc := D.scores B v bp
  rw [sc.1] at h1
  rw [sc.2.1] at h2
  rw [sc.2.2.1] at hr
  have xa : L p/4 ≤ B*D.X B v := by linarith
  have za : B*D.Z B v ≤ L p/16 := by
    have h : B ≤ 2^40*L p := small
    linarith only [mul_le_mul_of_nonneg_left hz bp.le,h,hl]
  have hα : 16*p.ε ≤ D.G.α*L p := by rw [eq]; exact P.fine (by linarith)
  have h := mul_le_mul_of_nonneg_left (show L p/8 ≤ B*(-(-D.X B v + D.Z B v)) by
    linarith only [xa,za,hl]) D.freq.2.2.2.le
  linarith only [h,hα,hr,(data_bounds hp).2.2.2.1]

end

end LongTails.Proofs.RandomLogistic
