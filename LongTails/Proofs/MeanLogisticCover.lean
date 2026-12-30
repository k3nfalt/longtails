import LongTails.Proofs.MeanLogisticSmallSteps
import LongTails.Proofs.MeanLogisticStarts

open LongTails.Setups.SeparableLogisticLossGDExpectation

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {η : ℝ} {w : Point p} {T : ℕ}

lemma transfer (x : Rows p) (c : ℝ) (h : ∀ t ≤ T, p.ε < loss x ((step x η)^[t] w))
    (last : c ≤ loss x ((step x η)^[T] w)) : c ≤ loss x ((stopped x η)^[T] w) := by
  have eq (j : ℕ) (hj : j ≤ T) : (stopped x η)^[j] w = (step x η)^[j] w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        stopped, ite_eq_right (h j (by omega)).not_ge]
  rwa [eq T le_rfl]

lemma size_pos (hp : spec.valid p) : 0 < size p := by
  have ⟨gp,_,rp,_⟩ := data_bounds hp
  exact Nat.ceil_pos.mpr (by positivity)

namespace Shape

variable (P : Shape p) (f : Frame p) {B : ℝ}

def y := (P.tiny f false).Y

lemma pitch_score (i : Fin (2*size p)) (B : ℝ) (w : Point p) :
    (P.mid f i).Y B w = P.y f B w * mesh i := by
  have mh : 0 < mesh i := zero_lt_one.trans_le (mesh_range i).1
  change p.R * f.coord w 1 / (B*P.G.m*pitch i) =
    p.R * f.coord w 1 / (B*P.G.m*(1/8)) * mesh i
  rw [pitch, ← mul_div_assoc, div_div_eq_mul_div, div_mul_eq_mul_div]

lemma bounded (gp : 0 < p.γ) (rp : 0 < p.R) (o : Oriented f w) (bp : 0 < B)
    (h : -(1/2^26) ≤ √3 * p.γ * f.coord w 2 / B) :
    4 * P.y f B w ≤ size p := by
  have h1 : 1 ≤ √3 := by norm_num
  have h2 := mul_le_mul_of_nonpos_right h1
    (mul_nonpos_of_nonneg_of_nonpos gp.le (o.hz.trans o.hx))
  rw [le_div_iff₀ bp] at h
  have ub : p.γ * f.coord w 1 ≤ B :=
    by linarith only [h2,h,mul_le_mul_of_nonneg_left o.large gp.le,bp]
  have mp : 0 < P.G.m := by linarith [P.mass]
  apply le_trans _ (Nat.le_ceil _)
  change 4*(p.R*f.coord w 1/(B*P.G.m*(1/8))) ≤ 2^10*(p.R/p.γ)
  field_simp
  linarith only [ub,mul_le_mul_of_nonneg_left P.mass bp.le,bp]

lemma choose (eq : B = η*p.R^2) (a : (P.tiny f false).Large B w T)
    (b : (P.tiny f true).Large B w T) :
    ∃ b, Away ((P.tiny f b).Y B (step (P.tiny f b).rows η w)) := by
  let D := P.tiny f false
  let E := P.tiny f true
  have bp : 0 < B := by linarith [a.big]
  have e := start_choice
    (u:=swing (B*D.k) (D.H B w) (D.Y B w))
    (D.launch_weight a) (Real.sigmoid_le_one _) (E.launch_weight b) (Real.sigmoid_le_one _)
  rcases e with e|e
  · refine ⟨false, ?_⟩
    rw [Family.moveY _ a.rp bp eq]
    exact e
  · refine ⟨true, ?_⟩
    rw [Family.moveY _ a.rp bp eq]
    exact e

end Shape

namespace Plan

variable (P : Plan p) (f : Frame p) {B : ℝ}

def charge (p : Params) (T : ℕ) (B : ℝ) :=
  if T = 0 then 0 else if p.ε ≤ 1/2^23 then 4096*p.ε else
    if 2^40*L p ≤ B then B/2^43 else 0

lemma costly (hp : spec.valid p) (big : 2^40*L p ≤ B) (pos : 0 < T) :
    p.ε < P.G.α*B/2^32 ∧ charge p T B ≤ P.G.α*B/2^32 := by
  have h := P.fine ((min_le_left _ _ : target p ≤ 1/2048).trans (by norm_num))
  have ap : 0 < P.G.α := by
    have := P.G.rp
    have := p.n.pos
    unfold Groups.α; positivity
  have u := mul_le_mul_of_nonneg_left big ap.le
  have ep := hp.1.2.2.1
  rw [charge, ite_eq_right pos.ne']
  split
  next e =>
    rw [show target p = 4096*p.ε from min_eq_right (by linarith)] at h
    constructor <;> linarith
  next e =>
    rw [show target p = 1/2048 from min_eq_left (by linarith)] at h
    have le : L p ≤ 12 := by
      unfold L
      rw [show target p = 1/2048 from min_eq_left (by linarith),
        show (2:ℝ)/(1/2048) = 2^12 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have a : 1/2^11 ≤ P.G.α := by linarith [mul_le_mul_of_nonneg_left le ap.le]
    have bp : 0 < B := by linarith [(data_bounds hp).2.2.2.2.2.1]
    constructor
    · linarith [hp.1.2.2.2.1, Real.log_two_lt_d9]
    · linarith [mul_le_mul_of_nonneg_right a bp.le]

lemma cover (hp : spec.valid p) (o : Oriented f w) (ep : 0 < η) (ht : T < depth p) :
    let poor := fun x => charge p T (η*p.R^2) ≤ loss x ((stopped x η)^[T] w)
    (∃ b, poor (P.tiny f b).rows) ∨
    (∃ k, ∃ hk : k ≤ size p, ∀ i : Fin (size p),
      poor (P.mid f (leftIndex i)).rows ∨ poor (P.mid f (rightIndex k hk i)).rows) := by
  intro poor
  have ⟨gp,_,rp,_⟩ := data_bounds hp
  let B := η*p.R^2
  have bp : 0 < B := by unfold B; positivity
  by_cases pos : T = 0
  · exact Or.inl ⟨false, by unfold poor charge; rw [ite_eq_left pos]; exact loss_nonneg _ _⟩
  by_cases big : 2^40*L p ≤ B
  swap
  · left
    refine ⟨false, ?_⟩
    let D := P.tiny f false
    unfold poor charge
    rw [ite_eq_right pos, ite_eq_right big]
    split
    next fine =>
      have e : target p = 4096*p.ε := min_eq_right (by linarith)
      have low (t : ℕ) (h : t ≤ T) := D.slow P rfl hp (min_le_left _ _) w
        (o.hz.trans o.hx) η ep (le_of_not_ge big) t (h.trans_lt ht)
      apply transfer
      · intro t h
        linarith only [low t h,e,hp.1.2.2.1]
      · exact e.ge.trans (low T le_rfl).le
    exact loss_nonneg _ _
  have ch := P.costly hp big (Nat.pos_of_ne_zero pos)
  have strong (D : Family p) (eq : D.G = P.G) (df : D.f = f)
      (h : ∀ t, 0 < t → t ≤ T → ¬ D.Near B ((step D.rows η)^[t] w)) :
      poor D.rows := by
    apply transfer
    · intro t ht'
      rcases Nat.eq_zero_or_pos t with rfl|pt
      · have a := D.large hp (df.symm ▸ o) big (ht'.trans_lt ht) P eq
        exact hp.1.2.2.2.1.trans_le (D.initial bp a.hx a.hz a.hy a.hu)
      have u : D.G.α*B/2^32 < loss D.rows ((step D.rows η)^[t] w) :=
        lt_of_not_ge fun hit => h t pt ht' (D.near bp hit)
      rw [eq] at u
      exact ch.1.trans u
    have u : D.G.α*B/2^32 < loss D.rows ((step D.rows η)^[T] w) :=
      lt_of_not_ge fun hit => h T (Nat.pos_of_ne_zero pos) le_rfl (D.near bp hit)
    rw [eq] at u
    exact ch.2.trans u.le
  by_cases hy : P.y f B w < 1/8
  · obtain ⟨b,ha⟩ := P.choose f (η:=η) (B:=B) rfl ((P.tiny f false).large hp o big ht P rfl)
      ((P.tiny f true).large hp o big ht P rfl)
    let D := P.tiny f b
    exact Or.inl ⟨b, strong D rfl rfl fun t pt h =>
      D.tiny_miss pt gp (data_bounds hp).2.1 (D.large hp o big (h.trans_lt ht) P rfl) rfl o hy ha⟩
  right
  by_cases hz : -(1/2^26) ≤ √3 * p.γ * f.coord w 2 / B
  · have mid (i : Fin (2*size p)) (hi : Away (P.y f B w * mesh i)) :
        poor (P.mid f i).rows := by
      rw [← P.pitch_score] at hi
      let D := P.mid f i
      exact strong D rfl rfl fun t _ h =>
        D.far_miss (D.large hp o big (h.trans_lt ht) P rfl) rfl rfl hi
    obtain ⟨k,hk,h⟩ := paired (le_of_not_gt hy) (P.bounded f gp rp o bp hz)
    exact ⟨k,hk, fun i => (h i).imp (mid _) (mid _)⟩
  refine ⟨0,Nat.zero_le _,fun i => Or.inl (strong (P.mid f (leftIndex i)) rfl rfl ?_)⟩
  intro t _ h
  let D := P.mid f (leftIndex i)
  exact fun hit => hz (D.barrier (D.large hp o big (h.trans_lt ht) P rfl) (η:=η) rfl hit).1

end Plan

end

end LongTails.Proofs.MeanLogistic
