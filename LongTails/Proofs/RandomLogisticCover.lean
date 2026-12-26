import LongTails.Proofs.RandomLogisticSmallSteps
import LongTails.Proofs.RandomLogisticStarts

open LongTails.Setups.RandomStartLogistic

namespace LongTails.Proofs.RandomLogistic

noncomputable section

variable {p : Params} {η : ℝ} {w : Point p} {T : ℕ}

lemma all_fail (x : Rows p) (h : ∀ t ≤ T, p.ε < loss x ((step x η)^[t] w)) :
    w ∈ miss x η T := by
  by_contra bad
  obtain ⟨j,hj,hit⟩ := (hit_iff x η T w).mp bad
  exact (h j hj).not_ge hit

lemma size_pos (hp : spec.valid p) : 0 < size p := by
  have ⟨gp,_,rp,_⟩ := data_bounds hp
  exact Nat.ceil_pos.mpr (by positivity)

namespace Plan

variable (P : Plan p) (f : Frame p) {B : ℝ}

def y := (P.tiny f false).Y

lemma pitch_score (i : Fin (2*size p)) (B : ℝ) (w : Point p) :
    (P.mid f i).Y B w = P.y f B w * mesh i := by
  have mh : 0 < mesh i := zero_lt_one.trans_le (mesh_range i).1
  change p.R * f.coord w 1 / (B*P.G.m*pitch i) =
    p.R * f.coord w 1 / (B*P.G.m*(1/8)) * mesh i
  rw [pitch, ← mul_div_assoc, div_div_eq_mul_div, div_mul_eq_mul_div]

lemma bounded (hp : spec.valid p) (o : Oriented f w) (bp : 0 < B)
    (h : -(1/2^26) ≤ √3 * p.γ * f.coord w 2 / B) :
    4 * P.y f B w ≤ size p := by
  have ⟨gp,_,rp,_⟩ := data_bounds hp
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

lemma choose (hp : spec.valid p) (o : Oriented f w) (eq : B = η*p.R^2)
    (big : 2^40*L p ≤ B) (ht : T < depth p) :
    ∃ b, Away ((P.tiny f b).Y B (step (P.tiny f b).rows η w)) := by
  let D := P.tiny f false
  let E := P.tiny f true
  have a : D.Large B w T := D.large hp o big ht P rfl
  have b : E.Large B w T := E.large hp o big ht P rfl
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

lemma cover (hp : spec.valid p) (o : Oriented f w) (ep : 0 < η) (ht : T < depth p) :
    w ∈ miss (P.balanced f) η T ∨
    (∃ b, w ∈ miss (P.tiny f b).rows η T) ∨
    (∃ k, ∃ hk : k ≤ size p, ∀ i : Fin (size p),
      w ∈ miss (P.mid f (leftIndex i)).rows η T ∨
      w ∈ miss (P.mid f (rightIndex k hk i)).rows η T) := by
  have ⟨gp,_,rp,_⟩ := data_bounds hp
  let B := η*p.R^2
  have bp : 0 < B := by unfold B; positivity
  rcases le_total B (2^40*L p) with small|big
  · rcases le_total (1/2048) p.ε with near|fine
    · exact Or.inl (all_fail _ fun t h => P.balanced_lower f hp near w o.hx η ep small t
        (h.trans_lt ht))
    · exact Or.inr (Or.inl ⟨false, all_fail _ fun t h =>
        (P.tiny f false).slow P rfl hp fine w (o.hz.trans o.hx) η ep small t (h.trans_lt ht)⟩)
  right
  by_cases hy : P.y f B w < 1/8
  · obtain ⟨b,ha⟩ := P.choose f hp o (η:=η) (B:=B) rfl big ht
    let D := P.tiny f b
    exact Or.inl ⟨b, all_fail D.rows fun t h =>
      D.tiny_miss hp (D.large hp o big (h.trans_lt ht) P rfl) rfl o hy ha⟩
  right
  by_cases hz : -(1/2^26) ≤ √3 * p.γ * f.coord w 2 / B
  · have mid (i : Fin (2*size p)) (hi : Away (P.y f B w * mesh i)) :
        w ∈ miss (P.mid f i).rows η T := by
      rw [← P.pitch_score] at hi
      let D := P.mid f i
      exact all_fail _ fun t h =>
        D.far_miss (D.large hp o big (h.trans_lt ht) P rfl) rfl rfl hi
    obtain ⟨k,hk,h⟩ := paired (le_of_not_gt hy) (P.bounded f hp o bp hz)
    exact ⟨k,hk, fun i => (h i).imp (mid _) (mid _)⟩
  refine ⟨0,Nat.zero_le _,fun i => Or.inl (all_fail _ ?_)⟩
  intro t h
  let D := P.mid f (leftIndex i)
  exact lt_of_not_ge fun hit =>
    hz (D.barrier (D.large hp o big (h.trans_lt ht) P rfl) (η:=η) rfl hit).1

end Plan

end

end LongTails.Proofs.RandomLogistic
