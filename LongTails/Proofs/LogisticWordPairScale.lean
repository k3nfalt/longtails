import LongTails.Proofs.LogisticWordBudget

open Real
open LongTails.Proofs.SeparableLogisticSquare
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.LogisticWord

lemma pair_plan {d r : ℕ} {A κ Y : ℝ} (hd : 1 ≤ d) (hy : 100 ≤ Y)
    (hr : (r:ℝ) ≤ Y/20) (hyκ : 4*(d:ℝ)*Y ≤ κ) (cap : (4*Y)^d ≤ A) :
    Plan (2*d) (rounds r d) A κ := by
  intro g B δ M D eq rp _ bounds mass sd d8
  have yp : 0 < Y := by linarith
  let b := 1/Y
  have bp : 0 < b := by unfold b; positivity
  have bu : b ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) hy
  have small : (r:ℝ)*b ≤ 1/20 := by unfold b; field_simp; linarith
  have rb : 2*↑(2*d)*g^2 ≤ b := by
    have gp : 0 < g^2 := pos_of_mul_pos_right rp (by positivity)
    rw [← eq,le_div_iff₀ gp] at hyκ
    unfold b; push_cast; rw [le_div_iff₀ yp]; linarith only [hyκ]
  obtain ⟨F,edges⟩ := paired rp rb bu d
  let i : Fin (2*d) := ⟨0,by omega⟩
  have ready : SetFor F b δ M i (fun _ => D) := by
    have := bounds.pos
    exact ⟨fun _ => by linarith,by simpa using mass,fun _ _ => .inl (by linarith)⟩
  have start : 2*(8*δ/b*(4/b)^(d-1)) ≤ D := by
    have e : (4/b)^d ≤ A := by simpa [b] using cap
    have q := (mul_le_mul_of_nonneg_left e (mul_nonneg (by norm_num) bounds.pos.le :
      0 ≤ 8*δ)).trans sd
    rw [← Nat.sub_add_cancel hd, pow_succ] at q
    have eq : 2*(8*δ/b*(4/b)^(d-1))*2 = 8*δ*((4/b)^(d-1)*(4/b)) := by ring
    linarith only [eq,q,d8,bounds.pos]
  obtain ⟨y,l,w,sy,_⟩ := repeat_pair edges bounds bp bu small (d-1) i (by simp [i]; omega)
    _ ready start
  rw [Nat.sub_add_cancel hd] at w
  exact ⟨F,y,w,sy.1,sy.2.1⟩

lemma extra {p : Params} (hp : spec.valid p) (fine : (p.n:ℝ) < 1/sqrt p.ε)
    {η : ℝ} (hη : 0 < η) (t base : ℕ)
    (old : t ≤ base → ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0)) :
    let κ := (p.R/p.γ)^2
    let L := log (1/sqrt p.ε)
    let d := (p.n:ℕ)/4
    let Y := min (κ/(p.n:ℝ)) (exp (L/(1000*d)))
    t ≤ max base (if 100 ≤ Y then ⌊Y/20⌋₊^d else 0) →
    ∃ I : Instance p, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  intro κ L d Y h
  rcases le_max_iff.mp h with h|h
  · exact old h
  split at h
  case isFalse => exact old (h.trans (Nat.zero_le _))
  rename_i hy
  let r := ⌊Y/20⌋₊
  let A := exp (L/100)
  have n5 := hp.1
  have ep : 0 < p.ε := hp.2.2.1
  have np : 0 < (p.n:ℝ) := by exact_mod_cast p.n.pos
  have hd : 1 ≤ d := by unfold d; omega
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℝ) < d := by linarith
  have yp : 0 < Y := by linarith
  have hr : 2 ≤ r := Nat.le_floor (by push_cast; linarith)
  have ru : (r:ℝ) ≤ Y/20 := Nat.floor_le (by positivity)
  have dn : 4*d ≤ (p.n:ℕ) := by unfold d; omega
  have cy : 4*(d:ℝ)*Y ≤ κ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast dn : 4*(d:ℝ) ≤ (p.n:ℝ)) yp.le).trans
      ((le_div_iff₀ np).mp (min_le_left _ _))
  have pow : Y^(10*d) ≤ A := calc
    _ ≤ exp (L/(1000*d))^(10*d) := by gcongr; exact min_le_right _ _
    _ = A := by rw [← exp_nat_mul]; unfold A; congr 1; push_cast; field_simp; ring
  have a : 2^44 ≤ A := calc
    _ ≤ (100:ℝ)^10 := by norm_num
    _ ≤ Y^(10*d) := by
      exact (pow_le_pow_left₀ (by norm_num) hy 10).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    _ ≤ _ := pow
  have cap : (4*Y)^d ≤ A := calc
    _ ≤ (Y^10)^d := by
      gcongr
      exact (show 4*Y ≤ Y^2 by nlinarith).trans (pow_le_pow_right₀ (by linarith) (by decide))
    _ ≤ A := by rw [← pow_mul]; exact pow
  have size := rounds_size hr hd
  have j : (rounds r d:ℝ) ≤ A := calc
    _ ≤ (2*(r:ℝ))^d := by exact_mod_cast (show rounds r d ≤ (2*r)^d by omega)
    _ ≤ (4*Y)^d := by gcongr <;> linarith
    _ ≤ _ := cap
  have ha : 1/sqrt p.ε = A^100 := by
    unfold A L; rw [← exp_nat_mul]; push_cast
    rw [show 100*(log (1/sqrt p.ε)/100) = log (1/sqrt p.ε) by ring,exp_log (by positivity)]
  apply plan_hard hp fine (by omega : 2 ≤ 2*d) a ha j (pair_plan hd hy ru cy cap)
    (.inl ⟨by omega,?_⟩) hη t (h.trans size.1)
  change _ ≤ κ; push_cast; nlinarith

end LongTails.Proofs.LogisticWord
