import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import LongTails.Proofs.SeparableLogisticControlledSchedule
import LongTails.Proofs.SeparableLogisticChainDistribution

namespace LongTails.Proofs.SeparableLogisticFractionalPower

noncomputable def rad (x : ℝ) := x^(3/4:ℝ)
noncomputable def mom (x : ℝ) := x*rad x

lemma rad_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rad x := Real.rpow_nonneg hx _
lemma rad_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : rad x ≤ rad y := Real.rpow_le_rpow hx h (by norm_num)
lemma rad_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : rad (x*y)=rad x*rad y := Real.mul_rpow hx hy
lemma rad_inv {x : ℝ} (hx : 0 ≤ x) : rad (1/x)=1/rad x := by simp only [one_div,rad,Real.inv_rpow hx]
lemma rad_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : rad (x^k)=(rad x)^k := by
  simp only [rad,← Real.rpow_natCast,← Real.rpow_mul hx,mul_comm (k:ℝ)]
lemma rad_spec {x : ℝ} (hx : 0 ≤ x) : (rad x)^4=x^3 := by
  rw [rad,← Real.rpow_natCast,← Real.rpow_mul hx,← Real.rpow_natCast]; norm_num
lemma rad_one : rad 1=1 := by simp [rad]
lemma rad_linear {x : ℝ} (hx : 1 ≤ x) : rad x ≤ x := by
  change x^_ ≤ x; simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx (show (3/4:ℝ)≤1 by norm_num)

lemma nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mom x := mul_nonneg hx (rad_pos hx)
lemma mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : mom x ≤ mom y := mul_le_mul h (rad_le hx h) (rad_pos hx) (hx.trans h)
lemma weighted {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : mom (x*y)=mom x*mom y := by dsimp only [mom]; rw [rad_mul hx hy]; ring
lemma quadratic {x : ℝ} (hx : 1 ≤ x) : mom x ≤ x^2 := by dsimp only [mom]; nlinarith only [mul_le_mul_of_nonneg_left (rad_linear hx) (by linarith : 0 ≤ x)]
lemma nth {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : mom (x^k)=(mom x)^k := by simp only [mom,rad_pow hx,mul_pow]
lemma add_one {x : ℝ} (hx : 0 ≤ x) : mom (1+x) ≤ 2*(1+mom x) := by
  have hr : rad (1+x) ≤ 1+rad x := by
    dsimp only [rad]
    simpa only [Real.one_rpow] using Real.rpow_add_le_add_rpow (by norm_num : (0:ℝ)≤1) hx
      (show (0:ℝ) ≤ 3/4 by norm_num) (show (3/4:ℝ)≤1 by norm_num)
  have hu := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1+x)
  by_cases hh : x ≤ 1
  · have hr₁ := (rad_le hx hh).trans_eq rad_one
    have h := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hr₁)
    dsimp only [mom]; nlinarith only [hu,h]
  · have hr₁ := rad_le (x := 1) (by norm_num) (le_of_not_ge hh)
    rw [rad_one] at hr₁
    have h := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) (sub_nonneg.mpr hr₁)
    dsimp only [mom]; nlinarith only [hu,h]

lemma inside {P Q b r : ℝ} (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hdec : Q+b*r ≤ P) (hamp : r ≤ 4*P) : mom Q+b*mom r/4 ≤ mom P := by
  have hPQ : Q ≤ P := by linarith only [hdec,mul_nonneg hb hr]
  have hP := hQ.trans hPQ
  have h₁ := mul_le_mul_of_nonneg_right hdec (rad_pos hP)
  have h₂ := rad_le hr hamp
  rw [rad_mul (by norm_num) hP] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (rad_linear (by norm_num : (1:ℝ) ≤ 4)) (rad_pos hP)
  have h₄ := mul_le_mul_of_nonneg_left (h₂.trans h₃) (mul_nonneg hb hr)
  have h₅ := mul_le_mul_of_nonneg_left (rad_le hQ hPQ) hQ
  dsimp only [mom]; nlinarith only [h₁,h₄,h₅]

end LongTails.Proofs.SeparableLogisticFractionalPower

namespace LongTails.Proofs.SeparableLogisticFractionalMacro

open LongTails.Proofs.SeparableLogisticFractionalPower
open LongTails.Proofs.SeparableLogisticMacroCharge (Moment)

private noncomputable def fractional : Moment where
  value := mom
  nonneg := SeparableLogisticFractionalPower.nonneg
  mono := SeparableLogisticFractionalPower.mono
  spend := SeparableLogisticFractionalPower.inside

lemma account (P : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (j m i : ℕ) {C d b : ℝ}
    (hC : 1 ≤ C) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hr : ∀ t,0 ≤ r t) (hp : ∀ t,0 ≤ P i t)
    (hroot : ∀ i, j < i → P i 0 ≤ C)
    (hup : ∀ t < m,∀ i, j+t < i → P i (t+1) ≤ P i t+d*(1+r t))
    (hcap : ∀ t < m,r t ≤ 4*P (j+t) t)
    (hdec : ∀ t < m,i ≤ j+t → P i (t+1)+(if i=j+t then b*r t else 0) ≤ P i t) :
    mom (P i m)+(∑ t ∈ Finset.range m,if i=j+t then b*mom (r t)/4 else 0) ≤ mom (P i 0)+
      (if j < i then mom ((C+d*(1+r 0))*(1+5*d)^(i-j)) else 0) :=
  fractional.account P r j m i hC hd hb hr hp hroot hup hcap hdec

lemma charge (P : ℕ → ℕ → ℝ) (r : ℕ → ℝ) (level : ℕ → ℕ) (root : ℕ → Prop)
    [DecidablePred root] (T i : ℕ) (C d b : ℝ) (hC : 1 ≤ C) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hstart : 0 < T → root 0) (hrelay : ∀ t,t+1 < T → ¬root (t+1) → level (t+1)=level t+1)
    (hr : ∀ t,0 ≤ r t) (hp : ∀ t,0 ≤ P i t)
    (hroot : ∀ t < T,root t → ∀ l,level t < l → P l t ≤ C)
    (hup : ∀ t < T,∀ l, level t < l → P l (t+1) ≤ P l t+d*(1+r t))
    (hcap : ∀ t < T,r t ≤ 4*P (level t) t)
    (hdec : ∀ t < T,i ≤ level t → P i (t+1)+(if i=level t then b*r t else 0) ≤ P i t) :
    mom (P i T)+(∑ t ∈ Finset.range T,if i=level t then b*mom (r t)/4 else 0) ≤
      mom (P i 0)+∑ t ∈ Finset.range T,if root t ∧ level t < i then
        mom ((C+d*(1+r t))*(1+5*d)^(i-level t)) else 0 :=
  SeparableLogisticMacroPartition.charge_moment fractional P r level root T i C d b hC hd hb
    hstart hrelay hr hp hroot hup hcap hdec

end LongTails.Proofs.SeparableLogisticFractionalMacro

namespace LongTails.Proofs.SeparableLogisticFractionalTrace

open LongTails.Proofs.SeparableLogisticFractionalPower
open LongTails.Proofs.SeparableLogisticTraceMoments

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticGeometricSites

variable {k : ℕ}

lemma charge (F : Model k) (x : ℕ → Node F) (T : ℕ) (l : Fin (k+1)) (hl : 0 < l.val)
    (hstart : 0 < T → root F x 0) (hm : ∀ t < T,Move F (x t) (x (t+1))) :
    letI : DecidablePred (root F x) := Classical.decPred _
    (∑ t ∈ Finset.range T,if l=(active x t).1 then F.b/128*mom (load F x t)/4 else 0) ≤
      mom (potential F.π F.w (x 0).Y l)+∑ t ∈ Finset.range T,if root F x t ∧ (active x t).1 < l then
        mom ((96+96*F.b*(1+load F x t))*(1+5*(96*F.b))^(l.val-(active x t).1.val)) else 0 := by
  classical
  let L := fun t => (active x t).1.val
  let P := extended F x
  have hP (j : Fin (k+1)) (t : ℕ) : P j.val t=potential F.π F.w (x t).Y j := by simp [P,extended,j.isLt]
  have hpos (t : ℕ) : 0 ≤ P l.val t := by
    rw [hP,potential]
    exact div_nonneg (terminal_cap F.env (x t).state F.π (fun i => (F.hp i).le) (l,false)).2
      (mul_nonneg (F.hp l).le (F.wp l).le)
  have hload (t : ℕ) : 0 ≤ load F x t := div_nonneg (mass_pos F _ _).le (F.wp _).le
  have hs := SeparableLogisticFractionalMacro.charge P (load F x) L (root F x) T l.val 96 (96*F.b)
    (F.b/128) (by norm_num) (by linarith [F.hb]) (by linarith [F.hb]) hstart (by
      intro t ht hn
      cases (hm (t+1) ht).chosen with
      | ready hr _ => exact False.elim (hn hr)
      | relay hh _ => exact hh) hload hpos (by
      intro t ht hr j hj
      by_cases hj' : j < k+1
      · let u : Fin (k+1) := ⟨j,hj'⟩
        change P u.val t ≤ _; rw [hP,potential,div_le_iff₀ (mul_pos (F.hp u) (F.wp u))]
        have hh := (regular_cap u F.π F.w (x t).Y (active x t) hr hj (fun i => (F.hp i).le)).trans
          (weight_total u (by linarith [F.hM]) F.π (fun i => (F.hp i).le) F.ratio)
        simpa only [mul_assoc] using hh
      · simp [P,extended,hj']) (by
      intro t ht j hlt
      by_cases hj : j < k+1
      · let u : Fin (k+1) := ⟨j,hj⟩
        change P u.val (t+1) ≤ P u.val t+_
        rw [hP,hP,(hm t ht).update]
        exact export_outside F.toFrame _ _ (active x t) u hlt (fun i => (mass_pos F _ i).le) (hm t ht).cold
      · simp only [P,extended,dite_eq_right hj,zero_add]
        exact mul_nonneg (by linarith [F.hb]) (by linarith [hload t])) (by
      intro t ht
      let a := active x t
      change mass F _ a/F.w a.1 ≤ 4*P a.1.val t
      rw [hP,potential,mul_div_assoc',div_le_div_iff₀ (F.wp a.1) (mul_pos (F.hp a.1) (F.wp a.1))]
      have hh := (terminal_cap F.env (x t).state F.π (fun i => (F.hp i).le) a).1
      have ha : mass F _ a ≤ 2*(x t).Y a := (hm t ht).upper
      have hn := mul_le_mul_of_nonneg_left ha (F.hp a.1).le
      nlinarith only [mul_le_mul_of_nonneg_right hh (F.wp a.1).le,mul_le_mul_of_nonneg_right hn (F.wp a.1).le]) (by
      intro t ht hlt
      let a := active x t
      have m := hm t ht
      have hmin : F.b*F.w a.1/8 ≤ mass F (x (t+1)) a := by
        have hh : F.b*F.w a.1/4 ≤ (x t).Y a := amplitude F.env (x t).state m.chosen
        linarith only [hh,m.lower]
      rw [hP,hP,m.update]
      have hd := export_inside F.toFrame (mass F (x (t+1))) (x t).Y a l hlt hl
        (fun i => (mass_pos F _ i).le) m.cold hmin
      simpa only [load,Fin.val_inj,L,a] using hd)
  have hsum : (∑ t ∈ Finset.range T,if l=(active x t).1 then F.b/128*mom (load F x t)/4 else 0)=
      ∑ t ∈ Finset.range T,if l.val=L t then F.b/128*mom (load F x t)/4 else 0 := by
    dsimp only [L]; simp only [Fin.val_inj]
  rw [hsum]
  have hle := (le_add_of_nonneg_left (nonneg (hpos T))).trans hs
  simpa only [hP,L,Fin.lt_def] using hle

end LongTails.Proofs.SeparableLogisticFractionalTrace
