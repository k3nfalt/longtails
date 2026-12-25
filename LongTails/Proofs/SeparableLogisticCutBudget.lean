import LongTails.Proofs.SeparableLogisticAttenuatedDuration

namespace LongTails.Proofs.SeparableLogisticFractionalPower

noncomputable def mom (x : ℝ) := x*Real.sqrt x

lemma nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mom x := mul_nonneg hx (Real.sqrt_nonneg x)
lemma mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : mom x ≤ mom y :=
  mul_le_mul h (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x) (hx.trans h)
lemma weighted {x : ℝ} (y : ℝ) (hx : 0 ≤ x) : mom (x*y)=mom x*mom y := by
  dsimp only [mom]; rw [Real.sqrt_mul hx]; ring
lemma add_one {x : ℝ} (hx : 0 ≤ x) : mom (1+x) ≤ 2*(1+mom x) := by
  have hs := Real.sqrt_nonneg x
  have hq := Real.sq_sqrt hx
  have hr : Real.sqrt (1+x) ≤ 1+Real.sqrt x :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [hs,hq])
  have hu := mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1+x)
  dsimp only [mom]
  nlinarith only [hu,hq,mul_nonneg (sq_nonneg (Real.sqrt x-1)) (by linarith : 0 ≤ Real.sqrt x+1)]

lemma inside {P Q b r : ℝ} (hQ : 0 ≤ Q) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hdec : Q+b*r ≤ P) (hamp : r ≤ 4*P) : mom Q+b*mom r/4 ≤ mom P := by
  have hbr := mul_nonneg hb hr
  have hPQ : Q ≤ P := by linarith only [hdec,hbr]
  have h₁ := mul_le_mul_of_nonneg_right hdec (Real.sqrt_nonneg P)
  have h₂ : Real.sqrt r ≤ 2*Real.sqrt P := (Real.sqrt_le_left (by positivity)).mpr (by
    rw [mul_pow,Real.sq_sqrt (hQ.trans hPQ)]; linarith only [hamp])
  have h₃ := mul_le_mul_of_nonneg_left h₂ hbr
  have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hPQ) hQ
  dsimp only [mom]
  nlinarith only [h₁,h₃,h₄,mul_nonneg hbr (Real.sqrt_nonneg r)]

lemma truncate {r K : ℝ} (hr : 0 ≤ r) (hK : 0 < K) : r ≤ K^2+mom r/K := by
  rcases le_total r (K^2) with small | large
  · exact small.trans (le_add_of_nonneg_right (div_nonneg (nonneg hr) hK.le))
  · have high := (Real.le_sqrt hK.le hr).mpr large
    have h : r ≤ mom r/K := (le_div_iff₀ hK).mpr (mul_le_mul_of_nonneg_left high hr)
    exact h.trans (le_add_of_nonneg_left (sq_nonneg K))

end LongTails.Proofs.SeparableLogisticFractionalPower

namespace LongTails.Proofs.SeparableLogisticLevelSum

open SeparableLogisticPriority SeparableLogisticControlledTrace SeparableLogisticCutEvolution
open SeparableLogisticWarmState SeparableLogisticLevelCut
open SeparableLogisticTraceMoments SeparableLogisticLevelOccupancy SeparableLogisticChainMass
open SeparableLogisticGeometricSites SeparableLogisticInitialCharge SeparableLogisticFractionalPower

variable {k : ℕ}

lemma charge {b r : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hr : 1/2 ≤ r) :
    mom (96+96*b*(1+r)) ≤ 2^13*(2*r+mom b*mom r) := by
  have hr₀ : 0 ≤ r := by linarith
  have hh : 96+96*b*(1+r) ≤ 192*(1+b*r) := by nlinarith only [hb',mul_nonneg hb.le hr₀]
  have h₁ := mono (by positivity) hh
  rw [weighted _ (by norm_num)] at h₁
  have h₂ := add_one (mul_nonneg hb.le hr₀)
  rw [weighted _ hb.le] at h₂
  have c : mom 192 ≤ 2^12 := by
    have : Real.sqrt 192 ≤ 14 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    dsimp only [mom]; linarith only [this]
  have h₃ := mul_le_mul c h₂ (nonneg (by positivity)) (by positivity)
  linarith only [h₁,h₃,hr]

noncomputable def cutValue (F : Model k) (x : Node F) :=
  potential F.π F.w x.Y

noncomputable def paid (F : Model k) (x : Node F) (j : Fin (k+1)) :=
  ∑ l : Fin (k+1), if 0 < l.val ∧ l ≤ j then (1/2:ℝ)^l.val * mom (cutValue F x l) else 0

noncomputable def budget (F : Model k) (x : Node F) (M : ℝ) :=
  paid F x x.p.1 + 2*(1/2:ℝ)^x.p.1.val*mom M

def Reserve (F : Model k) (x : Node F) (M : ℝ) :=
  1 ≤ M ∧ ∀ l : Fin (k+1), x.p.1 < l → cutValue F x l ≤ M

variable {F : Model k} {x : ℕ → Node F} {t : ℕ} {M : ℝ}

lemma cut_pos (v : Node F) (l : Fin (k+1)) : 0 ≤ cutValue F v l :=
  div_nonneg (terminal_cap F.env v.state F.π (fun i => (F.hp i).le) (l,false)).2
    (mul_nonneg (F.hp _).le (F.wp _).le)

lemma paid_mono (v : Node F) {i j : Fin (k+1)} (h : i ≤ j) : paid F v i ≤ paid F v j := by
  apply Finset.sum_le_sum
  intro l _
  have p := mul_nonneg (show (0:ℝ) ≤ (1/2)^l.val by positivity) (nonneg (cut_pos v l))
  split_ifs with a b c
  · exact le_rfl
  · exact False.elim (b ⟨a.1,a.2.trans h⟩)
  · exact p
  · exact le_rfl

lemma paid_next {v : Node F} (H : Reserve F v M) {j : Fin (k+1)}
    (hj : j.val = v.p.1.val+1) :
    paid F v j ≤ paid F v v.p.1 + (1/2:ℝ)^j.val*mom M := by
  have e : ∀ l : Fin (k+1), (0 < l.val ∧ l ≤ j) ↔ (0 < l.val ∧ l ≤ v.p.1) ∨ l=j := by
    intro l
    simp only [Fin.le_def,Fin.ext_iff]
    omega
  unfold paid
  rw [show (1/2:ℝ)^j.val*mom M = ∑ l : Fin (k+1), if l=j then (1/2:ℝ)^l.val*mom M else 0 by simp,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  by_cases h : l = j
  · subst l
    have g : v.p.1 < j := by omega
    simp only [ite_eq_right (show ¬ (0 < j.val ∧ j ≤ v.p.1) by omega),
      ite_eq_left (show 0 < j.val ∧ j ≤ j by omega), zero_add]
    exact mul_le_mul_of_nonneg_left (mono (cut_pos v j) (H.2 _ g)) (by positivity)
  · simp only [e, h, or_false, ↓reduceIte,add_zero,le_refl]

lemma paid_drop (h : Move F (x t) (x (t+1))) :
    let j := (active x t).1
    let r := load F x t
    paid F (x (t+1)) j + (1/2:ℝ)^j.val*(F.b/512)*mom r ≤
      paid F (x t) j + F.b/512 * (if j.val=0 then mom r else 0) := by
  intro j r
  have hb := F.hb
  have hr : 0 ≤ r := div_nonneg (mass_pos F _ _).le (F.wp _).le
  have e (l : Fin (k+1)) (le : l ≤ j) (hl : 0 < l.val) :
      cutValue F (x (t+1)) l + (if l=j then F.b/128*r else 0) ≤ cutValue F (x t) l := by
    unfold cutValue
    rw [h.update]
    exact export_inside F.toFrame _ _ (active x t) l le hl (fun i => (mass_pos F _ i).le) h.cold
      (raw_pos F x t h)
  let fee (l : Fin (k+1)) := if l=j ∧ 0 < l.val then (1/2:ℝ)^j.val*(F.b/512)*mom r else 0
  have P : paid F (x (t+1)) j + ∑ l, fee l ≤ paid F (x t) j := by
    unfold paid
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro l _
    by_cases hl : 0 < l.val ∧ l ≤ j
    · rw [ite_eq_left hl,ite_eq_left hl]
      simp only [fee,hl.1,and_true]
      by_cases eq : l=j
      · subst l
        have g := e j le_rfl hl.1
        rw [ite_eq_left rfl] at g
        have d := inside (cut_pos _ _) (by linarith only [hb]) hr g
          (SeparableLogisticLeafMoment.root_score F x t j rfl h)
        rw [ite_eq_left rfl]
        linarith only [mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ (1/2)^j.val by positivity)]
      · have g := e l hl.2 hl.1
        rw [ite_eq_right eq, add_zero] at g ⊢
        exact mul_le_mul_of_nonneg_left (mono (cut_pos _ _) g) (by positivity)
    · have m : ¬(l=j ∧ 0 < l.val) := fun u => hl ⟨u.2,u.1.le⟩
      simp only [fee,ite_eq_right hl,ite_eq_right m,zero_add,le_refl]
  rw [Finset.sum_eq_single j (fun l _ h => by simp [fee,h]) (by simp)] at P
  by_cases j0 : j.val = 0
  · simp only [fee,j0,Nat.lt_irrefl,and_false,↓reduceIte,pow_zero,one_mul,add_zero,add_le_add_iff_right] at P ⊢
    exact P
  · have jp : 0 < j.val := Nat.pos_of_ne_zero j0
    rw [ite_eq_right j0, mul_zero, add_zero]
    simpa only [fee,ite_eq_left (And.intro (Eq.refl j) jp)] using P

lemma reserve_move (H : Reserve F (x t) M) (h : Move F (x t) (x (t+1))) (hb : F.b ≤ 1/2^48) :
    let j := (active x t).1
    let v := (1/2:ℝ)^j.val
    let r := load F x t
    ∃ R, Reserve F (x (t+1)) R ∧ paid F (x t) j + 2*v*mom R ≤ budget F (x t) M +
      2^15*v*r + (F.b/1024)*v*mom r := by
  intro j v r
  let p := (x t).p.1
  have b := F.hb
  have r0 : 0 ≤ r := div_nonneg (mass_pos F _ _).le (F.wp _).le
  have v0 : 0 ≤ v := by unfold v; positivity
  have m0 : 0 ≤ M := by linarith only [H.1]
  have m := nonneg m0
  have cap := SeparableLogisticLeafMoment.root_score F x t j rfl h
  have inc (l : Fin (k+1)) (e : j < l) :
      cutValue F (x (t+1)) l ≤ cutValue F (x t) l + 96*F.b*(1+r) := by
    unfold cutValue
    rw [h.update]
    exact export_outside F.toFrame _ _ (active x t) l e (fun i => (mass_pos F _ i).le) h.cold
  have reach (e : j.val = p.val+1) :
      paid F (x t) j + 3*v*mom M ≤ budget F (x t) M := by
    have q : (1/2:ℝ)^p.val = 2*v := by unfold v; rw [e,pow_succ]; ring
    change _ ≤ paid F (x t) p + 2*(1/2:ℝ)^p.val*mom M
    rw [q]
    have u : paid F (x t) j ≤ paid F (x t) p + v*mom M := paid_next H e
    linarith only [u]
  have J : Pick F.w (x t).Y (x t).p (active x t) := h.chosen
  cases J with
  | ready reg step =>
    have high : paid F (x t) j ≤ budget F (x t) M := by
      by_cases jp : j ≤ p
      · exact (paid_mono (x t) jp).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) m))
      · have e : j.val = p.val+1 := by change j.val ≤ p.val+1 at step; omega
        linarith only [reach e,mul_nonneg v0 m]
    have lower : 1/2 ≤ r := root_load F x t h reg
    refine ⟨96+96*F.b*(1+r),⟨by linarith only [mul_nonneg b.le r0,b],fun l hl => ?_⟩,?_⟩
    · apply (inc l hl).trans
      apply add_le_add_left
      unfold cutValue potential
      rw [div_le_iff₀ (mul_pos (F.hp _) (F.wp _))]
      have e := (regular_cap l F.π F.w (x t).Y (active x t) reg hl (fun i => (F.hp i).le)).trans
        (weight_total l (by linarith only [F.hM]) F.π (fun i => (F.hp i).le) F.ratio)
      simpa only [mul_assoc] using e
    · have sm : 2^14*mom F.b ≤ F.b/1024 := by
        have u : Real.sqrt F.b ≤ 1/2^24 := (Real.sqrt_le_left (by norm_num)).mpr (hb.trans (by norm_num))
        unfold mom
        linarith only [mul_le_mul_of_nonneg_left u b.le]
      have g := charge b (by linarith only [hb]) lower
      linarith only [high,mul_le_mul_of_nonneg_left g v0,
        mul_le_mul_of_nonneg_right sm (mul_nonneg v0 (nonneg r0))]
  | relay step _ =>
    change j.val = p.val+1 at step
    let A := 1+5*(96*F.b)
    have a0 : 1 ≤ A := by unfold A; linarith only [b]
    have a1 : A ≤ 101/100 := by unfold A; linarith only [hb]
    have am : mom A ≤ 3/2 := by
      have e : Real.sqrt A ≤ A := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith only [a0])
      unfold mom; nlinarith only [a0,a1,e]
    have hM : r ≤ 4*M := by
      have d := H.2 j (show p < j by omega)
      change r ≤ 4*cutValue F (x t) j at cap
      linarith only [cap,d]
    refine ⟨A*M,⟨one_le_mul_of_one_le_of_one_le a0 H.1,fun l hl => ?_⟩,?_⟩
    · change j < l at hl
      have d := H.2 l (show p < l by omega)
      apply (inc l hl).trans
      unfold A
      linarith only [d,mul_le_mul_of_nonneg_left (show 1+r ≤ 5*M by linarith only [H.1,hM]) b.le]
    · rw [weighted M (by linarith only [a0] : 0 ≤ A)]
      linarith only [reach step,mul_le_mul_of_nonneg_right am (mul_nonneg v0 m),
        mul_nonneg v0 r0,mul_nonneg b.le (mul_nonneg v0 (nonneg r0))]

noncomputable def cost (F : Model k) (x : ℕ → Node F) (t : ℕ) :=
  let j := (active x t).1.val
  let r := load F x t
  (1/2:ℝ)^j*(F.b/1024)*mom r - 2^15*(1/2:ℝ)^j*r -
    F.b/512*(if j=0 then mom r else 0)

lemma account (F : Model k) (x : ℕ → Node F) (T : ℕ)
    (hm : ∀ t < T, Move F (x t) (x (t+1))) (hb : F.b ≤ 1/2^48)
    (first : (x 0).p.1 = 0) (init : ∀ l : Fin (k+1),0 < l.val → cutValue F (x 0) l ≤ 96) :
    ∑ t ∈ Finset.range T,cost F x t ≤ 2^11 := by
  have path (n : ℕ) (hn : n ≤ T) : ∃ M, Reserve F (x n) M ∧
      budget F (x n) M + ∑ t ∈ Finset.range n,cost F x t ≤ 2^11 := by
    induction n with
    | zero =>
      refine ⟨96,⟨by norm_num,fun l h => init l (by rw [first] at h; exact h)⟩,?_⟩
      have z : paid F (x 0) 0 = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        exact ite_eq_right (by simp only [Fin.le_def,Fin.val_zero]; omega)
      unfold budget
      rw [first,z]
      have sq : Real.sqrt 96 ≤ 10 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      simp only [Fin.val_zero,pow_zero,Finset.range_zero,Finset.sum_empty,mom]
      linarith only [sq]
    | succ n ih =>
      obtain ⟨M,H,E⟩ := ih (by omega)
      obtain ⟨R,U,B⟩ := reserve_move H (hm n hn) hb
      have d := paid_drop (hm n hn)
      refine ⟨R,U,?_⟩
      rw [Finset.sum_range_succ]
      change paid F (x (n+1)) (active x n).1 + 2*(1/2:ℝ)^(active x n).1.val*mom R + _ ≤ _
      dsimp only [cost] at E d ⊢
      linarith only [E,B,d]
  obtain ⟨M,H,E⟩ := path T le_rfl
  have p : 0 ≤ paid F (x T) (x T).p.1 := by
    apply Finset.sum_nonneg
    intro l _
    split
    · exact mul_nonneg (by positivity) (nonneg (cut_pos _ _))
    · exact le_rfl
  have u : 0 ≤ budget F (x T) M :=
    add_nonneg p (mul_nonneg (by positivity) (nonneg (by linarith only [H.1])))
  linarith only [E,u]

end LongTails.Proofs.SeparableLogisticLevelSum
