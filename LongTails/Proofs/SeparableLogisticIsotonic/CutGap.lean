import LongTails.Proofs.SeparableLogisticIsotonic.CutDyadic

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutGap

open LogisticRenewal.Thermal CutSlide CutDyadic

lemma supply_gap {n ε t C E b:ℝ} (np:1≤n) (ep:0<ε) (tp:1≤t) (cp:1≤C) (ce:C≤E)
    (j k:ℕ) (bp:2<b) (cost:(j:ℝ)*(1+1/(b-2))^2≤C) :
    let h:=(2:ℝ)^(idx n ε t E)*n
    131072*h*E≤(2:ℝ)^j-1 → b^j≤131072*((2:ℝ)^k*h) →
    idx n ε t C ≤ idx n ε t E+k := by
  intro h num cap
  have nz:=zero_lt_one.trans_le np
  have hp:0<h:=mul_pos (by positivity) nz
  have cn:=zero_le_one.trans cp
  have en:=cn.trans ce
  have target:=idx_spec np ep tp (cp.trans ce)
  change t≤h*ε*(envelope (131072*h) E:ℝ) at target
  have el: (envelope (131072*h) E:ℝ)≤131072*h*E:=Balance.cap (by positivity)
  have room:=CutRuler.supply bp cap cost
  have ismall:1≤(2:ℕ)^j:=one_le_pow₀ (by decide)
  have cast:(2:ℝ)^j-1≤(envelope (131072*((2:ℝ)^k*h)) C:ℝ):=by exact_mod_cast room
  have grow:=el.trans (num.trans cast)
  have kp:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
  have step:h≤(2:ℝ)^k*h:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right kp hp.le
  have both:t≤(((2:ℝ)^k*h)*ε)*(envelope (131072*((2:ℝ)^k*h)) C:ℝ):=
    target.trans (mul_le_mul (mul_le_mul_of_nonneg_right step ep.le) grow (Nat.cast_nonneg _) (by positivity))
  rw [show (2:ℝ)^k*h=(2:ℝ)^(idx n ε t E+k)*n by dsimp only [h];rw [pow_add];ring] at both
  have ex:=exists_idx np ep tp cp
  simp only [idx,dite_eq_left ex]
  exact Nat.find_min' ex both

lemma actual_band {n ε t C:ℝ} (np:1≤n) (ep:0<ε) (t1:1≤t) (tc:t≤C) (N D:ℕ)
    (band:C+(N+D:ℕ)≤2*t) (K:ℝ) :
    let f:=fun i:ℕ=>(LongTails.Algorithms.SeparableLogisticContactStep.cutoff n (C+i) ε:ℝ)
    ((Finset.range N).filter (fun i=> K+1≤f i-f (i+D))).card*K ≤
      (D:ℝ)*((idx n ε t C:ℝ) - (idx n ε t (C+(N+D:ℕ)):ℝ)) := by
  classical
  intro f
  by_cases Kp:0≤K
  · let g:=fun i:ℕ=>(idx n ε t (C+i):ℝ)
    let A:=(Finset.range N).filter (fun i=>K+1≤f i-f (i+D))
    let B:=(Finset.range N).filter (fun i=>K≤g i-g (i+D))
    have sub:A⊆B:=by
      intro i hi
      obtain ⟨ix,pay⟩:=Finset.mem_filter.mp hi
      have il:=Finset.mem_range.mp ix
      have shapes (j:ℕ) (jl:j≤N+D) : g j≤f j ∧ f j≤g j+1:=by
        have v:=price_window np ep t1 (by linarith only [tc,Nat.cast_nonneg j (α:=ℝ)] : t≤C+j)
          ((add_le_add_right ((Nat.cast_le (α:=ℝ)).mpr jl) C).trans band)
        dsimp only [f,g]
        exact_mod_cast v
      exact Finset.mem_filter.mpr ⟨ix,by linarith only [pay,(shapes i (by omega)).2,(shapes (i+D) (by omega)).1]⟩
    have slide:=crossing_rare np ep t1 (t1.trans tc) N D K
    have cost:=mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card sub)) Kp
    change (A.card:ℝ)*K≤_
    exact cost.trans (by simpa only [Nat.cast_zero,add_zero] using slide)
  · have cn:=idx_mono np ep t1 (t1.trans tc) (le_add_of_nonneg_right (Nat.cast_nonneg (N+D) (α:=ℝ)))
    have rhs:=mul_nonneg (Nat.cast_nonneg D (α:=ℝ)) (sub_nonneg.mpr ((Nat.cast_le (α:=ℝ)).mpr cn))
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _ (α:=ℝ)) (le_of_not_ge Kp)).trans rhs

end LongTails.Proofs.SeparableLogisticIsotonic.CutGap
