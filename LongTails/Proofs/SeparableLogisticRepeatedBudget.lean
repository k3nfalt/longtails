import LongTails.Proofs.SeparableLogisticPaddedDepth
import LongTails.Proofs.SeparableLogisticRepeatedDepth
import LongTails.Proofs.SeparableLogisticHotBudget
import LongTails.Proofs.SeparableLogisticRepeatedGeometry
import LongTails.Proofs.SeparableLogisticModerateBridge

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticRepeatedBudget

noncomputable def term (p : Params) (r k : ℕ) : ℕ :=
  let c := (p.R/p.γ)^2
  let b := k*(c-1)-2*r
  let s := 2*r*k/(b+Real.sqrt (b^2-4*r^2*c))
  if 2*r*(p.R/p.γ) ≤ b ∧ s<1 then
    let d := r-1
    let a := (1-s)/((r:ℝ)-1)
    let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
    let V := Q/(1024*max (r:ℝ) (max (c/r) (1/a)))
    let m := max 1 ⌊min (V^(1/(d:ℝ))/2) (Real.log V/(2*d*Real.log (1/a)))⌋₊
    (m-1)^(r-1)
  else 0

noncomputable def count (p : Params) : ℕ :=
  let c := (p.R/p.γ)^2
  (Finset.range ((p.n:ℕ)-2)).sup fun i =>
    let r := i+2
    let full := (p.n:ℕ)=(r+1)*⌊(p.n:ℝ)/((r:ℝ)+1)⌋₊
    max (SeparableLogisticPaddedDepth.depth r (if full then c else c-1) (if full then p.ε else 2*p.ε))
      (max (term p r ((p.n:ℕ)-r)) (SeparableLogisticHotBudget.term p r ((p.n:ℕ)-r)))

lemma scale {p : Params} {r k : ℕ} (hr : 2≤r) (hk : 0<k) (hn : r+k=(p.n:ℕ))
    (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (η : ℝ) (hη : 0<η) (j : ℕ) (hj : 0<j) (hbound : j≤term p r k) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let b := k*(c-1)-2*r
  let s := 2*r*k/(b+Real.sqrt (b^2-4*r^2*c))
  let a := (1-s)/((r:ℝ)-1)
  let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
  let V := Q/(1024*max (r:ℝ) (max (c/r) (1/a)))
  let D := r-1
  let M := min (V^(1/(D:ℝ))/2) (Real.log V/(2*D*Real.log (1/a)))
  let m := ⌊M⌋₊-1
  have hr' : 2≤(r:ℝ) := by exact_mod_cast hr
  have hk' : 0<(k:ℝ) := by exact_mod_cast hk
  have hg : 0<g := div_pos hγ hR
  have hcg : c*g^2=1 := by dsimp only [c,g]; field_simp
  unfold term at hbound
  dsimp only at hbound
  split at hbound
  next hw =>
    obtain ⟨hb,hs⟩ := hw
    change s<1 at hs
    have hb' : 2*r*Real.sqrt c≤b := by simpa [c,Real.sqrt_sq (div_pos hR hγ).le,b] using hb
    obtain ⟨hgap,hcap⟩ := SeparableLogisticRepeatedGeometry.smallest hr' hk' hg hcg b s rfl hb' rfl
    have hsp : 0<s := by linarith [show 0 ≤ (r:ℝ)*g^2 by positivity]
    have hden : 0<(r:ℝ)-1 := by linarith
    have ha : 0<a := div_pos (by linarith) hden
    have ha' : a<1 := by dsimp only [a]; rw [div_lt_one hden]; linarith
    have hrow : s=1-((r:ℝ)-1)*a := by dsimp only [a]; field_simp; ring
    have hg' : g≤1 := by nlinarith [mul_le_mul_of_nonneg_right hr' (sq_nonneg g)]
    simp only [show ∀ t : ℕ,max 1 t-1=t-1 from fun t => by omega] at hbound
    change j≤m^(r-1) at hbound
    have hm : 0<m := by
      by_contra! hn
      rw [show m=0 by omega,zero_pow (by omega : r-1≠0)] at hbound
      omega
    have hF : 0<⌊M⌋₊ := by dsimp only [m] at hm; omega
    have hf := Nat.floor_le ((Nat.floor_pos.mp hF).trans' (by norm_num : (0:ℝ)≤1))
    have hm' : m+1≤⌊M⌋₊ := by dsimp only [m]; omega
    have hsteps : (m:ℝ)+1≤M := by simpa using (Nat.cast_le.mpr hm').trans hf
    obtain ⟨hQ,hacc⟩ := SeparableLogisticRepeatTuning.normalized (by exact_mod_cast p.n.pos : 0<(p.n:ℝ)) hε
    let B := η*p.R^2/(p.n:ℝ)
    have hB : 0<B := by dsimp only [B]; positivity
    have hη' : B*(p.n:ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    have hthree : 3*g^2 ≤ 1 := by
      have hks : (r+s)*g^2 ≤ s := by
        apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hk')).mp
        nlinarith only [hcap,show 0 ≤ 2*r*k*s*g^2 by positivity,show 0 ≤ r*s^2 by positivity]
      nlinarith only [hks,mul_le_mul_of_nonneg_right hr' (sq_nonneg g),
        mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr (pow_le_pow_left₀ hg.le hg' 2))]
    let d := (p.n:ℕ)-1
    have hd : d+1=(p.n:ℕ) := by dsimp only [d]; omega
    have hd' : 2≤d := by omega
    have hnG : 1≤(d:ℝ)*(1-2*g^2) := by
      by_cases h : 3≤d
      · have h' : 3≤(d:ℝ) := by exact_mod_cast h
        nlinarith only [hthree,mul_le_mul_of_nonneg_right h' (by linarith : 0≤1-2*g^2)]
      · have hdk : d=2 := by omega
        have hrk : r=2 := by omega
        have hkk : k=1 := by omega
        change 2*r*(p.R/p.γ)≤(k:ℝ)*(c-1)-2*r at hb
        have hbc : 5≤c := by rw [hrk,hkk] at hb; norm_num at hb; linarith [div_pos hR hγ]
        rw [hdk]; norm_num
        nlinarith only [hcg,mul_le_mul_of_nonneg_right hbc (sq_nonneg g)]
    obtain ⟨I,hI⟩ := SeparableLogisticRepeatedDepth.hard hk hn hr hg ha ha' hsp hrow hgap hcap.le
      hcg (by dsimp only [g]; field_simp) hR hε he m hm hQ hacc hsteps hd' hd hnG B hB
    exact ⟨I,by simpa only [hη'] using hI j hbound⟩
  next _ => omega

lemma hard {p : Params} (P : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε)
    (he : p.ε<Real.log 2) (η : ℝ) (hη : 0<η) (j : ℕ) (hj : j≤count p) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  by_cases h : j=0
  · exact ⟨P,by simpa only [h,Function.iterate_zero_apply,loss_zero] using he⟩
  obtain ⟨i,hi,hb⟩ := (Finset.le_sup_iff (show ⊥<j from Nat.pos_of_ne_zero h)).mp hj
  have hir := Finset.mem_range.mp hi
  obtain ho|hh := le_max_iff.mp hb
  · apply SeparableLogisticPaddedDepth.hard P hR hγ hε he η hη j
    unfold SeparableLogisticPaddedDepth.count
    dsimp only
    apply ho.trans
    apply Finset.le_sup (b:=i) _
    exact hi
  · obtain hc|hw := le_max_iff.mp hh
    · exact scale (r:=i+2) (k:=(p.n:ℕ)-(i+2)) (by omega) (by omega) (by omega) hR hγ hε he η hη j
        (Nat.pos_of_ne_zero h) hc
    · exact SeparableLogisticHotBudget.scale (r:=i+2) (k:=(p.n:ℕ)-(i+2)) (by omega) (by omega) (by omega)
        hR hγ hε he η hη j (Nat.pos_of_ne_zero h) hw

end LongTails.Proofs.SeparableLogisticRepeatedBudget
