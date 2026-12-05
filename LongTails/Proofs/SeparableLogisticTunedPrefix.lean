import LongTails.Proofs.SeparableLogisticHotBudget
import LongTails.Proofs.SeparableLogisticStaircaseBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticTunedPrefix

noncomputable def tunedCount (p : Params) (r J i : ℕ) : ℕ :=
  let g := p.γ/p.R
  let k := (p.n:ℝ)-r
  let u := 2*(J:ℝ)+1
  let w := u*k
  let s := max ((8+(i:ℝ))/16) ((w+2*r)*g^2)
  let L := g^2+r*(g^2+s/w)^2/(s-r*g^2)
  let δ := r*s/w-k*(u-2)*L
  let a := (1-s)/((r:ℝ)-1)
  let D := min (1/8) (min ((p.n:ℝ)*g^2/4) (min (δ*w/(4*r)) δ))
  if 2≤r ∧ r<(p.n:ℕ) ∧ 4*g^2≤1 ∧ s<1 ∧ r*g^2<s ∧ L≤1 ∧ 0<δ then
    let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
    let V := Q/(1024*max ((p.n:ℝ)*u) (max (1/a) (1/D)))
    (⌊Real.log V/(4*(r-1:ℕ)*Real.log (1/a))⌋₊-1)^(r-1)
  else 0

set_option maxHeartbeats 800000 in
lemma tuned_at {p : Params} (P : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (η : ℝ) (hη : 0<η) (r J i t : ℕ) (hbound : t≤tunedCount p r J i) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  by_cases ht0 : t=0
  · exact ⟨P,by simpa only [ht0,Function.iterate_zero_apply,loss_zero] using he⟩
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hγ
  let g := p.γ/p.R
  let k₀ := (p.n:ℝ)-r
  let u := 2*(J:ℝ)+1
  let w := u*k₀
  let s := max ((8+(i:ℝ))/16) ((w+2*r)*g^2)
  let L := g^2+r*(g^2+s/w)^2/(s-r*g^2)
  let δ := r*s/w-k₀*(u-2)*L
  let a := (1-s)/((r:ℝ)-1)
  let D := min (1/8) (min ((p.n:ℝ)*g^2/4) (min (δ*w/(4*r)) δ))
  let U := max ((p.n:ℝ)*u) (max (1/a) (1/D))
  let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
  let V := Q/(1024*U)
  let M := Real.log V/(4*(r-1:ℕ)*Real.log (1/a))
  let m := ⌊M⌋₊-1
  have hg : 0<g := div_pos hγ hR
  unfold tunedCount at hbound
  dsimp only at hbound
  split at hbound
  next h =>
    obtain ⟨hr,hrn,hg4,hs1,hgap,hcap,hδ⟩ := h
    change 4*g^2≤1 at hg4
    change s<1 at hs1
    change r*g^2<s at hgap
    change L≤1 at hcap
    change 0<δ at hδ
    change t≤m^(r-1) at hbound
    let k := (p.n:ℕ)-r
    have hk : 0<k := by dsimp only [k]; omega
    have hn : r+k=(p.n:ℕ) := by dsimp only [k]; omega
    have hkc : (k:ℝ)=k₀ := by dsimp only [k,k₀]; rw [Nat.cast_sub hrn.le]
    have hr' : 2≤(r:ℝ) := by exact_mod_cast hr
    have hk' : 1≤k₀ := by rw [← hkc]; exact_mod_cast hk
    have hnp : 0<(p.n:ℝ) := by exact_mod_cast p.n.pos
    have hrn' : (r:ℝ)≤p.n := by exact_mod_cast hrn.le
    have hJ0 : (0:ℝ)≤J := Nat.cast_nonneg J
    have hu : 1≤u := by dsimp only [u]; linarith
    have hw : 0<w := by dsimp only [w]; positivity
    have hG : 0<g^2 := by positivity
    have hi0 : (0:ℝ) ≤ (i:ℝ) := Nat.cast_nonneg i
    have hsh : 1/2≤s := le_trans (by linarith) (le_max_left ((8+(i:ℝ))/16) ((w+2*r)*g^2))
    have hden : 0<(r:ℝ)-1 := by linarith
    have ha : 0<a := div_pos (sub_pos.mpr hs1) hden
    have ha' : a≤1/2 := by dsimp only [a]; rw [div_le_iff₀ hden]; linarith only [hsh,hr']
    have hrow : s=1-((r:ℝ)-1)*a := by dsimp only [a]; field_simp; ring
    have hgap' : 0<s-r*g^2 := sub_pos.mpr hgap
    have hD₃ : 0<δ*w/(4*r) := by positivity
    have hDp : 0<D := lt_min (by norm_num) (lt_min (by positivity) (lt_min hD₃ hδ))
    have hD8 : D≤1/8 := min_le_left ..
    have hDn : D≤(p.n:ℝ)*g^2/4 := (min_le_right ..).trans (min_le_left ..)
    have hDδ : D≤δ*w/(4*r) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
    have hDd : D≤δ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
    have hUn : (p.n:ℝ)*u≤U := le_max_left ..
    have hUa : 1/a≤U := (le_max_left ..).trans (le_max_right ..)
    have hUD : 1/D≤U := (le_max_right ..).trans (le_max_right ..)
    have hUp : 0<U := lt_of_lt_of_le (by positivity) hUn
    have hDU : 1≤D*U := by
      have := mul_le_mul_of_nonneg_left hUD hDp.le
      rwa [mul_one_div_cancel hDp.ne'] at this
    have hUu : u≤U := le_trans (by nlinarith only [hu,show (1:ℝ)≤p.n by linarith]) hUn
    have hUr : (r:ℝ)≤U := le_trans (by nlinarith only [hu,hrn',hnp]) hUn
    have hm : 0<m := by
      by_contra! hw
      rw [show m=0 by omega,zero_pow (by omega : r-1≠0)] at hbound
      omega
    have hF : 0<⌊M⌋₊ := by dsimp only [m] at hm; omega
    have hf := Nat.floor_le ((Nat.floor_pos.mp hF).trans' (by norm_num : (0:ℝ)≤1))
    have hm' : m+1≤⌊M⌋₊ := by dsimp only [m]; omega
    have hsteps : (m:ℝ)+1≤M := by simpa using (Nat.cast_le.mpr hm').trans hf
    obtain ⟨hQ,hacc⟩ := SeparableLogisticRepeatTuning.normalized hnp hε
    have hVp : 0<V := by dsimp only [V]; positivity
    have hfinal := SeparableLogisticHotTuning.logarithmic (m:= (m:ℝ)) (Nat.cast_nonneg _)
      (d:=((r-1:ℕ):ℝ)) (by exact_mod_cast (by omega : 0<r-1)) hVp ha ha' hsteps
    let d := (p.n:ℕ)-1
    have hd : d+1=(p.n:ℕ) := by dsimp only [d]; omega
    have hd' : 2≤d := by omega
    have hnG : 1≤(d:ℝ)*(1-2*g^2) := by
      have hdR : (2:ℝ)≤d := by exact_mod_cast hd'
      nlinarith only [hg4,hdR]
    have hnJ : (p.n:ℝ)*J≤1024*U := by
      have : (p.n:ℝ)*J≤(p.n:ℝ)*u := mul_le_mul_of_nonneg_left (by dsimp only [u]; linarith) hnp.le
      linarith
    have hres : 2*r*D/w+8/(1024*U)≤δ := by
      have h1 : 2*r*D/w≤δ/2 := by
        rw [div_le_iff₀ hw]
        have := (le_div_iff₀ (by positivity : 0<4*(r:ℝ))).mp hDδ
        nlinarith only [this]
      have h2 : 8/(1024*U)≤D/128 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hDU]
      linarith only [h1,h2,hDd,hDp]
    let B := η*p.R^2/(p.n:ℝ)
    have hB : 0<B := by dsimp only [B]; positivity
    have hη' : B*(p.n:ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    have hwk : w=u*(k:ℝ) := by rw [hkc]
    obtain ⟨I,hI⟩ := SeparableLogisticRepeatedDepth.with_prefix hk hn hr hg ha (by linarith) (by linarith)
      hrow hgap' J u L D U rfl (by rw [hkc]) hcap hUr hUa (by nlinarith only [hDU]) hDp
      (by linarith) (by linarith) (by linarith)
      (fun _ => ⟨by linarith,by nlinarith only [hUu,hsh,hUp],by rw [hkc]; exact hres⟩)
      hnJ (by dsimp only [g]; field_simp) hR hε he m hm hQ hacc hfinal hd' hd hnG B hB
    exact ⟨I,by simpa only [hη'] using hI t hbound⟩
  next _ => omega

end LongTails.Proofs.SeparableLogisticTunedPrefix
