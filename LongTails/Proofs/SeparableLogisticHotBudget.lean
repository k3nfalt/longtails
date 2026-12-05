import LongTails.Proofs.SeparableLogisticRepeatedDepth
import LongTails.Proofs.SeparableLogisticHotTuning

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticHotBudget

noncomputable def term (p : Params) (r k : ℕ) : ℕ :=
  let c := (p.R/p.γ)^2
  let J := ⌈Real.sqrt (1+(r:ℝ)/k^2)/2⌉₊
  let u := 2*(J:ℝ)+1
  let C := (r:ℝ)+(u-2)*(k*u+r)^2/(2*r)
  if C<c then
    let s := (1+C/c)/2
    let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
    let V := Q/(1024*max (c/r) ((p.n:ℝ)*u^2/(1-s)))
    let m := ⌊Real.log V/(4*(r-1:ℕ)*Real.log (((r:ℝ)-1)/(1-s)))⌋₊
    (m-1)^(r-1)
  else 0

set_option maxHeartbeats 800000 in
lemma scale {p : Params} {r k : ℕ} (hr : 2≤r) (hk : 0<k) (hn : r+k=(p.n:ℕ))
    (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (η : ℝ) (hη : 0<η) (j : ℕ) (hj : 0<j) (hbound : j≤term p r k) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let J := ⌈Real.sqrt (1+(r:ℝ)/k^2)/2⌉₊
  let u := 2*(J:ℝ)+1
  let C := (r:ℝ)+(u-2)*(k*u+r)^2/(2*r)
  let s := (1+C/c)/2
  let a := (1-s)/((r:ℝ)-1)
  let L := g^2+r*(g^2+s/(u*k))^2/(s-r*g^2)
  let D := min ((r:ℝ)*g^2) ((1-s)/u)/8
  let U := max (c/r) ((p.n:ℝ)*u^2/(1-s))
  let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
  let V := Q/(1024*U)
  let M := Real.log V/(4*(r-1:ℕ)*Real.log (((r:ℝ)-1)/(1-s)))
  let m := ⌊M⌋₊-1
  have hr' : 2≤(r:ℝ) := by exact_mod_cast hr
  have hk' : 1≤(k:ℝ) := by exact_mod_cast hk
  have hrr : 0<(r:ℝ) := by linarith
  have hkk : 0<(k:ℝ) := by linarith
  have hnk : (r:ℝ)+k=p.n := by exact_mod_cast hn
  have hg : 0<g := div_pos hγ hR
  have hcg : c*g^2=1 := by dsimp only [c,g]; field_simp
  have hcp : 0<c := by dsimp [c]; positivity
  obtain ⟨hJ,hroom⟩ := SeparableLogisticHotGeometry.rounds hrr hkk J rfl
  have hJ' : (1:ℝ)≤J := by exact_mod_cast hJ
  have hu : 3≤u := by dsimp only [u]; linarith only [hJ']
  have hu' : 0<u := by linarith
  have hroom' : (r:ℝ)≤(k:ℝ)^2*u*(u-2) := by dsimp only [u]; nlinarith only [hroom]
  have hC₄ : 4≤C := by
    have hkr : 3≤(k:ℝ)*u := by nlinarith only [mul_le_mul_of_nonneg_right hk' hu'.le,hu]
    dsimp only [C]
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (show 1≤u-2 by linarith) (sq_nonneg ((k:ℝ)*u+r)),
      sq_nonneg ((k:ℝ)*u+r-2),hkr,hr',sq_nonneg ((r:ℝ)-2)]
  unfold term at hbound
  dsimp only at hbound
  split at hbound
  next hc =>
    change C<c at hc
    change j≤m^(r-1) at hbound
    obtain ⟨hgap,hs',hrsv,hcap⟩ := SeparableLogisticHotGeometry.calibration hr' hkk hu hg hcg hroom' C (by dsimp only [C]; field_simp) hc
      (s:=s) rfl (Z:=L) rfl rfl
    have hs : 1/2≤s := by dsimp only [s]; linarith only [div_nonneg (by linarith : 0≤C) hcp.le]
    have hθ := sub_pos.mpr hs'
    have hden : 0<(r:ℝ)-1 := by linarith
    have ha : 0<a := div_pos hθ hden
    have ha' : a≤1/2 := by dsimp only [a]; rw [div_le_iff₀ hden]; linarith only [hs,hr']
    have hrow : s=1-((r:ℝ)-1)*a := by dsimp only [a]; field_simp; ring
    obtain ⟨hUr,hUa,hDU,hDp,hDs,hD',hD,h₄,h₈,hres,hnJu⟩ :=
      SeparableLogisticHotTuning.tune hr' hk' hnk hu hg hcg hs hs' hgap (a:=a) rfl hrsv (U:=U) rfl (D:=D) rfl
    have hm : 0<m := by
      by_contra! hw
      rw [show m=0 by omega,zero_pow (by omega : r-1≠0)] at hbound
      omega
    have hF : 0<⌊M⌋₊ := by dsimp only [m] at hm; omega
    have hf := Nat.floor_le ((Nat.floor_pos.mp hF).trans' (by norm_num : (0:ℝ)≤1))
    have hm' : m+1≤⌊M⌋₊ := by dsimp only [m]; omega
    have hsteps : (m:ℝ)+1≤M := by simpa using (Nat.cast_le.mpr hm').trans hf
    obtain ⟨hQ,hacc⟩ := SeparableLogisticRepeatTuning.normalized (by exact_mod_cast p.n.pos : 0<(p.n:ℝ)) hε
    have hUp : 0<U := hrr.trans_le hUr
    have hVp : 0<V := by dsimp only [V]; positivity
    have hlog : 1/a=((r:ℝ)-1)/(1-s) := by simp only [a,one_div_div]
    have hfinal := SeparableLogisticHotTuning.logarithmic (m:= (m:ℝ)) (Nat.cast_nonneg _)
      (d:=((r-1:ℕ):ℝ)) (by exact_mod_cast (by omega : 0<r-1)) hVp ha ha' (by simpa only [hlog] using hsteps)
    let d := (p.n:ℕ)-1
    have hd : d+1=(p.n:ℕ) := by dsimp only [d]; omega
    have hd' : 2≤d := by omega
    have hnG : 1≤(d:ℝ)*(1-2*g^2) := by
      have hsq := mul_le_mul_of_nonneg_right (hC₄.trans hc.le) (sq_nonneg g)
      have hdR : (2:ℝ)≤d := by exact_mod_cast hd'
      nlinarith only [hsq,hcg,mul_le_mul_of_nonneg_right hdR
        (show 0≤1-2*g^2 by nlinarith only [hsq,hcg])]
    have hnJ : (p.n:ℝ)*J≤1024*U := by
      apply le_trans _ hnJu
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp only [u]; linarith only [(Nat.cast_nonneg J : 0≤(J:ℝ))]
    let B := η*p.R^2/(p.n:ℝ)
    have hB : 0<B := by dsimp only [B]; positivity
    have hη' : B*(p.n:ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    obtain ⟨I,hI⟩ := SeparableLogisticRepeatedDepth.with_prefix hk hn hr hg ha (by linarith) (by linarith)
      hrow hgap J u L D U rfl rfl hcap hUr hUa hDU hDp hDs hD' hD (fun _ => ⟨h₄,h₈,hres⟩)
      hnJ (by dsimp only [g]; field_simp) hR hε he m hm hQ hacc hfinal hd' hd hnG B hB
    exact ⟨I,by simpa only [hη'] using hI j hbound⟩
  next _ => omega

end LongTails.Proofs.SeparableLogisticHotBudget
