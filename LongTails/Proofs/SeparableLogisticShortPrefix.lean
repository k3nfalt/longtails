import LongTails.Proofs.SeparableLogisticHotBudget
import LongTails.Proofs.SeparableLogisticStaircaseBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

namespace LongTails.Proofs.SeparableLogisticShortPrefix

lemma calibration {r k u c g s θ L : ℝ} (hr : 2≤r) (hk1 : 1≤k) (hu : 3≤u)
    (hg : 0<g) (hcg : c*g^2=1) (hlow : k^2*u*(u-2)<r) (hhigh : r/(u*k)^2<1)
    (C : ℝ) (hC : C=(1+r+2*r/(u*k))/(1-r/(u*k)^2)) (hc : C<c)
    (hθ : θ=min ((1-r/(u*k)^2)*(1-C/c)) ((1-k^2*u*(u-2)/r)/2)) (hs : s=1-θ)
    (hL : L=g^2+r*(g^2+s/(u*k))^2/(s-r*g^2)) :
    0<s-r*g^2 ∧ s<1 ∧ 1/2≤s ∧ 2*r*(1-s)/(k*u^2)≤r*s/(u*k)-k*(u-2)*L ∧ L≤1 ∧ 4≤C := by
  have hk : 0<k := by linarith
  have hr' : 0<r := by linarith
  have hu' : 0<u := by linarith
  have hq : 0<u*k := by positivity
  have hρ : 0<1-r/(u*k)^2 := by linarith
  have hρ' : 0≤r/(u*k)^2 := by positivity
  have hCeq : C*(1-r/(u*k)^2)=1+r+2*r/(u*k) := by rw [hC]; exact div_mul_cancel₀ _ hρ.ne'
  have hP : 0≤k^2*u*(u-2) := by positivity [show 0≤u-2 by linarith]
  have hC4 : 4≤C := by
    have h1 : 0≤2*r/(u*k) := by positivity
    have hk2 : 1≤k^2 := by nlinarith only [hk1]
    have hu2 : 3≤u*(u-2) := by nlinarith only [hu]
    have h3 : 3<r := by nlinarith only [hlow,mul_le_mul hk2 hu2 (by norm_num) (by positivity)]
    have h2 : 4≤C*(1-r/(u*k)^2) := by rw [hCeq]; linarith
    have hC0 : 0≤C := by
      by_contra! h
      nlinarith only [h,h2,hρ]
    nlinarith only [h2,hC0,hρ']
  have hcp : 0<c := by linarith
  have hG : g^2=1/c := by rw [eq_div_iff hcp.ne']; linear_combination hcg
  have hG0 : 0<g^2 := by positivity
  have hG1 : g^2≤1/4 := by rw [hG]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hCc : C/c=C*g^2 := by rw [hG]; ring
  have hφ : (1-r/(u*k)^2)*(1-C/c)=(1-g^2)*(1-r*g^2)-r*(g^2+1/(u*k))^2 := by
    have e : r/(u*k)^2=r*(1/(u*k))^2 := by ring
    have e2 : 2*r/(u*k)=2*r*(1/(u*k)) := by ring
    rw [hCc]
    rw [e] at hCeq ⊢
    rw [e2] at hCeq
    linear_combination -g^2*hCeq
  have hφ0 : 0<(1-r/(u*k)^2)*(1-C/c) := by
    apply mul_pos hρ
    rw [sub_pos,div_lt_one hcp]; exact hc
  have hlow' : 0<(1-k^2*u*(u-2)/r)/2 := by
    have : k^2*u*(u-2)/r<1 := (div_lt_one hr').mpr hlow
    linarith
  have hθ0 : 0<θ := by rw [hθ]; exact lt_min hφ0 hlow'
  have hθ1 : θ≤(1-r/(u*k)^2)*(1-C/c) := by rw [hθ]; exact min_le_left ..
  have hθ2 : θ≤(1-k^2*u*(u-2)/r)/2 := by rw [hθ]; exact min_le_right ..
  have hdiv : k^2*u*(u-2)/r*r=k^2*u*(u-2) := div_mul_cancel₀ _ hr'.ne'
  have hθ3 : 2*r*θ≤r-k^2*u*(u-2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hθ2 hr'.le,hdiv]
  have hθh : θ≤1/2 := by
    have : 0≤k^2*u*(u-2)/r := by positivity
    linarith
  have hs1 : s<1 := by linarith
  have hsh : 1/2≤s := by linarith
  have hi : 0<1/(u*k) := by positivity
  have hF : r*(g^2+s/(u*k))^2≤(1-g^2)*(s-r*g^2) := by
    have e : s/(u*k)=s*(1/(u*k)) := by ring
    rw [e,hs]
    rw [hφ] at hθ1
    nlinarith only [hθ1,mul_nonneg hθ0.le hG0.le,
      mul_nonneg (mul_nonneg hr'.le hθ0.le) (mul_nonneg hi.le (show 0≤2*g^2+(2-θ)*(1/(u*k)) by positivity [show 0≤2-θ by linarith]))]
  have hgap : 0<s-r*g^2 := by
    by_contra! h
    have h1 : 0<r*(g^2+s/(u*k))^2 := by positivity [show 0<s by linarith]
    nlinarith only [h,h1,hF,hG1]
  have hcap : L≤1 := by
    rw [hL]
    have : r*(g^2+s/(u*k))^2/(s-r*g^2)≤1-g^2 := (div_le_iff₀ hgap).mpr hF
    linarith
  refine ⟨hgap,hs1,hsh,?_,hcap,hC4⟩
  have h1 : k*(u-2)*L≤k*(u-2) := by
    nlinarith only [mul_le_mul_of_nonneg_left hcap (show 0≤k*(u-2) by positivity [show 0≤u-2 by linarith])]
  have h2 : r*s/(u*k)-k*(u-2)=(r*s-k^2*u*(u-2))/(u*k) := by field_simp
  have h3 : 2*r*(1-s)/(k*u^2)≤(r*s-k^2*u*(u-2))/(u*k) := by
    rw [div_le_div_iff₀ (by positivity) hq]
    have hrs : r*s=r-r*θ := by rw [hs]; ring
    have h1s : 1-s=θ := by rw [hs]; ring
    rw [hrs,h1s]
    have hA : 0≤r-k^2*u*(u-2)-2*r*θ := by linarith
    have hB : 0≤r*θ := by positivity
    nlinarith only [mul_nonneg hA (show 0≤k*u^2 by positivity),mul_nonneg hB (show 0≤k*u*(u-2) by positivity [show 0≤u-2 by linarith]),hk,hu',mul_pos hk hu']
  linarith

noncomputable def count (p : Params) (r : ℕ) : ℕ :=
  let c := (p.R/p.γ)^2
  let k := (p.n:ℝ)-r
  let J := ⌈Real.sqrt (1+(r:ℝ)/k^2)/2⌉₊-1
  let u := 2*(J:ℝ)+1
  let ρ := (r:ℝ)/(u*k)^2
  let C := (1+r+2*r/(u*k))/(1-ρ)
  if 2≤r ∧ r<(p.n:ℕ) ∧ 1≤J ∧ k^2*u*(u-2)<r ∧ ρ<1 ∧ C<c then
    let s := 1-min ((1-ρ)*(1-C/c)) ((1-k^2*u*(u-2)/r)/2)
    let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
    let V := Q/(1024*max (c/r) ((p.n:ℝ)*u^2/(1-s)))
    (⌊Real.log V/(4*(r-1:ℕ)*Real.log (((r:ℝ)-1)/(1-s)))⌋₊-1)^(r-1)
  else 0

set_option maxHeartbeats 800000 in
lemma count_at {p : Params} (P : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (η : ℝ) (hη : 0<η) (r j : ℕ) (hbound : j≤count p r) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  by_cases hj0 : j=0
  · exact ⟨P,by simpa only [hj0,Function.iterate_zero_apply,loss_zero] using he⟩
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hγ
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let k₀ := (p.n:ℝ)-r
  let J := ⌈Real.sqrt (1+(r:ℝ)/k₀^2)/2⌉₊-1
  let u := 2*(J:ℝ)+1
  let ρ := (r:ℝ)/(u*k₀)^2
  let C := (1+r+2*r/(u*k₀))/(1-ρ)
  let θ := min ((1-ρ)*(1-C/c)) ((1-k₀^2*u*(u-2)/r)/2)
  let s := 1-θ
  let a := (1-s)/((r:ℝ)-1)
  let L := g^2+r*(g^2+s/(u*k₀))^2/(s-r*g^2)
  let D := min ((r:ℝ)*g^2) ((1-s)/u)/8
  let U := max (c/r) ((p.n:ℝ)*u^2/(1-s))
  let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
  let V := Q/(1024*U)
  let M := Real.log V/(4*(r-1:ℕ)*Real.log (((r:ℝ)-1)/(1-s)))
  let m := ⌊M⌋₊-1
  have hg : 0<g := div_pos hγ hR
  have hcg : c*g^2=1 := by dsimp only [c,g]; field_simp
  unfold count at hbound
  dsimp only at hbound
  split at hbound
  next h =>
    obtain ⟨hr,hrn,hJ,hlow,hhigh,hc⟩ := h
    change 1≤J at hJ
    change k₀^2*u*(u-2)<r at hlow
    change ρ<1 at hhigh
    change C<c at hc
    change j≤m^(r-1) at hbound
    let k := (p.n:ℕ)-r
    have hk : 0<k := by dsimp only [k]; omega
    have hn : r+k=(p.n:ℕ) := by dsimp only [k]; omega
    have hkc : (k:ℝ)=k₀ := by dsimp only [k,k₀]; rw [Nat.cast_sub hrn.le]
    have hr' : 2≤(r:ℝ) := by exact_mod_cast hr
    have hk' : 1≤k₀ := by rw [← hkc]; exact_mod_cast hk
    have hrr : 0<(r:ℝ) := by linarith
    have hkk : 0<k₀ := by linarith
    have hnk : (r:ℝ)+k₀=p.n := by dsimp only [k₀]; ring
    have hcp : 0<c := by dsimp [c]; positivity
    have hJ' : (1:ℝ)≤J := by exact_mod_cast hJ
    have hu : 3≤u := by dsimp only [u]; linarith only [hJ']
    obtain ⟨hgap,hs',hs,hrsv,hcap,hC₄⟩ := calibration hr' hk' hu hg hcg hlow hhigh C rfl hc
      (θ:=θ) rfl (s:=s) rfl (L:=L) rfl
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
    rw [← hkc] at hrsv hres
    obtain ⟨I,hI⟩ := SeparableLogisticRepeatedDepth.with_prefix hk hn hr hg ha (by linarith) (by linarith)
      hrow hgap J u L D U rfl (by rw [hkc]) hcap hUr hUa hDU hDp hDs hD' hD (fun _ => ⟨h₄,h₈,hres⟩)
      hnJ (by dsimp only [g]; field_simp) hR hε he m hm hQ hacc hfinal hd' hd hnG B hB
    exact ⟨I,by simpa only [hη'] using hI j hbound⟩
  next _ => omega

end LongTails.Proofs.SeparableLogisticShortPrefix
