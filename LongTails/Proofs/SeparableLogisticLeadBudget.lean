import LongTails.Proofs.SeparableLogisticLeadStart
import LongTails.Proofs.SeparableLogisticRepeatedDepth
import LongTails.Proofs.SeparableLogisticHotTuning
import LongTails.Proofs.SeparableLogisticStaircaseBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticFiniteWitness

namespace LongTails.Proofs.SeparableLogisticLeadBudget

lemma with_start {p : Params} {r k : ℕ} (hk : 0<k) (hn : r+k=(p.n : ℕ)) (hr : 2≤r)
    {g a s Q : ℝ} (hg : 0<g) (ha : 0<a) (ha' : a<1)
    (hs : 0<s) (he : s=1-((r:ℝ)-1)*a) (hgap : 0<s-r*g^2)
    (J : ℕ) (D U : ℝ)
    (hU : (r:ℝ)≤U) (hUa : 1/a≤U) (hDU : 1≤32*D*U)
    (hDpos : 0<D) (hD' : D≤1/4) (hD : 2*D≤(p.n:ℝ)*g^2/2)
    (hnJ : (p.n:ℝ)*J≤1024*U)
    (hγ : p.R*g=p.γ) (hR : 0<p.R) (hε : 0<p.ε) (h0 : p.ε<Real.log 2)
    (m : ℕ) (hm : 0<m) (hQ : 0<Q) (hacc : (p.n:ℝ)*p.ε*Q^100<1)
    (hsteps : let V := Q/(1024*U)
      (m:ℝ)+1≤min (V^(1/((r-1:ℕ):ℝ))/2) (Real.log V/(2*((r-1:ℕ):ℝ)*Real.log (1/a))))
    {d : ℕ} (hd : 2≤d) (hdn : d+1=(p.n:ℕ)) (hneg : 1≤(d:ℝ)*(1-2*g^2)) (B : ℝ) (hB : 0<B)
    (start : 1024*U≤Q → ∀ V : ℝ, 0<V → V≤1/Q →
      (p.n:ℝ)*J*Real.exp (-(B*(2*V)))≤min (2*V) (Real.exp (-(B*V))) →
      SeparableLogisticRepeatedHorizon.Starts (p:=p) r k J a g D B V) :
    ∃ I : Instance p, ∀ j ≤ m^(r-1),p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  classical
  let V := Q/(1024*U)
  have hr' : 2≤(r:ℝ) := by exact_mod_cast hr
  have hrr : 0<(r:ℝ) := by linarith
  have hU₀ : 0<U := hrr.trans_le hU
  have hV₀ : 0<V := by dsimp [V]; positivity
  obtain ⟨hV,hT,hfire⟩ := SeparableLogisticRepeatTuning.bounds (by omega : 0<r-1) ha ha' hV₀ hsteps
  have hVQ : V*(1024*U)=Q := div_mul_cancel₀ _ (by positivity)
  have hQV : 1024*V≤Q := by nlinarith only [mul_le_mul_of_nonneg_left (show 1≤U by linarith) hV₀.le,hVQ]
  have hQ' : 1024≤Q := by linarith
  have hQr : (r:ℝ)+2≤Q := by nlinarith only [mul_le_mul_of_nonneg_right hV hU₀.le,hVQ,hU,hr']
  have haQ : 4≤a*Q := by
    have hh := (div_le_iff₀ ha).mp hUa
    have hv := mul_le_mul_of_nonneg_left hh hV₀.le
    nlinarith only [congrArg (fun z:ℝ => a*z) hVQ,hv,hV]
  have hQD : 32*V≤D*Q := by
    nlinarith only [mul_le_mul_of_nonneg_left hDU hV₀.le,congrArg (fun z:ℝ => D*z) hVQ]
  have hsize : 1024*U≤Q := by nlinarith only [mul_le_mul_of_nonneg_right hV hU₀.le,hVQ]
  have hlevel : 2≤((p.n:ℝ)*g^2)*Q := by nlinarith only [hQD,hV,mul_le_mul_of_nonneg_right hD hQ.le]
  cases h : List.finRange r with
  | nil => have hh := congrArg List.length h; simp at hh; omega
  | cons i l =>
    have hnod : (i :: l).Nodup := h ▸ List.nodup_finRange r
    have hlen : r=l.length+1 := by simpa using congrArg List.length h
    have hd' : r-1=l.length := by omega
    rw [hd'] at hT hfire ⊢
    have hδ : 32≤a^((2*m+1)*l.length)*D*Q := by
      nlinarith only [hfire,mul_le_mul_of_nonneg_left hQD (pow_nonneg ha.le ((2*m+1)*l.length))]
    have htime : ((schedule m i l).length:ℝ)+4 ≤ Q := by
      have h₁ : ((schedule m i l).length:ℝ)≤(2*(m:ℝ))^l.length := by exact_mod_cast schedule_upper m hm i l
      linarith only [h₁,hT,hQV,hV]
    exact SeparableLogisticRepeatedScale.from_start hk hn hr i l hnod m hm hg ha ha'.le hs he hgap J
      (hnJ.trans hsize) hD hD' hDpos hγ hR hε h0 hQ' hQr haQ (by linarith only [hQD,hV]) hlevel hδ htime
      hacc B hB (start hsize)
      (fun hl T hTQ => SeparableLogisticModerateBridge.scaled hd hdn hg hneg hR hγ hB hQ' hl hε h0 T hTQ hacc)

noncomputable def count (p : Params) (r j : ℕ) : ℕ :=
  let g := p.γ/p.R
  let k := (p.n:ℝ)-r
  let x₀ := g^2+1/k
  let y₀ := g^2+1/(3*k)
  let P₀ := j*x₀+((r:ℝ)-j)*y₀
  let ν₀ := g^2+j*x₀^2+((r:ℝ)-j)*y₀^2+g^2*P₀^2/(1-r*g^2)
  let σ := min (1-ν₀) (min (((r:ℝ)+8*j)/(3*k)-k*ν₀) (k*ν₀-((r:ℝ)+2*j)/(3*k)))
  let a := min (1/(4*(r:ℝ))) (σ*(1-r*g^2)^2/((r:ℝ)+2*j)^2)
  let s := 1-((r:ℝ)-1)*a
  let x := g^2+(s-2*j*a+2*(1+a))/(3*k)
  let y := g^2+(s-2*j*a)/(3*k)
  let P := j*x+((r:ℝ)-j)*y
  let ν := g^2+(j*x^2+((r:ℝ)-j)*y^2+(a+g^2)*P^2/(s-r*g^2))/(1+a)
  let D := min (a/2) (min ((p.n:ℝ)*g^2/4) (min (3*k*a/(4*((r:ℝ)+2*j))) (3*(s-r*g^2)*a/(8*P))))
  if 2≤r ∧ r<(p.n:ℕ) ∧ 1≤j ∧ j<r ∧ 4*g^2≤1 ∧ 0<a ∧ r*g^2<s ∧ ν≤1 ∧
      k*ν+a≤P-r*g^2+2*j*(x-g^2) ∧ P-r*g^2+a≤k*ν then
    let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
    let V := Q/(1024*max (p.n:ℝ) (1/D))
    (⌊Real.log V/(4*(r-1:ℕ)*Real.log (1/a))⌋₊-1)^(r-1)
  else 0

set_option maxHeartbeats 1600000 in
lemma lead_at {p : Params} (P' : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (η : ℝ) (hη : 0<η) (r j t : ℕ) (hbound : t≤count p r j) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  by_cases ht0 : t=0
  · exact ⟨P',by simpa only [ht0,Function.iterate_zero_apply,loss_zero] using he⟩
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P' hγ
  let g := p.γ/p.R
  let k₀ := (p.n:ℝ)-r
  let x₀ := g^2+1/k₀
  let y₀ := g^2+1/(3*k₀)
  let P₀ := j*x₀+((r:ℝ)-j)*y₀
  let ν₀ := g^2+j*x₀^2+((r:ℝ)-j)*y₀^2+g^2*P₀^2/(1-r*g^2)
  let σ := min (1-ν₀) (min (((r:ℝ)+8*j)/(3*k₀)-k₀*ν₀) (k₀*ν₀-((r:ℝ)+2*j)/(3*k₀)))
  let a := min (1/(4*(r:ℝ))) (σ*(1-r*g^2)^2/((r:ℝ)+2*j)^2)
  let s := 1-((r:ℝ)-1)*a
  let x := g^2+(s-2*j*a+2*(1+a))/(3*k₀)
  let y := g^2+(s-2*j*a)/(3*k₀)
  let P := j*x+((r:ℝ)-j)*y
  let ν := g^2+(j*x^2+((r:ℝ)-j)*y^2+(a+g^2)*P^2/(s-r*g^2))/(1+a)
  let D := min (a/2) (min ((p.n:ℝ)*g^2/4) (min (3*k₀*a/(4*((r:ℝ)+2*j))) (3*(s-r*g^2)*a/(8*P))))
  let U := max (p.n:ℝ) (1/D)
  let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
  let V := Q/(1024*U)
  let M := Real.log V/(4*(r-1:ℕ)*Real.log (1/a))
  let m := ⌊M⌋₊-1
  have hg : 0<g := div_pos hγ hR
  unfold count at hbound
  dsimp only at hbound
  split at hbound
  next h =>
    obtain ⟨hr,hrn,hj1,hjr,hg4,ha,hgap,hcap,hhot,hcold⟩ := h
    change 4*g^2≤1 at hg4
    change 0<a at ha
    change r*g^2<s at hgap
    change ν≤1 at hcap
    change k₀*ν+a≤P-r*g^2+2*j*(x-g^2) at hhot
    change P-r*g^2+a≤k₀*ν at hcold
    change t≤m^(r-1) at hbound
    let k := (p.n:ℕ)-r
    have hk : 0<k := by dsimp only [k]; omega
    have hn : r+k=(p.n:ℕ) := by dsimp only [k]; omega
    have hkc : k₀=(k:ℝ) := by dsimp only [k,k₀]; rw [Nat.cast_sub hrn.le]
    have hr' : 2≤(r:ℝ) := by exact_mod_cast hr
    have hk' : 1≤k₀ := by rw [hkc]; exact_mod_cast hk
    have hj' : (1:ℝ)≤j := by exact_mod_cast hj1
    have hjr' : (j:ℝ)+1≤r := by exact_mod_cast hjr
    have hnp : 0<(p.n:ℝ) := by exact_mod_cast p.n.pos
    have hrn' : (r:ℝ)≤p.n := by exact_mod_cast hrn.le
    have ha4 : a≤1/(4*(r:ℝ)) := min_le_left ..
    have hra : (r:ℝ)*a≤1/4 := by
      have := (le_div_iff₀ (by positivity : 0<4*(r:ℝ))).mp ha4
      linarith
    have ha8 : a≤1/8 := by nlinarith only [hra,hr',ha]
    have hs34 : 3/4≤s := by dsimp only [s]; nlinarith only [hra,ha]
    have hs1 : s≤1 := by dsimp only [s]; nlinarith only [ha,hr']
    have hgap' : 0<s-r*g^2 := sub_pos.mpr hgap
    have hG : 0<g^2 := by positivity
    have hja : (j:ℝ)*a≤1/4 := by nlinarith only [hra,hjr',ha]
    have hy0 : 0<y := by
      have : 0≤(s-2*j*a)/(3*k₀) := div_nonneg (by linarith) (by positivity)
      dsimp only [y]; linarith
    have hx0 : 0<x := by
      have : 0≤(s-2*j*a+2*(1+a))/(3*k₀) := div_nonneg (by linarith) (by positivity)
      dsimp only [x]; linarith
    have hP0 : 0<P := by
      dsimp only [P]
      nlinarith only [mul_pos (show (0:ℝ)<j by linarith) hx0,mul_nonneg (show (0:ℝ)≤r-j by linarith) hy0.le]
    have hrj : 0<(r:ℝ)+2*j := by linarith
    have hD₁ : 0<3*k₀*a/(4*((r:ℝ)+2*j)) := by positivity
    have hD₂ : 0<3*(s-r*g^2)*a/(8*P) := by positivity
    have hDp : 0<D := lt_min (by positivity) (lt_min (by positivity) (lt_min hD₁ hD₂))
    have hDa : D≤a/2 := min_le_left ..
    have hDn : D≤(p.n:ℝ)*g^2/4 := (min_le_right ..).trans (min_le_left ..)
    have hDk : D≤3*k₀*a/(4*((r:ℝ)+2*j)) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
    have hDP : D≤3*(s-r*g^2)*a/(8*P) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
    have hUn : (p.n:ℝ)≤U := le_max_left ..
    have hUD : 1/D≤U := le_max_right ..
    have hDU : 1≤D*U := by
      have := mul_le_mul_of_nonneg_left hUD hDp.le
      rwa [mul_one_div_cancel hDp.ne'] at this
    have hUp : 0<U := hnp.trans_le hUn
    have hUa : 1/a≤U := (one_div_le_one_div_of_le hDp (by linarith)).trans hUD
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
      (d:=((r-1:ℕ):ℝ)) (by exact_mod_cast (by omega : 0<r-1)) hVp ha (by linarith) hsteps
    let d := (p.n:ℕ)-1
    have hd : d+1=(p.n:ℕ) := by dsimp only [d]; omega
    have hd' : 2≤d := by omega
    have hnG : 1≤(d:ℝ)*(1-2*g^2) := by
      have hdR : (2:ℝ)≤d := by exact_mod_cast hd'
      nlinarith only [hg4,hdR]
    let B := η*p.R^2/(p.n:ℝ)
    have hB : 0<B := by dsimp only [B]; positivity
    have hη' : B*(p.n:ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    have hxk : x=g^2+(s-2*j*a+2*(1+a))/(3*(k:ℝ)) := by rw [← hkc]
    have hyk : y=g^2+(s-2*j*a)/(3*(k:ℝ)) := by rw [← hkc]
    obtain ⟨I,hI⟩ := with_start hk hn hr hg ha (by linarith) (by linarith) rfl hgap' 2 D U
      (hrn'.trans hUn) hUa (by nlinarith only [hDU]) hDp (by linarith) (by linarith)
      (by push_cast; linarith) (by dsimp only [g]; field_simp) hR hε he m hm hQ hacc hfinal hd' hd hnG B hB
      (fun hsize V' hV' hsmall room => by
        have hQp : 0<Q := hQ
        have hV8 : V'*(2048/a)≤1 := by
          have h1 : 2048/a≤Q := by
            have : 2/a≤1/D := by
              rw [div_le_div_iff₀ ha hDp]; linarith
            have e : 2048/a=1024*(2/a) := by ring
            rw [e]; nlinarith only [this,hUD,hsize]
          have h2 := mul_le_mul hsmall h1 (by positivity) (by positivity : (0:ℝ)≤1/Q)
          rwa [one_div_mul_cancel hQp.ne'] at h2
        have hV'a : 2048*V'≤a := by
          have := mul_le_mul_of_nonneg_right hV8 ha.le
          rw [mul_assoc,div_mul_cancel₀ _ ha.ne'] at this
          linarith
        have e1 : 2*D*((r:ℝ)+2*j)/(3*k₀)≤a/2 := by
          rw [div_le_iff₀ (by positivity)]
          have := (le_div_iff₀ (by positivity : 0<4*((r:ℝ)+2*j))).mp hDk
          nlinarith only [this]
        have e2 : 4*D*P/(3*(s-r*g^2))≤a/2 := by
          rw [div_le_iff₀ (by positivity)]
          have := (le_div_iff₀ (by positivity : 0<8*P)).mp hDP
          nlinarith only [this]
        rw [hkc] at e1 hhot hcold
        exact SeparableLogisticLeadStart.starts hjr hj1 hk ha rfl hs34 hgap' hxk hyk rfl rfl hcap
          (by linarith only [hhot,e1,hV'a,hV']) (by linarith only [hcold,e2,hV'a,hV']) hDa hB hV'
          (by linarith only [hV'a,hV']) (by simpa using room))
    exact ⟨I,by simpa only [hη'] using hI t hbound⟩
  next _ => omega

noncomputable def relayCount (p : Params) (r j i : ℕ) : ℕ :=
  let g := p.γ/p.R
  let k := (p.n:ℝ)-r
  let x₀ := g^2+3/(5*k)
  let y₀ := g^2+1/(5*k)
  let P₀ := j*x₀+((r:ℝ)-j)*y₀
  let ν₀ := g^2+j*x₀^2+((r:ℝ)-j)*y₀^2+g^2*P₀^2/(1-r*g^2)
  let σ := min (1-ν₀) (min (((r:ℝ)+2*j)/(5*k)-k*ν₀) (min (3*(k*ν₀)-((r:ℝ)+2*j)/(5*k)) (((r:ℝ)+8*j)/(5*k)-3*(k*ν₀))))
  let a := min (1/(4*(r:ℝ))) (σ*(1-r*g^2)^2/((r:ℝ)+2*j)^2+i/(64*r))
  let s := 1-((r:ℝ)-1)*a
  let x := g^2+(s-2*j*a+2*(1+a))/(5*k)
  let y := g^2+(s-2*j*a)/(5*k)
  let P := j*x+((r:ℝ)-j)*y
  let ν := g^2+(j*x^2+((r:ℝ)-j)*y^2+(a+g^2)*P^2/(s-r*g^2))/(1+a)
  let D := min (a/2) (min ((p.n:ℝ)*g^2/4) (min (5*k*a/(4*((r:ℝ)+2*j))) (5*(s-r*g^2)*a/(24*P))))
  if 2≤r ∧ r<(p.n:ℕ) ∧ 1≤j ∧ j<r ∧ 4*g^2≤1 ∧ 0<a ∧ r*g^2<s ∧ ν≤1 ∧
      k*ν+a≤P-r*g^2 ∧ P-r*g^2+a≤3*(k*ν) ∧ 3*(k*ν)+a≤P-r*g^2+2*j*(x-g^2) then
    let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
    let V := Q/(1024*max (p.n:ℝ) (1/D))
    (⌊Real.log V/(4*(r-1:ℕ)*Real.log (1/a))⌋₊-1)^(r-1)
  else 0

set_option maxHeartbeats 1600000 in
lemma relay_at {p : Params} (P' : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (η : ℝ) (hη : 0<η) (r j i t : ℕ) (hbound : t≤relayCount p r j i) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  by_cases ht0 : t=0
  · exact ⟨P',by simpa only [ht0,Function.iterate_zero_apply,loss_zero] using he⟩
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P' hγ
  let g := p.γ/p.R
  let k₀ := (p.n:ℝ)-r
  let x₀ := g^2+3/(5*k₀)
  let y₀ := g^2+1/(5*k₀)
  let P₀ := j*x₀+((r:ℝ)-j)*y₀
  let ν₀ := g^2+j*x₀^2+((r:ℝ)-j)*y₀^2+g^2*P₀^2/(1-r*g^2)
  let σ := min (1-ν₀) (min (((r:ℝ)+2*j)/(5*k₀)-k₀*ν₀) (min (3*(k₀*ν₀)-((r:ℝ)+2*j)/(5*k₀)) (((r:ℝ)+8*j)/(5*k₀)-3*(k₀*ν₀))))
  let a := min (1/(4*(r:ℝ))) (σ*(1-r*g^2)^2/((r:ℝ)+2*j)^2+i/(64*r))
  let s := 1-((r:ℝ)-1)*a
  let x := g^2+(s-2*j*a+2*(1+a))/(5*k₀)
  let y := g^2+(s-2*j*a)/(5*k₀)
  let P := j*x+((r:ℝ)-j)*y
  let ν := g^2+(j*x^2+((r:ℝ)-j)*y^2+(a+g^2)*P^2/(s-r*g^2))/(1+a)
  let D := min (a/2) (min ((p.n:ℝ)*g^2/4) (min (5*k₀*a/(4*((r:ℝ)+2*j))) (5*(s-r*g^2)*a/(24*P))))
  let U := max (p.n:ℝ) (1/D)
  let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
  let V := Q/(1024*U)
  let M := Real.log V/(4*(r-1:ℕ)*Real.log (1/a))
  let m := ⌊M⌋₊-1
  have hg : 0<g := div_pos hγ hR
  unfold relayCount at hbound
  dsimp only at hbound
  split at hbound
  next h =>
    obtain ⟨hr,hrn,hj1,hjr,hg4,ha,hgap,hcap,hfire,hquiet,hagain⟩ := h
    change 4*g^2≤1 at hg4
    change 0<a at ha
    change r*g^2<s at hgap
    change ν≤1 at hcap
    change k₀*ν+a≤P-r*g^2 at hfire
    change P-r*g^2+a≤3*(k₀*ν) at hquiet
    change 3*(k₀*ν)+a≤P-r*g^2+2*j*(x-g^2) at hagain
    change t≤m^(r-1) at hbound
    let k := (p.n:ℕ)-r
    have hk : 0<k := by dsimp only [k]; omega
    have hn : r+k=(p.n:ℕ) := by dsimp only [k]; omega
    have hkc : k₀=(k:ℝ) := by dsimp only [k,k₀]; rw [Nat.cast_sub hrn.le]
    have hr' : 2≤(r:ℝ) := by exact_mod_cast hr
    have hk' : 1≤k₀ := by rw [hkc]; exact_mod_cast hk
    have hj' : (1:ℝ)≤j := by exact_mod_cast hj1
    have hjr' : (j:ℝ)+1≤r := by exact_mod_cast hjr
    have hnp : 0<(p.n:ℝ) := by exact_mod_cast p.n.pos
    have hrn' : (r:ℝ)≤p.n := by exact_mod_cast hrn.le
    have ha4 : a≤1/(4*(r:ℝ)) := min_le_left ..
    have hra : (r:ℝ)*a≤1/4 := by
      have := (le_div_iff₀ (by positivity : 0<4*(r:ℝ))).mp ha4
      linarith
    have ha8 : a≤1/8 := by nlinarith only [hra,hr',ha]
    have hs34 : 3/4≤s := by dsimp only [s]; nlinarith only [hra,ha]
    have hs1 : s≤1 := by dsimp only [s]; nlinarith only [ha,hr']
    have hgap' : 0<s-r*g^2 := sub_pos.mpr hgap
    have hG : 0<g^2 := by positivity
    have hja : (j:ℝ)*a≤1/4 := by nlinarith only [hra,hjr',ha]
    have hy0 : 0<y := by
      have : 0≤(s-2*j*a)/(5*k₀) := div_nonneg (by linarith) (by positivity)
      dsimp only [y]; linarith
    have hx0 : 0<x := by
      have : 0≤(s-2*j*a+2*(1+a))/(5*k₀) := div_nonneg (by linarith) (by positivity)
      dsimp only [x]; linarith
    have hP0 : 0<P := by
      dsimp only [P]
      nlinarith only [mul_pos (show (0:ℝ)<j by linarith) hx0,mul_nonneg (show (0:ℝ)≤r-j by linarith) hy0.le]
    have hrj : 0<(r:ℝ)+2*j := by linarith
    have hD₁ : 0<5*k₀*a/(4*((r:ℝ)+2*j)) := by positivity
    have hD₂ : 0<5*(s-r*g^2)*a/(24*P) := by positivity
    have hDp : 0<D := lt_min (by positivity) (lt_min (by positivity) (lt_min hD₁ hD₂))
    have hDa : D≤a/2 := min_le_left ..
    have hDn : D≤(p.n:ℝ)*g^2/4 := (min_le_right ..).trans (min_le_left ..)
    have hDk : D≤5*k₀*a/(4*((r:ℝ)+2*j)) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
    have hDP : D≤5*(s-r*g^2)*a/(24*P) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
    have hUn : (p.n:ℝ)≤U := le_max_left ..
    have hUD : 1/D≤U := le_max_right ..
    have hDU : 1≤D*U := by
      have := mul_le_mul_of_nonneg_left hUD hDp.le
      rwa [mul_one_div_cancel hDp.ne'] at this
    have hUp : 0<U := hnp.trans_le hUn
    have hUa : 1/a≤U := (one_div_le_one_div_of_le hDp (by linarith)).trans hUD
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
      (d:=((r-1:ℕ):ℝ)) (by exact_mod_cast (by omega : 0<r-1)) hVp ha (by linarith) hsteps
    let d := (p.n:ℕ)-1
    have hd : d+1=(p.n:ℕ) := by dsimp only [d]; omega
    have hd' : 2≤d := by omega
    have hnG : 1≤(d:ℝ)*(1-2*g^2) := by
      have hdR : (2:ℝ)≤d := by exact_mod_cast hd'
      nlinarith only [hg4,hdR]
    let B := η*p.R^2/(p.n:ℝ)
    have hB : 0<B := by dsimp only [B]; positivity
    have hη' : B*(p.n:ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    have hxk : x=g^2+(s-2*j*a+2*(1+a))/(5*(k:ℝ)) := by rw [← hkc]
    have hyk : y=g^2+(s-2*j*a)/(5*(k:ℝ)) := by rw [← hkc]
    obtain ⟨I,hI⟩ := with_start hk hn hr hg ha (by linarith) (by linarith) rfl hgap' 3 D U
      (hrn'.trans hUn) hUa (by nlinarith only [hDU]) hDp (by linarith) (by linarith)
      (by push_cast; linarith) (by dsimp only [g]; field_simp) hR hε he m hm hQ hacc hfinal hd' hd hnG B hB
      (fun hsize V' hV' hsmall room => by
        have hQp : 0<Q := hQ
        have hV8 : V'*(2048/a)≤1 := by
          have h1 : 2048/a≤Q := by
            have : 2/a≤1/D := by
              rw [div_le_div_iff₀ ha hDp]; linarith
            have e : 2048/a=1024*(2/a) := by ring
            rw [e]; nlinarith only [this,hUD,hsize]
          have h2 := mul_le_mul hsmall h1 (by positivity) (by positivity : (0:ℝ)≤1/Q)
          rwa [one_div_mul_cancel hQp.ne'] at h2
        have hV'a : 2048*V'≤a := by
          have := mul_le_mul_of_nonneg_right hV8 ha.le
          rw [mul_assoc,div_mul_cancel₀ _ ha.ne'] at this
          linarith
        have e1 : 2*D*((r:ℝ)+2*j)/(5*k₀)≤a/2 := by
          rw [div_le_iff₀ (by positivity)]
          have := (le_div_iff₀ (by positivity : 0<4*((r:ℝ)+2*j))).mp hDk
          nlinarith only [this]
        have e0 : 2*D*r/(5*k₀)≤2*D*((r:ℝ)+2*j)/(5*k₀) :=
          div_le_div_of_nonneg_right (by nlinarith only [hDp,hj']) (by positivity)
        have e2 : 12*D*P/(5*(s-r*g^2))≤a/2 := by
          rw [div_le_iff₀ (by positivity)]
          have := (le_div_iff₀ (by positivity : 0<24*P)).mp hDP
          nlinarith only [this]
        rw [hkc] at e0 e1 hfire hquiet hagain
        exact SeparableLogisticLeadStart.relay_starts hjr hj1 hk ha rfl hs34 hgap' hxk hyk rfl rfl hcap
          (by linarith only [hfire,e0,e1,hV'a,hV']) (by linarith only [hquiet,e2,hV'a,hV'])
          (by linarith only [hagain,e1,hV'a,hV']) hDa hB hV'
          (by linarith only [hV'a,hV']) (by simpa using room))
    exact ⟨I,by simpa only [hη'] using hI t hbound⟩
  next _ => omega

end LongTails.Proofs.SeparableLogisticLeadBudget
