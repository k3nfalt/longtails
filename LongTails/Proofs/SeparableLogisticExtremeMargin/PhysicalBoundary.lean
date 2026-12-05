import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBoundaryResponse
import LongTails.Proofs.SeparableLogisticExtremeMargin.UniformFeedback

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticWarmTransition LongTails.Proofs.SeparableLogisticSecants
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {k : ℕ}

structure ResponseKernel {T : ℕ} (F : Model k) (x : ℕ→Node F) (hn : (∑ i : Site k,F.π i.1)=1) (h ρ : ℝ) where
  L : (Fin T→Channel (centerSpace F))→ₗ[ℝ](Fin (T+1)→Channel (centerSpace F))
  zero : ∀ f,L f 0=0
  recurrence : ∀ f (t : Fin T),jacobian (logits F x t) F.m (centeredRow F hn) F.s ((1/128:ℝ)^2/ρ^2) (L f t.succ)=L f t.castSucc+weight F.s (f t)
  bound : ∀ f,‖L f‖≤h^26*‖f‖
  stiffness : ∀ t : Fin T,(∑ i,d F x t i)≤h
  ratio : ρ^2∈Set.Icc (1/2:ℝ) 1
  hlarge : 2^100≤h

lemma kernel_exists {T : ℕ} (F : Model k) (x : ℕ→Node F) (hm : ∀ t<T,Move F (x t) (x (t+1)))
    (hn : (∑ i : Site k,F.π i.1)=1) (hs : F.s≤1/2) {h ρ : ℝ} (hh : 2^100≤h)
    (hk : (2*k+1:ℕ)≤(h:ℝ)) (hπ : ∀ i,1/h≤F.π i) (hb : 1/2^50≤F.b)
    (hw : ∀ i,F.w i≤h) (hM : 1≤F.b^2*F.M^2) (hmi : ∀ i,F.m i≤h)
    (hT : F.s*(T:ℝ)≤h) (hcap : ∀ t<T,(∑ i,d F x t i)≤h) (hρ : ρ^2∈Set.Icc (1/2:ℝ) 1)
    : Nonempty (ResponseKernel (T:=T) F x hn h ρ) := by
  have h1 : 1≤h := by linarith only [hh]
  have ph : 0<h := by linarith only [hh]
  have hki : 2*(k:ℝ)+1≤h := by exact_mod_cast hk
  obtain ⟨b,m,hm',hb',hc,K₁,K₂⟩ := LongTails.Proofs.SeparableLogisticExtremeMargin.ResponseScales.choose hh (Nat.cast_nonneg k) hki hb
  have dr (i:Site k) : F.m i/4<drift F.env i*(b:ℝ) := by
    change F.m i/4<(F.b^2*F.M^2/(16*F.w i.1))*(b:ℝ)
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity [F.wp i.1])]
    have bt := mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg b)
    have W := mul_le_mul (hmi i) (hw i.1) (F.wp i.1).le ph.le
    nlinarith only [bt,W,hb',sq_nonneg h]
  have hc' : 4*(8:ℝ)^2*(2*(2*(4*((2*k+1:ℕ):ℝ)/((1/h)^2*F.b/8)))*((b:ℝ)+1))*64 ≤ (m:ℝ) := by exact_mod_cast hc
  obtain ⟨J,hJ,JB⟩ := solution F x hm hn hs (one_div_pos.mpr ph) hπ hm' dr hc' (by linarith only [hh] : 2≤h) hT hcap
  let K := 32*((m*(b+1):ℕ):ℝ)
  have sc : 8*h^2*K ≤ h^26 ∧ 16*h^3*K^2≤h^26 := by
    have p11 : 1≤h^11 := one_le_pow₀ h1
    have p13 : 8≤h^13 := by nlinarith only [hh,mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=12)) ph.le]
    change K≤h^11 at K₂;change 1≤K at K₁
    have a := mul_le_mul_of_nonneg_left K₂ (show 0≤8*h^2 by positivity)
    have b' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [K₁]: 0≤K) K₂ 2) (show 0≤16*h^3 by positivity)
    exact ⟨by nlinarith only [a,mul_le_mul_of_nonneg_right p13 (pow_nonneg ph.le 13)],
      by nlinarith only [b',mul_le_mul_of_nonneg_right hh (pow_nonneg ph.le 25),pow_nonneg ph.le 25]⟩
  have hd : ∀ t<T,3≤((1/128:ℝ)^2/ρ^2)*(∑ i,d F x t i) := fun t ht => transverse F x t (hm t ht) ⟨by linarith only [hρ.1],hρ.2⟩
  obtain ⟨L,L₀,Lr,LB⟩ := prepare F x hn J _ (h^26) (one_le_pow₀ h1) hJ hd (fun r e B hB hr he j hj => by
    obtain ⟨raw,cen⟩ := JB r e B hB hr he j hj
    exact norm_prod_le_iff.mpr ⟨raw.trans (mul_le_mul_of_nonneg_right sc.1 hB),cen.trans (mul_le_mul_of_nonneg_right sc.2 hB)⟩)
  exact ⟨⟨L,L₀,Lr,LB,fun t => hcap t t.isLt,hρ,hh⟩⟩

variable {T : ℕ} {F : Model k} {x : ℕ→Node F} {hn : (∑ i : Site k,F.π i.1)=1} {h ρ : ℝ}
abbrev Path (F : Model k) (N : ℕ) := Fin N→Channel (centerSpace F)

noncomputable def remainder (_M : ResponseKernel (T:=T) F x hn h ρ) (u : Path F (T+1)) (t : Fin T) :=
  response (logits F x t) F.m (centeredRow F hn) (-((1/128:ℝ)^2/ρ^2)) (u t.succ)

noncomputable def regenerate (M : ResponseKernel (T:=T) F x hn h ρ) (e : Path F T) (u : Path F (T+1)) := M.L (e-remainder M u)

lemma remainder_lipschitz (M : ResponseKernel (T:=T) F x hn h ρ) (u v : Path F (T+1)) (hu : ‖u‖≤1/h^100) (hv : ‖v‖≤1/h^100) :
    ‖remainder M u-remainder M v‖≤(12*Real.exp 1*h*(1/h^100))*‖u-v‖ := by
  have ph : 0<h := by linarith only [M.hlarge]
  have hn' : ∀ i,‖centeredRow F hn i‖≤1 := fun i => by rw [centered_length];apply Real.sqrt_le_one.mpr;linarith only [F.hs]
  have hκ : |-((1/128:ℝ)^2/ρ^2)|≤1 := by rw [abs_neg,abs_of_nonneg (by positivity),div_le_one (by linarith only [M.ratio.1])];linarith only [M.ratio.1]
  have r := (forced_room M.hlarge).1
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro t
  have H := channel_bound (logits F x t) F.m (centeredRow F hn) (-((1/128:ℝ)^2/ρ^2)) (u t.succ) (v t.succ) r
    ((norm_le_pi_norm u _).trans hu) ((norm_le_pi_norm v _).trans hv) (fun i => (F.positive i).le) hn' hκ (M.stiffness t)
  have ht := norm_le_pi_norm (u-v) t.succ
  change ‖u t.succ-v t.succ‖≤‖u-v‖ at ht
  change ‖remainder M u t-remainder M v t‖≤_
  exact H.trans (by nlinarith only [mul_le_mul_of_nonneg_left ht (show 0≤12*Real.exp 1*h*(1/h^100) by positivity)])

lemma regenerate_lip (M : ResponseKernel (T:=T) F x hn h ρ) (u v : Path F (T+1)) (e e' : Path F T) {K : ℝ}
    (hu : ‖u‖≤1/h^100) (hv : ‖v‖≤1/h^100) (dist : ‖u-v‖≤K) (force : ‖e-e'‖≤K/h^110) :
    ‖regenerate M e u-regenerate M e' v‖≤K/h^70 := by
  have hp : 0<h := by linarith only [M.hlarge]
  have h1 : 1≤h := by linarith only [M.hlarge]
  have K0 := (norm_nonneg _).trans dist
  have r := (remainder_lipschitz M u v hu hv).trans (mul_le_mul_of_nonneg_left dist (by positivity))
  rw [regenerate,regenerate,←map_sub,show e-remainder M u-(e'-remainder M v)=(e-e')-(remainder M u-remainder M v) by abel]
  apply (M.bound _).trans
  apply (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add force r)) (pow_nonneg hp.le _)).trans
  have h3 : 40≤h^3 := by have e := pow_le_pow_right₀ h1 (show 1≤3 by norm_num);rw [pow_one] at e;linarith only [e,M.hlarge]
  have p14 := one_le_pow₀ h1 (n:=14)
  have big : 1+12*Real.exp 1*h^11≤h^14 := by
    have h11 := one_le_pow₀ h1 (n:=11)
    nlinarith only [mul_le_mul_of_nonneg_right h3 (pow_nonneg hp.le 11),mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (pow_nonneg hp.le 11),h11]
  rw [show h^110=h^70*h^26*h^14 by ring,show h^100=h^70*h^26*h^4 by ring]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right big K0]

lemma regen_zero (M : ResponseKernel (T:=T) F x hn h ρ) : regenerate M 0 0=0 := by
  have R : remainder M 0=0 := by funext t;exact response_zero ..
  simp [regenerate,R]

lemma regen_cap (M : ResponseKernel (T:=T) F x hn h ρ) (u : Path F (T+1)) (e : Path F T)
    (hu : ‖u‖≤1/h^100) (he : ‖e‖≤1/h^130) : ‖regenerate M e u‖≤1/h^100 := by
  have hp : 0<h := by linarith only [M.hlarge]
  have h1 : 1≤h := by linarith only [M.hlarge]
  have h100 := pow_pos hp 100
  have z := (regen_zero M)
  have gap := regenerate_lip M u 0 e e hu (by simp;positivity) (K:=‖u‖) (by simp) (by simp;positivity)
  have r0 : remainder M 0=0 := by funext t;exact response_zero ..
  have base : regenerate M e 0=M.L e := by simp [regenerate,r0]
  rw [base] at gap
  have H := norm_add_le (regenerate M e u-M.L e) (M.L e);rw [sub_add_cancel] at H
  have e0 := (M.bound e).trans (mul_le_mul_of_nonneg_left he (pow_nonneg hp.le _))
  have u0 := div_le_div_of_nonneg_right hu (pow_nonneg hp.le 70)
  have E : h^26*(1/h^130)≤1/(2*h^100) := by
    rw [show h^130=h^26*h^100*h^4 by ring];field_simp
    have p := pow_le_pow_right₀ h1 (show 1≤4 by norm_num)
    rw [pow_one] at p;linarith only [p,M.hlarge]
  have U : (1/h^100)/h^70≤1/(2*h^100) := by
    field_simp
    have p := pow_le_pow_right₀ h1 (show 1≤70 by norm_num)
    rw [pow_one] at p;linarith only [p,M.hlarge]
  calc _ ≤ 1/(2*h^100)+1/(2*h^100) := by linarith only [H,e0,E,gap,u0,U]
       _ = _ := by ring

lemma regen_exact (M : ResponseKernel (T:=T) F x hn h ρ) (u : Path F (T+1)) (e : Path F T)
    (fixed : u=regenerate M e u) :
    u 0=0 ∧ ∀ t : Fin T,LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear.forward (logits F x t) F.m (centeredRow F hn) F.s ((1/128:ℝ)^2/ρ^2) (u t.succ)=u t.castSucc+weight F.s (e t) := by
  have hi : u=M.L (e-remainder M u) := fixed
  refine ⟨hi ▸ M.zero _,fun t => ?_⟩
  have q := M.recurrence (e-remainder M u) t
  rw [←hi] at q
  rw [exact_step,q]
  change u t.castSucc+weight F.s (e t-remainder M u t)+weight F.s (remainder M u t)=_
  rw [weight_sub];abel

end LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
