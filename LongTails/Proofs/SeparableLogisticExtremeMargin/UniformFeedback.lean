import LongTails.Proofs.SeparableLogisticExtremeMargin.MainBounds
import LongTails.Proofs.SeparableLogisticExtremeMargin.MainStiffness
import LongTails.Proofs.SeparableLogisticExtremeMargin.PostFeedback
import LongTails.Proofs.SeparableLogisticExtremeMargin.ResponseScales

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticIncidence LongTails.Proofs.SeparableLogisticTimerLift
open LongTails.Proofs.SeparableLogisticWarmTransition LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticSecants
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {k : ℕ}

noncomputable def logits (F : Model k) (x : ℕ→Node F) (t : ℕ) (i : Site k) := -⟪w F (x (t+1)),rowVec F i⟫

lemma halves (F : Model k) (x : ℕ→Node F) (t : ℕ) (hn : (∑ i : Site k,F.π i.1)=1)
    (κ : ℝ) (u : Channel (centerSpace F)) :
    jacobian (logits F x t) F.m (centeredRow F hn) F.s κ u=
      (delta F hn (d F x t) u.1,fun b => (1-κ*(∑ i,d F x t i))*u.2 b) := by
  apply Prod.ext
  · let jj := fun i => (d F x t i)*(u.1.1+⟪u.1.2,centeredRow F hn i⟫)
    have h (i) : (F.m i*slope (logits F x t i))*shift u (centeredRow F hn i)= -jj i := by
      change d F x t i* -(u.1.1+⟪u.1.2,centeredRow F hn i⟫)= -_
      dsimp only [jj];ring
    change (u.1.1+F.s*∑ i,(F.m i*slope (logits F x t i))*shift u (centeredRow F hn i),
        u.1.2+∑ i,((F.m i*slope (logits F x t i))*shift u (centeredRow F hn i)) • centeredRow F hn i)=
      u.1-∑ i,jj i • (F.s,centeredRow F hn i)
    simp_rw [h,neg_smul]
    apply Prod.ext
    · simp only [Prod.fst_sub,Prod.fst_sum,Prod.smul_fst,Finset.sum_neg_distrib,smul_eq_mul,←Finset.sum_mul]
      ring
    · simp only [Prod.snd_sub,Prod.snd_sum,Prod.smul_snd,Finset.sum_neg_distrib]
      abel
  · rfl

lemma prepare (F : Model k) (x : ℕ→Node F) {T : ℕ} (hn : (∑ i : Site k,F.π i.1)=1)
    (J : ℕ→(ℝ × centerSpace F)→ₗ[ℝ](ℝ × centerSpace F)) (κ G : ℝ) (hG : 1≤G)
    (hJ : ∀ t<T,∀ v,delta F hn (d F x t) (J t v)=v)
    (hκ : ∀ t<T,3≤κ*(∑ i,d F x t i))
    (hb : ∀ (r : ℕ→ℝ) (e : ℕ→centerSpace F) (B : ℝ),0≤B →
      (∀ t<T,|r t|≤B) → (∀ t<T,‖e t‖≤B) → ∀ j≤T,‖run F J r e j‖≤G*B) :
    ∃ L : (Fin T→Channel (centerSpace F))→ₗ[ℝ](Fin (T+1)→Channel (centerSpace F)),
      (∀ f,L f 0=0) ∧
      (∀ f (t : Fin T),jacobian (logits F x t) F.m (centeredRow F hn) F.s κ (L f t.succ)=L f t.castSucc+weight F.s (f t)) ∧
      ∀ f,‖L f‖≤G*‖f‖ := by
  let D := fun t => κ*∑ i,d F x t i
  let a := fun t => (1-D t)⁻¹
  let L := linearDrive (T:=T) F.s J a
  refine ⟨L,start F.s J a,?_,?_⟩
  · intro f t
    rw [halves]
    let p := L f t.castSucc+weight F.s (f t)
    have hs : L f t.succ=inverse (J t) (a t) p := recurrence ..
    rw [hs]
    apply Prod.ext
    · exact hJ t t.isLt p.1
    · funext b
      change (1-D t)*(a t*p.2 b)=p.2 b
      rw [←mul_assoc,mul_inv_cancel₀ (show 1-D t≠0 by have q := hκ t t.isLt;change 3≤D t at q;linarith),one_mul]
  · intro f
    let u := fun t => path T F.s J a t f
    let q := fun t => peek T t f
    let r := fun t => (q t).1.1
    let e := fun t => (q t).1.2
    have proj (t) : (u t).1=run F J r e t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        change J t ((u t).1+(F.s*r t,e t))=J t (run F J r e t+(F.s*r t,e t))
        rw [ih]
    have hq (t : ℕ) (ht : t<T) : q t=f ⟨t,ht⟩ := by simp [q,peek,ht]
    have pq (t : ℕ) (ht : t<T) : ‖q t‖≤‖f‖ := by rw [hq t ht];apply norm_le_pi_norm
    have prm := hb r e ‖f‖ (norm_nonneg _)
      (fun t ht => (norm_fst_le (q t).1).trans ((norm_fst_le (q t)).trans (pq t ht)))
      (fun t ht => (norm_snd_le (q t).1).trans ((norm_fst_le (q t)).trans (pq t ht)))
    have odd (b : Bool) : ∀ j≤T,|(u j).2 b|≤‖f‖ := by
      apply antisymmetric_drive D (fun j => (u j).2 b) (fun j => (q j).2 b) T (norm_nonneg _) hκ
        (fun t ht => (norm_le_pi_norm (q t).2 b).trans ((norm_snd_le (q t)).trans (pq t ht))) (by simp [u,path])
      intro t ht
      change (1-D t)*(a t*((u t).2 b+(q t).2 b))=_
      rw [←mul_assoc,mul_inv_cancel₀ (show 1-D t≠0 by have q := hκ t ht;change 3≤D t at q;linarith),one_mul]
    have np : 0≤G*‖f‖ := mul_nonneg (by linarith) (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg np).mpr
    intro t
    change ‖u t‖≤_
    apply norm_prod_le_iff.mpr
    constructor
    · rw [proj];exact prm t (by omega)
    · apply (pi_norm_le_iff_of_nonneg np).mpr
      intro b
      exact (odd b t (by omega)).trans (le_mul_of_one_le_left (norm_nonneg _) hG)

end LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticWarmTransition LongTails.Proofs.SeparableLogisticSecants
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {k : ℕ}

lemma forced_room {h : ℝ} (hh : 2^100≤h) :
    4*(1/h^100)≤1 ∧ h^26*(12*Real.exp 1*h*(1/h^100))≤1/2 ∧
      h^26*(1/h^130)≤(1/h^100)/2 := by
  have h1 : 1≤h := by linarith only [hh]
  have ph : 0<h := by linarith only [hh]
  have H4 : 2≤h^4 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=3)) ph.le,hh]
  have H73 : 100≤h^73 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=72)) ph.le,hh]
  have H100 : 4≤h^100 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=99)) ph.le,hh]
  refine ⟨?_,?_,?_⟩
  · rw [mul_one_div,div_le_one (pow_pos ph _)];exact H100
  · field_simp
    have hx : 24*Real.exp 1≤h^73 := by linarith only [Real.exp_one_lt_three,H73]
    linarith only [hx]
  · field_simp
    exact H4

lemma physical {T : ℕ} (F : Model k) (x : ℕ→Node F) (hm : ∀ t<T,Move F (x t) (x (t+1)))
    (hn : (∑ i : Site k,F.π i.1)=1) (hs : F.s≤1/2) {h ρ : ℝ} (hh : 2^100≤h)
    (hk : (2*k+1:ℕ)≤(h:ℝ)) (hπ : ∀ i,1/h≤F.π i) (hb : 1/2^50≤F.b)
    (hw : ∀ i,F.w i≤h) (hM : 1≤F.b^2*F.M^2) (hmi : ∀ i,F.m i≤h)
    (hT : F.s*(T:ℝ)≤h) (hcap : ∀ t<T,(∑ i,d F x t i)≤h) (hρ : ρ^2∈Set.Icc (1/2:ℝ) 1)
    (e : Fin T→Channel (centerSpace F)) (he : ‖e‖≤1/h^130) :
    ∃ u : Fin (T+1)→Channel (centerSpace F),‖u‖≤1/h^100 ∧ u 0=0 ∧
      ∀ t : Fin T,LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear.forward (logits F x t) F.m (centeredRow F hn) F.s ((1/128:ℝ)^2/ρ^2) (u t.succ)=
        u t.castSucc+weight F.s (e t) := by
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
  obtain ⟨h₁,h₂,h₃⟩ := forced_room hh
  exact forced (fun t : Fin T => logits F x t.val) F.m (centeredRow F hn) F.s _ h (h^26) (1/h^100) L L₀ Lr LB
    (by positivity) ph.le (by positivity) h₁ h₂ (fun i => (F.positive i).le)
    (fun i => by rw [centered_length];apply Real.sqrt_le_one.mpr;linarith only [F.hs])
    (by rw [abs_of_nonneg (by positivity),div_le_one (by linarith only [hρ.1])];linarith only [hρ.1])
    (fun t => hcap t t.isLt) e ((mul_le_mul_of_nonneg_left he (pow_nonneg ph.le _)).trans h₃)

end LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticWarmTransition LongTails.Proofs.SeparableLogisticSecants
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {k : ℕ}

lemma physical_feedback {T : ℕ} (F : Model k) (x : ℕ→Node F) (hm : ∀ t<T,Move F (x t) (x (t+1)))
    (hn : (∑ i : Site k,F.π i.1)=1) (hs : F.s≤1/2) {h ρ : ℝ} (hh : 2^100≤h)
    (hk : (2*k+1:ℕ)≤(h:ℝ)) (hπ : ∀ i,1/h≤F.π i) (hb : 1/2^50≤F.b)
    (hw : ∀ i,F.w i≤h) (hM : 1≤F.b^2*F.M^2) (hmi : ∀ i,F.m i≤h)
    (hT : F.s*(T:ℝ)≤h) (hcap : ∀ t<T,(∑ i,d F x t i)≤h) (hρ : ρ^2∈Set.Icc (1/2:ℝ) 1)
    (e : (Fin (T+1)→Channel (centerSpace F))→Fin T→Channel (centerSpace F)) (he : ‖e 0‖≤1/h^130)
    (ed : ∀ u v,‖u‖≤1/h^100 → ‖v‖≤1/h^100 → ‖e u-e v‖≤(1/h^30)*‖u-v‖) :
    ∃ u : Fin (T+1)→Channel (centerSpace F),‖u‖≤1/h^100 ∧ u 0=0 ∧
      ∀ t : Fin T,LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear.forward (logits F x t) F.m (centeredRow F hn) F.s ((1/128:ℝ)^2/ρ^2) (u t.succ)=
        u t.castSucc+weight F.s (e u t) := by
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
  obtain ⟨h₁,h₂,h₃⟩ := forced_room hh
  have H73 : 1000≤h^73 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=72)) ph.le,hh]
  have H4 : 4≤h^4 := by nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ h1 (n:=3)) ph.le,hh]
  have nl : h^26*(12*Real.exp 1*h*(1/h^100))≤1/4 := by
    field_simp
    have hx : 48*Real.exp 1≤h^73 := by linarith only [Real.exp_one_lt_three,H73]
    nlinarith only [hx]
  have el : h^26*(1/h^30)≤1/4 := by field_simp;exact H4
  have cl : h^26*(12*Real.exp 1*h*(1/h^100)+1/h^30)≤1/2 := by linarith only [nl,el]
  exact feedback (fun t : Fin T => logits F x t.val) F.m (centeredRow F hn) F.s _ h (h^26) (1/h^100) L L₀ Lr LB
    (by positivity) ph.le (by positivity) h₁ (1/h^30) cl (fun i => (F.positive i).le)
    (fun i => by rw [centered_length];apply Real.sqrt_le_one.mpr;linarith only [F.hs])
    (by rw [abs_of_nonneg (by positivity),div_le_one (by linarith only [hρ.1])];linarith only [hρ.1])
    (fun t => hcap t t.isLt) e ((mul_le_mul_of_nonneg_left he (pow_nonneg ph.le _)).trans h₃) ed

end LongTails.Proofs.SeparableLogisticExtremeMargin.CoupledResponse
