import LongTails.Proofs.SeparableLogisticRingModerate
import LongTails.Proofs.SeparableLogisticStaircaseBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticRingFiring
open LongTails.Proofs.SeparableLogisticRingPath (linked above)
open LongTails.Proofs.SeparableLogisticRingHelper (off_sum)
open LongTails.Proofs.SeparableLogisticRingFrame
open LongTails.Proofs.SeparableLogisticHelper (make)
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticRingModerate
open LongTails.Proofs.SeparableLogisticCopiedModerate (slow_small slow_large)
open LongTails.Proofs.SeparableLogisticStaircaseScale
open LongTails.Proofs.SeparableLogisticStaircaseBudget (miss_of_scores misses)

namespace LongTails.Proofs.SeparableLogisticRingBudget

set_option maxHeartbeats 1600000 in
lemma hot_list {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN1 : 1 ≤ N)
    (i : Fin r) (l : List (Fin r))
    {G : Fin r → Fin r → ℝ} {f σ g D Q : ℝ} (hC : Linked G f σ)
    (hab : above G (16/Q) l (fun j => if j=i then D/2 else 0)) (hg : 0 < g)
    (hframe : (r : ℝ)*g^2 ≤ 1-σ)
    (hhelp : ∀ (u : Point p) (v : Fin r → Point p) (w : Fin r → ℝ), ‖u‖=1 → (∀ i, ⟪u,v i⟫=0) →
      (∀ j i, ⟪v j,v i⟫=G j i-g^2) → (∀ i, 0 ≤ w i) → (∑ i, |w i|) ≤ D →
      ∃ t d : Fin r → ℝ, (∀ i, 0 ≤ t i) ∧ ‖make u v t g‖ ≤ 1 ∧
        (∀ i, |(N : ℝ)*⟪make u v t g,g • u+v i⟫| ≤ 1) ∧
        (∀ i, ⟪(1/2 : ℝ) • ((∑ j : Fin r, (g • u+v j))+(N : ℝ) • make u v t g),g • u+v i⟫=w i) ∧
        1/Q^2+6*D ≤
          ⟪(1/2 : ℝ) • ((∑ j : Fin r, (g • u+v j))+(N : ℝ) • make u v t g),make u v t g⟫ ∧
        (∀ i, |d i| ≤ 2/(N : ℝ)) ∧
        ∀ i, ⟪make u v t g-∑ j, d j • (g • u+v j),g • u+v i⟫=0)
    (hD' : D ≤ 1/64) (hDpos : 0 < D) (hγ : p.R*g=p.γ) (hR : 0 < p.R)
    (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hQ : 1024 ≤ Q) (hrQ : (r : ℝ)+2 ≤ Q) (haQ : 4 ≤ f*Q) (hdQ : 4 ≤ D*Q)
    (hTQ : (l.length : ℝ)+4 ≤ Q) (hacc : (p.n : ℝ)*p.ε*Q^12 < 1)
    (B : ℝ) (hlarge : Q^8 ≤ B) :
    ∃ I : Instance p, ∀ j ≤ l.length,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  have hq : 0 < Q := by linarith
  have hq1 : 1 ≤ Q := by linarith
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hlarge
  let T := l.length
  let w := (p.n : ℝ)*p.ε
  have hw : 0 < w := by dsimp only [w]; positivity
  change (T : ℝ)+4 ≤ Q at hTQ
  change w*Q^12 < 1 at hacc
  have weaken {z : ℝ} (hz : z ≤ Q^12) : w*z < 1 := (mul_le_mul_of_nonneg_left hz hw.le).trans_lt hacc
  let δ := 8/Q
  let V := 1/Q^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one hq]; linarith
  have hprod : δ*Q=8 := div_mul_cancel₀ 8 hq.ne'
  have hV : 0 < V := by dsimp [V]; positivity
  have hVprod : V*Q^2=1 := div_mul_cancel₀ _ (sq_pos_of_pos hq).ne'
  have hvq : V ≤ 1/Q := by dsimp only [V]; apply one_div_le_one_div_of_le hq; nlinarith
  have hQinv : 1/Q ≤ 1/1024 := one_div_le_one_div_of_le (by norm_num) hQ
  have hv₂ : V ≤ f*δ/4 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hq)).mp
    nlinarith only [hVprod,congrArg (fun z : ℝ => f*Q*z) hprod,haQ]
  have hvD : V ≤ D/2 := by
    apply hvq.trans
    rw [div_le_iff₀ hq]; linarith
  have hvδ : V ≤ δ/2 := by apply hvq.trans; dsimp only [δ]; rw [div_div]; field_simp; linarith
  have hv4 : V ≤ 1/4 := hvq.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hlog : Real.log (2/δ) ≤ Q := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 2/δ by positivity)
    have hh := (div_le_iff₀ hδ).mpr (show 2 ≤ Q*δ by linarith)
    linarith
  have hbscale : 4*Q*((T : ℝ)+4)^2 ≤ B*V^2 := by
    apply (mul_le_mul_iff_left₀ (show 0 < Q^4 by positivity)).mp
    have heq : V^2*Q^4=1 := by calc
      _ = (V*Q^2)^2 := by ring
      _ = _ := by rw [hVprod]; norm_num
    rw [mul_assoc B,heq,mul_one]
    calc
      _ ≤ 4*Q*Q^2*Q^4 := by gcongr
      _ ≤ Q^8 := by nlinarith only [mul_le_mul_of_nonneg_right (show 4 ≤ Q by linarith) (show 0 ≤ Q^7 by positivity)]
      _ ≤ B := hlarge
  have hlen : max (T : ℝ) 1*(2*Real.log (2/δ)/B) ≤ V := by
    rw [← mul_div_assoc,div_le_iff₀ hB]
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hq)).mp
    rw [show V*B*Q^2=B by linear_combination B*hVprod]
    have hmax : max (T : ℝ) 1 ≤ Q := max_le (by linarith) hq1
    calc
      _ ≤ Q*(2*Q)*Q^2 := by
        gcongr
        exact mul_nonneg (by norm_num) (Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith)))
      _ ≤ Q^8 := by
        have hpow := pow_le_pow_right₀ hq1 (show 5 ≤ 8 by decide)
        nlinarith only [hpow,mul_le_mul_of_nonneg_right (show 2 ≤ Q by linarith) (show 0 ≤ Q^4 by positivity)]
      _ ≤ B := hlarge
  have hlog0 := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith) : 1 ≤ 2/δ)
  have hpos : 0 ≤ 2*Real.log (2/δ)/B := by positivity
  have htime := (mul_le_mul_of_nonneg_right (le_max_left (T : ℝ) 1) hpos).trans hlen
  have hfirst := (mul_le_mul_of_nonneg_right (le_max_right (T : ℝ) 1) hpos).trans hlen
  have hwδ : w < δ/4 := by
    have h := weaken (show Q ≤ Q^12 by
      simpa using pow_le_pow_right₀ hq1 (show 1 ≤ 12 by norm_num))
    dsimp only [δ]; rw [div_div,lt_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨I,hI⟩ := SeparableLogisticRingWitness.horizon_of hn hr hN1 i l
    hC (by rw [show 2*δ=16/Q by dsimp only [δ]; ring]; exact hab) hg hframe hhelp hD' hDpos
    hγ hR ((one_le_pow₀ hq1).trans hlarge) hδ hδ' hwδ h0 hrQ
    hprod.ge hdQ hV hv₂ hbscale
    (htime.trans (le_min hvD (le_min hv₂ (le_min (by linarith) hv4))))
    (by rw [show Real.log (2/δ)/B=(2*Real.log (2/δ)/B)/2 by ring]; linarith [hvδ,hfirst])
  exact ⟨I,hI⟩

set_option maxHeartbeats 1600000 in
lemma combined_mod {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN1 : 1 ≤ N)
    (T : ℕ) {G : Fin r → Fin r → ℝ} {f σ s g Q U : ℝ} (hC : Coupled G f σ) (hg : 0 < g)
    (hs : 0 < s) (he : s=1-σ) (hρ : 0 < s-(r : ℝ)*g^2)
    (hfit0 : g^2+(r : ℝ)*(g^2+s/(N : ℝ))^2/(s-(r : ℝ)*g^2) ≤ 1)
    (M : ℕ) (hM4 : 4 ≤ M) (hM : 4 ≤ (M : ℝ)*((N : ℝ)*g^2)) (hMs : 2 ≤ (M : ℝ)*s)
    (hMr : 2*((N : ℝ)+r) ≤ (M : ℝ)*((N : ℝ)*g^2)*N)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hQ : 1024 ≤ Q) (hTQ : (T : ℝ)+4 ≤ Q) (hU : 1024 ≤ U)
    (hUT : 1+11*(M : ℝ)*Real.log U*(1+3*(T : ℝ)) ≤ U^11)
    (hacc : (p.n : ℝ)*p.ε*Q^12 < 1) (hacc2 : (p.n : ℝ)*p.ε*(U^(25*M)*Q) < 1)
    (B : ℝ) (hB : 0 < B)
    (hhot : Q^8 ≤ B → ∃ I : Instance p, ∀ j ≤ T,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0)) :
    ∃ I : Instance p, ∀ j ≤ T,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let w := (p.n : ℝ)*p.ε
  have hw : 0 < w := by dsimp only [w]; positivity
  have hq : 0 < Q := by linarith
  have hq1 : 1 ≤ Q := by linarith
  change w*Q^12 < 1 at hacc
  change w*(U^(25*M)*Q) < 1 at hacc2
  have hM4' : (4:ℝ) ≤ M := by exact_mod_cast hM4
  have weaken {z : ℝ} (hz : z ≤ Q^12) : w*z < 1 := (mul_le_mul_of_nonneg_left hz hw.le).trans_lt hacc
  have weaken2 {z : ℝ} (hz : z ≤ U^(25*M)*Q) : w*z < 1 :=
    (mul_le_mul_of_nonneg_left hz hw.le).trans_lt hacc2
  have hu : 0 < U := by linarith only [hU]
  have hu1 : 1 ≤ U := by linarith only [hU]
  have hlogU1 : 1 ≤ 11*Real.log U := by
    have h2 := Real.one_sub_inv_le_log_of_pos hu
    have h3 : U⁻¹ ≤ 1/2 := by
      rw [inv_le_comm₀ hu (by norm_num)]; linarith only [hU]
    linarith only [h2,h3]
  have hs1 : s ≤ 1 := by
    have hσ0 : 0 ≤ σ := by
      rw [← off_sum hC (⟨0,by omega⟩ : Fin r)]
      exact Finset.sum_nonneg fun k _ => abs_nonneg _
    linarith
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  have hTQ' : (T : ℝ) ≤ Q := by linarith
  by_cases hlarge : Q^8 ≤ B
  · exact hhot hlarge
  · have hBQ : B ≤ Q^8 := le_of_not_ge hlarge
    have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
    have hlogQle : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
    have hlogU : 0 < Real.log U := Real.log_pos (by linarith only [hU])
    have hlogUle : Real.log U ≤ U := (Real.log_le_sub_one_of_pos hu).trans (by linarith only)
    by_cases hsmall : B ≤ 11*M*Real.log U
    · obtain ⟨I,x,k,c₁,c₂,hx0,_,_,_,_,hx,_,hloss⟩ := symmetric (θ := 0) (B := B) hn hr hN1 hC hg
        hs he hρ hfit0 le_rfl (by linarith) (by positivity) hγ hR
      have hstep (t : ℕ) : x (t+1) ≤ x t+s*Real.sigmoid (-(B*x t)) := by
        rw [hx t]
        nlinarith [mul_nonneg (show 0 ≤ s-2*0 by linarith) (Real.sigmoid_nonneg (-(B*k t)))]
      have hup := slow_small hB hs1 x (by rw [hx0]; norm_num) hstep
      have hexpB : Real.exp B ≤ U^(11*M) := by
        calc
          _ ≤ Real.exp (((11*M : ℕ) : ℝ)*Real.log U) := Real.exp_le_exp.mpr (by push_cast; exact hsmall)
          _ = U^(11*M) := by rw [Real.exp_nat_mul,Real.exp_log hu]
      have hMQ : (M : ℝ) ≤ U^M := by
        have h2 : (M : ℝ) ≤ (2:ℝ)^M := by exact_mod_cast Nat.lt_two_pow_self.le
        exact h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [hU]) M)
      have hBM : B ≤ 11*U^M*U := by
        have h1 : 11*(M : ℝ)*Real.log U ≤ 11*U^M*U :=
          mul_le_mul (by linarith only [hMQ]) hlogUle hlogU.le (by positivity)
        linarith only [h1,hsmall]
      let E := 1+B*Real.exp B+3*B*T
      refine ⟨I,fun j hj => miss_of_scores (E := E) I x T hε h0 hloss (fun t ht => ?_)
        (weaken2 ?_) j hj⟩
      · have htT : (t : ℝ) ≤ T := by exact_mod_cast ht.le
        exact (hup t).trans (by dsimp only [E]; nlinarith [mul_le_mul_of_nonneg_left htT hB.le])
      · dsimp only [E]
        obtain ⟨P,hP⟩ : ∃ P : ℝ, P = U^(12*M+1) := ⟨_,rfl⟩
        have hP0 : 0 ≤ P := by rw [hP]; positivity
        have hP1 : (1:ℝ) ≤ P := by rw [hP]; exact one_le_pow₀ hu1
        have h45 : B*Real.exp B ≤ 11*P := by
          calc
            _ ≤ (11*U^M*U)*U^(11*M) := mul_le_mul hBM hexpB (Real.exp_pos _).le (by positivity)
            _ = _ := by rw [hP]; ring
        have hUM : 11*U^M*U ≤ P := by
          calc
            _ ≤ U*U^M*U := by
              apply mul_le_mul_of_nonneg_right _ hu.le
              exact mul_le_mul_of_nonneg_right (by linarith only [hU]) (by positivity)
            _ = U^(M+2) := by ring
            _ ≤ U^(12*M+1) := pow_le_pow_right₀ hu1 (by omega)
            _ = P := hP.symm
        have hBT : B*T ≤ P*Q := mul_le_mul (hBM.trans hUM) hTQ' hT0 hP0
        have hPQ : P ≤ P*Q := le_mul_of_one_le_right hP0 hq1
        have hfinal : 16*(P*Q) ≤ U^(25*M)*Q := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ hq.le
          calc
            _ ≤ U*P := mul_le_mul_of_nonneg_right (by linarith only [hU]) hP0
            _ = U^(12*M+2) := by rw [hP]; ring
            _ ≤ _ := pow_le_pow_right₀ hu1 (by omega)
        linarith only [hP1,h45,hBT,hPQ,hfinal]
    · have hBbig : 11*M*Real.log U < B := not_le.mp hsmall
      let Λ := Real.log (1+B+3*B*T)
      have harg : 1+B+3*B*T ≤ Q^11 := by
        have hBT : B*T ≤ Q^8*Q := mul_le_mul hBQ hTQ' hT0 (by positivity)
        have hp8 : Q^8 ≤ Q^9 := pow_le_pow_right₀ hq1 (by decide)
        have hp0 : (1:ℝ) ≤ Q^9 := one_le_pow₀ hq1
        have h5 : 5*Q^9 ≤ Q^11 := by
          have hsq : (5:ℝ) ≤ Q^2 := by nlinarith
          calc
            _ ≤ Q^2*Q^9 := mul_le_mul_of_nonneg_right hsq (by positivity)
            _ = _ := by ring
        nlinarith
      have hΛ : Λ ≤ 11*Real.log Q := by
        have h := Real.log_le_log (by positivity : 0 < 1+B+3*B*(T : ℝ)) harg
        rw [Real.log_pow] at h
        simpa [Λ] using h
      have hΛ0 : 0 ≤ Λ := Real.log_nonneg (by nlinarith [mul_nonneg hB.le hT0])
      have hMΛ : (M : ℝ)*Λ ≤ B := by
        obtain ⟨B₁,hB₁⟩ : ∃ B₁ : ℝ, B₁ = 11*M*Real.log U := ⟨_,rfl⟩
        have hMp : (0:ℝ) < M := by linarith only [hM4']
        have hB₁M : (M : ℝ) ≤ B₁ := by
          rw [hB₁]; nlinarith only [hlogU1,hMp]
        have hB₁0 : 0 < B₁ := hMp.trans_le hB₁M
        have hB₁B : B₁ ≤ B := by rw [hB₁]; exact hBbig.le
        have hc0 : (0:ℝ) ≤ 1+3*(T : ℝ) := by linarith only [hT0]
        have hx1 : 0 < 1+B₁*(1+3*(T : ℝ)) := by positivity
        have hratio : 1+B+3*B*(T : ℝ) ≤ (1+B₁*(1+3*(T : ℝ)))*(B/B₁) := by
          have e : (1+B₁*(1+3*(T : ℝ)))*(B/B₁) = B/B₁+B*(1+3*(T : ℝ)) := by field_simp
          have h1 : 1 ≤ B/B₁ := (one_le_div hB₁0).mpr hB₁B
          rw [e]; linarith only [h1]
        have hl1 : Λ ≤ Real.log (1+B₁*(1+3*(T : ℝ)))+Real.log (B/B₁) := by
          have h := Real.log_le_log (by positivity : 0 < 1+B+3*B*(T : ℝ)) hratio
          rwa [Real.log_mul hx1.ne' (div_pos hB hB₁0).ne'] at h
        have hl2 : Real.log (1+B₁*(1+3*(T : ℝ))) ≤ 11*Real.log U := by
          have h' : 1+B₁*(1+3*(T : ℝ)) ≤ U^11 := by rw [hB₁]; exact hUT
          have h := Real.log_le_log hx1 h'
          rwa [Real.log_pow] at h
        have hl3 : Real.log (B/B₁) ≤ B/B₁-1 := Real.log_le_sub_one_of_pos (by positivity)
        have hl4 : (M : ℝ)*(B/B₁-1) ≤ B-B₁ := by
          have e : B-B₁ = B₁*(B/B₁-1) := by field_simp
          rw [e]
          exact mul_le_mul_of_nonneg_right hB₁M (by linarith only [(one_le_div hB₁0).mpr hB₁B])
        have h5 := mul_le_mul_of_nonneg_left (hl1.trans (add_le_add hl2 hl3)) hMp.le
        have e2 : (M : ℝ)*(11*Real.log U) = B₁ := by rw [hB₁]; ring
        nlinarith only [h5,hl4,e2]
      have hΛB : 4*Λ ≤ B := by
        have := mul_le_mul_of_nonneg_right hM4' hΛ0
        linarith
      have hlogB : Real.log (1+B) ≤ Λ :=
        Real.log_le_log (by linarith) (by nlinarith [mul_nonneg hB.le hT0])
      let θ := Real.log (1+B)/B
      have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg (by linarith)) hB.le
      have hθ' : 2*θ ≤ s := by
        have : θ ≤ s/2 := by
          dsimp only [θ]; rw [div_le_iff₀ hB]
          nlinarith only [mul_le_mul_of_nonneg_left hMΛ hs.le,
            mul_le_mul_of_nonneg_right hMs hΛ0, hlogB]
        linarith only [this]
      have hNg0 : 0 ≤ (N : ℝ)*g^2 := by positivity
      have h3 : 4*Λ ≤ (N : ℝ)*g^2*B := by
        have h4 := mul_le_mul_of_nonneg_right hM hΛ0
        have h5 := mul_le_mul_of_nonneg_left hMΛ hNg0
        linarith
      have hθN : θ ≤ (N : ℝ)*g^2 := by
        dsimp only [θ]; rw [div_le_iff₀ hB]; linarith
      obtain ⟨I,x,k,c₁,c₂,hx0,hk0,hc1,hc1s,hC,hx,hk,hloss⟩ := symmetric (θ := θ) (B := B) hn hr hN1
        hC hg hs he hρ hfit0 hθ hθ' hθN hγ hR
      have hroom : (s+c₁)*Λ ≤ s*(B*k 0) := by
        have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hsΛ : 0 ≤ s*Λ := mul_nonneg hs.le hΛ0
        have h1 : (N : ℝ)*((s+c₁)*Λ) ≤ s*((N : ℝ)+r)*Λ := by
          nlinarith only [mul_le_mul_of_nonneg_right hc1s hΛ0]
        have h2 : s*Λ*(2*((N : ℝ)+r)) ≤ s*Λ*((M : ℝ)*((N : ℝ)*g^2)*N) :=
          mul_le_mul_of_nonneg_left hMr hsΛ
        have h3 : s*((N : ℝ)*g^2*N)*((M : ℝ)*Λ) ≤ s*((N : ℝ)*g^2*N)*B :=
          mul_le_mul_of_nonneg_left hMΛ (by positivity)
        have h4 : (N : ℝ)*(s*(B*((N : ℝ)*g^2/2))) ≤ (N : ℝ)*(s*(B*k 0)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hk0 hB.le) hs.le) hNpos.le
        have h5 : (N : ℝ)*((s+c₁)*Λ) ≤ (N : ℝ)*(s*(B*k 0)) := by
          nlinarith only [h1,h2,h3,h4]
        exact le_of_mul_le_mul_left h5 hNpos
      have hup := slow_large T hB hs hs1 (by linarith : 0 ≤ s-2*θ) (by linarith) hc1 hC x k
        hx0 hx hk hroom
      let E := 1+B+3*B*T
      refine ⟨I,fun j hj => miss_of_scores (E := E) I x T hε h0 hloss (fun t ht => ?_)
        (weaken ?_) j hj⟩
      · have htT : (t : ℝ) ≤ T := by exact_mod_cast ht.le
        exact (hup t ht.le).2.trans (by
          dsimp only [E]; nlinarith [mul_le_mul_of_nonneg_left htT hB.le])
      · dsimp only [E]
        have hp11 : (1:ℝ) ≤ Q^11 := one_le_pow₀ hq1
        have hfinal : 2*Q^11 ≤ Q^12 := by
          calc
            _ ≤ Q*Q^11 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = Q^12 := by ring
        linarith only [harg,hp11,hfinal]

lemma combined_list {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN1 : 1 ≤ N)
    (i : Fin r) (l : List (Fin r))
    {G : Fin r → Fin r → ℝ} {f σ s g D Q U : ℝ} (hC : Coupled G f σ)
    (hab : above G (16/Q) l (fun j => if j=i then D/2 else 0)) (hg : 0 < g)
    (hs : 0 < s) (he : s=1-σ) (hρ : 0 < s-(r : ℝ)*g^2)
    (hfit : g^2+(r : ℝ)*(g^2+(s+2*D)/(N : ℝ))^2/(s-(r : ℝ)*g^2)+16*D^2/s ≤ 1)
    (hfit0 : g^2+(r : ℝ)*(g^2+s/(N : ℝ))^2/(s-(r : ℝ)*g^2) ≤ 1)
    (hDg : 8*D < g^2) (hDs : D ≤ s/8) (hD' : D ≤ 1/64) (hDpos : 0 < D)
    (M : ℕ) (hM4 : 4 ≤ M) (hM : 4 ≤ (M : ℝ)*((N : ℝ)*g^2)) (hMs : 2 ≤ (M : ℝ)*s)
    (hMr : 2*((N : ℝ)+r) ≤ (M : ℝ)*((N : ℝ)*g^2)*N)
    (hV1 : 1/Q^2+6*D ≤ (N : ℝ)*g^2/2) (hγ : p.R*g=p.γ) (hR : 0 < p.R)
    (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hQ : 1024 ≤ Q) (hrQ : (r : ℝ)+2 ≤ Q) (haQ : 4 ≤ f*Q) (hdQ : 4 ≤ D*Q)
    (hTQ : (l.length : ℝ)+4 ≤ Q)
    (hU : 1024 ≤ U)
    (hUT : 1+11*(M : ℝ)*Real.log U*(1+3*(l.length : ℝ)) ≤ U^11)
    (hacc : (p.n : ℝ)*p.ε*Q^12 < 1) (hacc2 : (p.n : ℝ)*p.ε*(U^(25*M)*Q) < 1)
    (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ l.length,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) :=
  combined_mod hn hr hN1 l.length hC hg hs he hρ hfit0 M hM4 hM hMs hMr hγ hR hε h0 hQ hTQ hU hUT
    hacc hacc2 B hB fun hlarge => hot_list hn hr hN1 i l hC.linked hab hg (by linarith)
      (SeparableLogisticRingWitness.uniform_help hr hN1 hC he hρ hfit hDg hDs hV1) hD' hDpos
      hγ hR hε h0 hQ hrQ haQ hdQ hTQ hacc B hlarge

set_option maxHeartbeats 400000 in
lemma combined {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN1 : 1 ≤ N)
    (i : Fin r) (tail : List (Fin r)) (hnod : (i :: tail).Nodup) (m : ℕ) (hm : 0 < m)
    {G : Fin r → Fin r → ℝ} {f σ s a g D Q U : ℝ} (hC : Coupled G f σ)
    (hlink : linked G a (i :: tail)) (hg : 0 < g) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : 0 < s) (he : s=1-σ) (hρ : 0 < s-(r : ℝ)*g^2)
    (hfit : g^2+(r : ℝ)*(g^2+(s+2*D)/(N : ℝ))^2/(s-(r : ℝ)*g^2)+16*D^2/s ≤ 1)
    (hfit0 : g^2+(r : ℝ)*(g^2+s/(N : ℝ))^2/(s-(r : ℝ)*g^2) ≤ 1)
    (hDg : 8*D < g^2) (hDs : D ≤ s/8) (hD' : D ≤ 1/64) (hDpos : 0 < D)
    (M : ℕ) (hM4 : 4 ≤ M) (hM : 4 ≤ (M : ℝ)*((N : ℝ)*g^2)) (hMs : 2 ≤ (M : ℝ)*s)
    (hMr : 2*((N : ℝ)+r) ≤ (M : ℝ)*((N : ℝ)*g^2)*N)
    (hV1 : 1/Q^2+6*D ≤ (N : ℝ)*g^2/2) (hγ : p.R*g=p.γ) (hR : 0 < p.R)
    (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hQ : 1024 ≤ Q) (hrQ : (r : ℝ)+2 ≤ Q) (haQ : 4 ≤ f*Q) (hdQ : 4 ≤ D*Q)
    (hfire : 32 ≤ a^((2*m+1)*tail.length)*D*Q)
    (hTQ : ((schedule m i tail).length : ℝ)+4 ≤ Q)
    (hU : 1024 ≤ U)
    (hUT : 1+11*(M : ℝ)*Real.log U*(1+3*((schedule m i tail).length : ℝ)) ≤ U^11)
    (hacc : (p.n : ℝ)*p.ε*Q^12 < 1) (hacc2 : (p.n : ℝ)*p.ε*(U^(25*M)*Q) < 1)
    (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ m^tail.length,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let z := fun j : Fin r => if j=i then D/2 else 0
  have hzp (j : Fin r) : 0 ≤ z j := by dsimp [z]; split <;> positivity
  have hq : 0 < Q := by linarith only [hQ]
  have hl : 16/Q ≤ a^((2*m+1)*tail.length)*z i := by
    rw [div_le_iff₀ hq]
    simp only [z,ite_true]
    linarith only [hfire]
  have hab := SeparableLogisticRingPath.above_mono G hl _ _
    (SeparableLogisticRingPath.schedule_above hC.linked ha.le ha' m hm i tail hnod hlink z hzp)
  obtain ⟨I,hI⟩ := combined_list hn hr hN1 i (schedule m i tail) hC hab hg hs he hρ hfit hfit0
    hDg hDs hD' hDpos M hM4 hM hMs hMr hV1 hγ hR hε h0 hQ hrQ haQ hdQ hTQ hU hUT hacc hacc2 B hB
  exact ⟨I,fun j hj => hI j (hj.trans (schedule_length m i tail))⟩

lemma geometry {R q G N x s D : ℝ} (hR : 2 ≤ R) (hN2 : 2 ≤ N) (hRN : 2*R ≤ N^2) (hq : 0 < q)
    (hG0 : 0 < G) (hG : G*(R+(N+R)^2/(N^2-R)+q) ≤ 1) (hx0 : 0 ≤ x) (hx : x ≤ q*G/4)
    (hs : s=1-x) (hD0 : 0 < D) (hD : D ≤ q*G/64) (hD' : D ≤ 1/64) :
    0 < s-R*G ∧ G+R*(G+(s+2*D)/N)^2/(s-R*G)+24*D^2 ≤ 1 ∧
      G+R*(G+s/N)^2/(s-R*G) ≤ 1 ∧ G*(R+1) ≤ 1 ∧ q*G ≤ 1 := by
  have hRp : 0 < R := by linarith
  have hNp : 0 < N := by linarith
  have hNN : 2*N ≤ N^2 := by nlinarith only [hN2]
  have hM : N^2/2 ≤ N^2-R := by linarith only [hRN]
  have hMp : 0 < N^2-R := by nlinarith only [hM,hNp]
  set T := (N+R)^2/(N^2-R) with hTdef
  have hT : T*(N^2-R) = (N+R)^2 := div_mul_cancel₀ _ hMp.ne'
  have hT1 : 1 ≤ T := by
    rw [hTdef,le_div_iff₀ hMp]
    nlinarith only [hRp,hNp]
  have hGq : 0 < G*q := mul_pos hG0 hq
  have hGT : G ≤ G*T := by nlinarith only [hG0,hT1]
  have hGC : G*(R+T) ≤ 1-G*q := by linarith only [hG]
  have hG1 : G*(R+1) ≤ 1 := by linarith only [hGC,hGT,hGq]
  have hGR : R*G ≤ 1 := by linarith only [hG1,hG0]
  have hqG : q*G ≤ 1 := by nlinarith only [hGC,hGT,hG0,hRp]
  have hs1 : s ≤ 1 := by rw [hs]; linarith only [hx0]
  have hs0 : 0 ≤ s := by rw [hs]; linarith only [hx,hqG]
  have hρ : 0 < s-R*G := by rw [hs]; nlinarith only [hGC,hGT,hGq,hx,hG0]
  have hρ1 : s-R*G ≤ 1 := by nlinarith only [hs1,hRp,hG0]
  let u := N⁻¹
  have huN : u*N = 1 := inv_mul_cancel₀ hNp.ne'
  have hu0 : 0 < u := inv_pos.mpr hNp
  have hu2 : u ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_left hN2 hu0.le
    linarith only [this,huN]
  have hRu2 : R*u^2 ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hRN (sq_nonneg u)
    have e : u^2*N^2 = (u*N)^2 := by ring
    rw [e,huN] at h
    linarith only [h]
  have hkey : G*q/2*N^2 ≤ N^2-G*(N^2*(1+R)+2*R*N)-R := by
    have h1 := mul_le_mul_of_nonneg_left hGC hMp.le
    have h3 : (N^2-R)*(G*(R+T)) = G*(R*(N^2-R)+(N+R)^2) := by rw [← hT]; ring
    have h4 := mul_le_mul_of_nonneg_right hM hGq.le
    rw [h3] at h1
    linarith only [h1,h4]
  have hF0 : G*q/2 ≤ 1-G*(1+R)-2*R*G*u-R*u^2 := by
    have h := mul_le_mul_of_nonneg_left hkey (sq_nonneg u)
    have e1 : u^2*(G*q/2*N^2) = G*q/2*(u*N)^2 := by ring
    have e2 : u^2*(N^2-G*(N^2*(1+R)+2*R*N)-R) =
        (u*N)^2-G*((u*N)^2*(1+R)+2*R*u*(u*N))-R*u^2 := by ring
    rw [e1,e2,huN] at h
    linarith only [h]
  have hω0 : 0 ≤ (s+2*D)*u := by positivity
  have hω : (s+2*D)*u ≤ u+2*D*u := by
    have := mul_le_mul_of_nonneg_right (show s+2*D ≤ 1+2*D by linarith only [hs1]) hu0.le
    linarith only [this]
  have hDu : D*u ≤ D/2 := by
    have := mul_le_mul_of_nonneg_left hu2 hD0.le
    linarith only [this]
  have hDu0 : 0 ≤ D*u := by positivity
  have ht1 : D*u*(R*G) ≤ D/2 := by
    have := mul_le_mul_of_nonneg_left hGR hDu0
    linarith only [this,hDu]
  have hv : 2*u+2*D*u ≤ 3/2 := by linarith only [hu2,hDu,hD']
  have hv0 : 0 ≤ 2*u+2*D*u := by positivity
  have ht2 : D*(R*u)*(2*u+2*D*u) ≤ D*(3/2) := by
    have e : D*(R*u)*(2*u+2*D*u) = 2*D*(1+D)*(R*u^2) := by ring
    have h1 := mul_le_mul_of_nonneg_left hRu2 (by positivity : 0 ≤ 2*D*(1+D))
    rw [e]
    nlinarith only [h1,hD0,hD']
  have hsq : R*(G+(s+2*D)*u)^2 ≤ R*(G+(u+2*D*u))^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hω]) 2) hRp.le
  have hexp : R*(G+(u+2*D*u))^2 =
      R*(G+u)^2+4*(D*u*(R*G))+2*(D*(R*u)*(2*u+2*D*u)) := by ring
  have h24 : 24*D^2*(s-R*G) ≤ D := by
    have h1 : 24*D^2 ≤ D := by nlinarith only [hD0,hD']
    have h2 := mul_le_mul_of_nonneg_left hρ1 (show 0 ≤ 24*D^2 by positivity)
    linarith only [h1,h2]
  have he : (1-G)*x ≤ x := by nlinarith only [hG0,hx0]
  have hmain : R*(G+(s+2*D)/N)^2 ≤ (1-G-24*D^2)*(s-R*G) := by
    rw [div_eq_mul_inv]
    change R*(G+(s+2*D)*u)^2 ≤ _
    have hid : (1-G-24*D^2)*(s-R*G) = (1-G)*(1-R*G)-(1-G)*x-24*D^2*(s-R*G) := by
      rw [hs]; ring
    have hid2 : (1-G)*(1-R*G)-R*(G+u)^2 = 1-G*(1+R)-2*R*G*u-R*u^2 := by ring
    have hGq' : G*q = q*G := mul_comm _ _
    rw [hid]
    linarith only [hsq,hexp,ht1,ht2,h24,he,hid2,hF0,hD,hx,hGq,hGq']
  have hdiv : R*(G+(s+2*D)/N)^2/(s-R*G) ≤ 1-G-24*D^2 := by
    rw [div_le_iff₀ hρ]; exact hmain
  refine ⟨hρ,by linarith only [hdiv],?_,hG1,hqG⟩
  have hle : R*(G+s/N)^2/(s-R*G) ≤ R*(G+(s+2*D)/N)^2/(s-R*G) := by
    apply div_le_div_of_nonneg_right _ hρ.le
    apply mul_le_mul_of_nonneg_left _ hRp.le
    apply pow_le_pow_left₀ (by positivity)
    have : s/N ≤ (s+2*D)/N := div_le_div_of_nonneg_right (by linarith only [hD0]) hNp.le
    linarith only [this]
  nlinarith only [hle,hdiv,sq_nonneg D]

lemma scale_room {M T X : ℝ} (hM : 4 ≤ M) (hX : 1 ≤ X) (hT : 0 ≤ T) (hTX : T ≤ X) :
    1024 ≤ 4096*M*X ∧ 1+11*M*Real.log (4096*M*X)*(1+3*T) ≤ (4096*M*X)^11 := by
  obtain ⟨U,hU⟩ : ∃ U : ℝ, U = 4096*M*X := ⟨_,rfl⟩
  rw [← hU]
  have hU1 : 16384 ≤ U := by rw [hU]; nlinarith only [hM,hX]
  have hUp : 0 < U := by linarith only [hU1]
  have hlog : Real.log U ≤ U := (Real.log_le_sub_one_of_pos hUp).trans (by linarith only)
  have hlog0 : 0 ≤ Real.log U := Real.log_nonneg (by linarith only [hU1])
  have h1 : 11*M*Real.log U*(1+3*T) ≤ 11*M*U*(4*X) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlog (by linarith only [hM])) (by linarith only [hTX,hX])
      (by linarith only [hT]) (by nlinarith only [hM,hUp])
  have h2 : 11*M*U*(4*X) = 44/4096*(U*U) := by rw [hU]; ring
  have h3 : U^2 ≤ U^11 := pow_le_pow_right₀ (by linarith only [hU1]) (by norm_num)
  refine ⟨by linarith only [hU1],?_⟩
  nlinarith only [h1,h2,h3,hU1]

lemma accuracy {w L Z W : ℝ} {M r m : ℕ} (hw : 0 < w) (hL : L = Real.log (1/(2*w)))
    (hZ : 1 ≤ Z) (hW : 1 < W) (hM : 4 ≤ M) (hr : 2 ≤ r) (hm : 0 < m)
    (h1 : m ≤ ⌊(L-24*Real.log Z)/(96*r*Real.log W)⌋₊-1)
    (h2 : m ≤ ⌊Real.exp ((L/(27*M)-Real.log (4096*M))/r)/2⌋₊) :
    w*(Z*W^(4*r*(m+1)))^12 < 1 ∧
      w*((4096*(M : ℝ)*((2*m : ℕ) : ℝ)^r)^(25*M)*(Z*W^(4*r*(m+1)))) < 1 := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hM' : (4:ℝ) ≤ M := by exact_mod_cast hM
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hZp : 0 < Z := by linarith only [hZ]
  have hWp : 0 < W := by linarith only [hW]
  have hlogW : 0 < Real.log W := Real.log_pos hW
  have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg hZ
  have hC : 0 < 96*(r : ℝ)*Real.log W := by positivity
  have hF : 0 < ⌊(L-24*Real.log Z)/(96*r*Real.log W)⌋₊ := by omega
  have hf := Nat.floor_le ((Nat.floor_pos.mp hF).trans' (by norm_num : (0:ℝ) ≤ 1))
  have hmf : m+1 ≤ ⌊(L-24*Real.log Z)/(96*r*Real.log W)⌋₊ := by omega
  have hA := (le_div_iff₀ hC).mp ((Nat.cast_le.mpr hmf).trans hf)
  push_cast at hA
  obtain ⟨S,hS⟩ : ∃ S : ℝ, S = Real.log Z+(4*r*(m+1) : ℕ)*Real.log W := ⟨_,rfl⟩
  have hS24 : 24*S ≤ L := by rw [hS]; push_cast; linarith only [hA]
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hL0 : 0 ≤ L := by linarith only [hS24,hS0]
  have hQp : 0 < Z*W^(4*r*(m+1)) := by positivity
  have hlogQ : Real.log (Z*W^(4*r*(m+1))) = S := by
    rw [hS,Real.log_mul hZp.ne' (by positivity),Real.log_pow]
  have fin {X : ℝ} (hX : 0 < X) (h : Real.log X ≤ L) : w*X < 1 := by
    have h3 : X ≤ 1/(2*w) := by
      apply (Real.log_le_log_iff hX (by positivity)).mp
      rw [← hL]; exact h
    have h4 := (le_div_iff₀ (by positivity)).mp h3
    nlinarith only [h4]
  constructor
  · apply fin (by positivity)
    rw [Real.log_pow,hlogQ]; push_cast; linarith only [hS24,hS0]
  · have hy : (0:ℝ) ≤ Real.exp ((L/(27*M)-Real.log (4096*M))/r)/2 := by positivity
    have h5 : (m : ℝ) ≤ Real.exp ((L/(27*M)-Real.log (4096*M))/r)/2 :=
      (Nat.cast_le.mpr h2).trans (Nat.floor_le hy)
    have h2m : (0:ℝ) < ((2*m : ℕ) : ℝ) := by push_cast; linarith only [hm']
    have h6 : Real.log ((2*m : ℕ) : ℝ) ≤ (L/(27*M)-Real.log (4096*M))/r := by
      rw [Real.log_le_iff_le_exp h2m]; push_cast; linarith only [h5]
    have h7 : (r : ℝ)*Real.log ((2*m : ℕ) : ℝ) ≤ L/(27*M)-Real.log (4096*M) := by
      have := mul_le_mul_of_nonneg_left h6 (by linarith only [hr'] : (0:ℝ) ≤ r)
      rwa [mul_div_cancel₀ _ (by linarith only [hr'] : (r : ℝ) ≠ 0)] at this
    have hUp : 0 < 4096*(M : ℝ)*((2*m : ℕ) : ℝ)^r := by positivity
    have hlogU : Real.log (4096*(M : ℝ)*((2*m : ℕ) : ℝ)^r) ≤ L/(27*M) := by
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
      linarith only [h7]
    have h8 : (25*M : ℕ)*Real.log (4096*(M : ℝ)*((2*m : ℕ) : ℝ)^r) ≤ 25*L/27 := by
      have := mul_le_mul_of_nonneg_left hlogU (by positivity : (0:ℝ) ≤ ((25*M : ℕ) : ℝ))
      have e : ((25*M : ℕ) : ℝ)*(L/(27*M)) = 25*L/27 := by push_cast; field_simp
      linarith only [this,e]
    apply fin (by positivity)
    rw [Real.log_mul (by positivity) hQp.ne',Real.log_pow,hlogQ]
    linarith only [h8,hS24,hL0]

set_option maxHeartbeats 1600000 in
lemma hard {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r)
    {g κ : ℝ} (hg : 0 < g) (hκ : 0 < κ)
    (hgeo : g^2*((r : ℝ)+((N : ℝ)+r)^2/((N : ℝ)^2-r)+κ) ≤ 1) (hN2 : (2:ℝ) ≤ N)
    (hNR : 2*(r : ℝ) ≤ (N : ℝ)^2)
    (M : ℕ) (hM4 : 4 ≤ M) (hM : 4 ≤ (M : ℝ)*((N : ℝ)*g^2))
    (hMr : 2*((N : ℝ)+r) ≤ (M : ℝ)*((N : ℝ)*g^2)*N)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (m : ℕ) (hm : 0 < m)
    (hacc : (p.n : ℝ)*p.ε*(131072*r/(min κ 1*g^2)*(48/(κ*g^2))^(4*r*(m+1)))^12 < 1)
    (hacc2 : (p.n : ℝ)*p.ε*((4096*(M : ℝ)*((2*m : ℕ) : ℝ)^r)^(25*M)*
      (131072*r/(min κ 1*g^2)*(48/(κ*g^2))^(4*r*(m+1)))) < 1) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ m^(r-1),p.ε <
      loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  classical
  let κ₁ := min κ 1
  let W := 48/(κ*g^2)
  let Z := 131072*r/(κ₁*g^2)
  let K := 4*r*(m+1)
  let Q := Z*W^K
  let a := κ*g^2/12
  let f := a/(r : ℝ)
  let σ := ((r : ℝ)-1)*f+2*(a-f)
  let s := 1-σ
  let D := κ₁*g^2/64
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hρr : 0 < (r : ℝ) := by linarith
  have hg2 : 0 < g^2 := sq_pos_of_pos hg
  have hκ₁ : 0 < κ₁ := lt_min hκ one_pos
  have hκ₁κ : κ₁ ≤ κ := min_le_left _ _
  have hκ₁1 : κ₁ ≤ 1 := min_le_right _ _
  have hden : 0 < (N : ℝ)^2-r := by linarith only [hNR,hr']
  have hT0 : 0 ≤ ((N : ℝ)+r)^2/((N : ℝ)^2-r) := div_nonneg (sq_nonneg _) hden.le
  have hg21 : g^2*2 ≤ 1 := by
    nlinarith only [hgeo,hg2,hr',mul_nonneg hg2.le hT0,mul_pos hg2 hκ]
  have ha : 0 < a := by dsimp only [a]; positivity
  have hf0 : 0 < f := by dsimp only [f]; positivity
  have hfr : f*r = a := by dsimp only [f]; field_simp
  have hfa : f ≤ a := by nlinarith only [hfr,hf0,hr']
  have hσeq : σ = 3*a-3*f := by dsimp only [σ]; linarith only [hfr]
  have hσ0 : 0 ≤ σ := by linarith only [hσeq,hfa]
  have hσ3 : σ ≤ κ*g^2/4 := by rw [hσeq]; dsimp only [a]; linarith only [hf0]
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hDκ : D ≤ κ*g^2/64 := by
    dsimp only [D]; nlinarith only [hκ₁κ,hg2]
  have hDg2 : D ≤ g^2/64 := by dsimp only [D]; nlinarith only [hκ₁1,hg2]
  have hD64 : D ≤ 1/64 := by linarith only [hDg2,hg21]
  obtain ⟨hρ,hfit,hfit0,_,hκg⟩ := geometry (R := (r : ℝ)) (q := κ) (G := g^2) (N := (N : ℝ))
    (x := σ) (s := s) (D := D) hr' hN2 hNR hκ hg2 hgeo hσ0 hσ3 rfl hDpos hDκ hD64
  have hσ4 : σ ≤ 1/4 := by linarith only [hσ3,hκg]
  have hC := ring_coupled hr hf0.le hfa (by linarith only [hσ4] : σ ≤ 1)
  have ha' : a ≤ 1 := by dsimp only [a]; linarith only [hκg]
  have hs : 0 < s := by dsimp only [s]; linarith only [hσ4]
  have hs2 : 2/3 ≤ s := by dsimp only [s]; linarith only [hσ4]
  have hDg : 8*D < g^2 := by linarith only [hDg2,hg2]
  have hDs : D ≤ s/8 := by dsimp only [s]; linarith only [hD64,hσ4]
  have hN1 : 1 ≤ N := by exact_mod_cast (by linarith only [hN2] : (1:ℝ) ≤ N)
  have hκg0 : 0 < κ*g^2 := by positivity
  have hW48 : 48 ≤ W := by
    dsimp only [W]; rw [le_div_iff₀ hκg0]; linarith only [hκg]
  have h1 : 1 ≤ W := by linarith only [hW48]
  have haW : a*W = 4 := by dsimp only [a,W]; field_simp; norm_num
  have hκ₁g0 : 0 < κ₁*g^2 := by positivity
  have hκ₁g : κ₁*g^2 ≤ 1 := by nlinarith only [hκ₁1,hg2,hg21]
  have hDZ : D*Z = 2048*r := by dsimp only [D,Z]; field_simp; norm_num
  have hZr : 131072*(r : ℝ) ≤ Z := by
    dsimp only [Z]; rw [le_div_iff₀ hκ₁g0]
    nlinarith only [hκ₁g,hρr]
  have hZpos : 0 < Z := by linarith only [hZr,hρr]
  have hfZ : 4 ≤ f*Z := by
    have hval : f*Z*κ₁ = 131072/12*κ := by dsimp only [f,a,Z]; field_simp
    have hfZpos : 0 < f*Z := mul_pos hf0 hZpos
    nlinarith only [hval,hκ₁κ,hκ₁,hfZpos]
  have hWK : 1 ≤ W^K := one_le_pow₀ h1
  have hQZ : Z ≤ Q := by
    dsimp only [Q]; nlinarith only [hWK,hZpos]
  have hQpos : 0 < Q := by linarith only [hQZ,hZpos]
  have hV1 : 1/Q^2+6*D ≤ (N : ℝ)*g^2/2 := by
    have hQ1 : 1 ≤ Q := by linarith only [hQZ,hZr,hr']
    have hQ2 : Z ≤ Q^2 := hQZ.trans (by nlinarith only [hQ1])
    have hZg : 4 ≤ Z*g^2 := by
      have hval : Z*g^2*κ₁ = 131072*r := by dsimp only [Z]; field_simp
      nlinarith only [hval,hκ₁,hκ₁1,hr',mul_pos hZpos hg2]
    have hinv : 1/Q^2 ≤ g^2/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hQ2 hg2.le,hZg]
    nlinarith only [hinv,hDg2,mul_le_mul_of_nonneg_right hN2 hg2.le]
  cases hx : List.finRange r with
  | nil =>
    have h := congrArg List.length hx
    simp at h; omega
  | cons i l =>
    have hn' : (i :: l).Nodup := hx ▸ List.nodup_finRange r
    have hlink : linked (ring r a f) a (i :: l) := hx ▸ ring_linked hr hfa
    have hlen : r=l.length+1 := by simpa using congrArg List.length hx
    have hf : (2*m+1)*l.length+1 ≤ K := by dsimp only [K]; nlinarith [Nat.zero_le (l.length*m)]
    have hFire0 := amplified (a := a) (D := D*Z) (W := W) ha.le (by positivity) h1
      (by linarith only [haW]) (by nlinarith only [hDZ,hr',h1,mul_pos hDpos hZpos])
      ((2*m+1)*l.length) K hf
    have hFire : 32 ≤ a^((2*m+1)*l.length)*D*Q := by
      have e : a^((2*m+1)*l.length)*D*Q = a^((2*m+1)*l.length)*(D*Z)*W^K := by
        dsimp only [Q]; ring
      rw [e]; exact hFire0
    have hM4r : (4:ℝ) ≤ M := by exact_mod_cast hM4
    have hX1 : (1:ℝ) ≤ ((2*m : ℕ) : ℝ)^r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2*m))
    have hTX : ((schedule m i l).length : ℝ) ≤ ((2*m : ℕ) : ℝ)^r := by
      have h1 := schedule_le m hm i l
      have h2 : (2*m)^l.length ≤ (2*m)^r := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h1.trans h2
    have hUs := scale_room hM4r hX1 (Nat.cast_nonneg _) hTX
    have hUT := hUs.2
    have hroom := schedule_room m hm i l (by omega : l.length ≤ r) hr (by linarith only [hW48] : 8 ≤ W)
    have hTQ : ((schedule m i l).length : ℝ)+4 ≤ Q := by
      have hZ1 : 1 ≤ Z := by linarith only [hZr,hr']
      have hWK0 : 0 ≤ W^K := by positivity
      change _ ≤ Z*W^K
      nlinarith only [hroom,hZ1,hWK0]
    have hM4' : (4:ℝ) ≤ M := by exact_mod_cast hM4
    have hfit' : g^2+(r : ℝ)*(g^2+(s+2*D)/(N : ℝ))^2/(s-(r : ℝ)*g^2)+16*D^2/s ≤ 1 := by
      have h16 : 16*D^2/s ≤ 24*D^2 := by
        rw [div_le_iff₀ hs]; nlinarith only [hs2, sq_nonneg D]
      linarith only [hfit, h16]
    obtain ⟨I,hI⟩ := combined hn hr hN1 i l hn' m hm hC hlink hg ha ha' hs rfl hρ
      hfit' hfit0 hDg hDs hD64 hDpos M hM4 hM (by nlinarith only [hM4', hs2]) hMr hV1 hγ hR hε h0
      (by linarith only [hQZ,hZr,hr'] : 1024 ≤ Q) (by linarith only [hQZ,hZr,hr'] : (r : ℝ)+2 ≤ Q)
      (hfZ.trans (mul_le_mul_of_nonneg_left hQZ hf0.le))
      (by nlinarith only [mul_le_mul_of_nonneg_left hQZ hDpos.le,hDZ,hr'] : 4 ≤ D*Q) hFire
      hTQ hUs.1 hUT hacc hacc2 B hB
    exact ⟨I,by simpa only [show r-1=l.length by omega] using hI⟩

noncomputable def count (p : Params) (r : ℕ) : ℕ :=
  let c := (p.R/p.γ)^2
  let C := r+(p.n : ℝ)^2/(((p.n : ℝ)-r)^2-r)
  let N := (p.n : ℝ)-r
  let M := max 4 (max ⌈4*c/N⌉₊ ⌈2*(p.n : ℝ)*c/N^2⌉₊)
  if 2 ≤ r ∧ 2 ≤ N ∧ 2*(r : ℝ) ≤ N^2 ∧ C < c then
    (min (⌊(Real.log (1/(2*(p.n : ℝ)*p.ε))-24*Real.log (2^17*r*c/min (c-C) 1))/
        (96*r*Real.log (48*c/(c-C)))⌋₊-1)
      ⌊Real.exp ((Real.log (1/(2*(p.n : ℝ)*p.ε))/(27*M)-Real.log (4096*M))/r)/2⌋₊)^(r-1)
  else 0

set_option maxHeartbeats 1600000 in
lemma hard_at {p : Params} (P : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (η : ℝ) (hη : 0 < η) (r t : ℕ) (ht : t ≤ count p r) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hzero (h : t=0) : ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) :=
    ⟨P,by simpa only [h,Function.iterate_zero_apply,loss_zero] using he⟩
  by_cases ht0 : t=0
  · exact hzero ht0
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hγ
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let C₀ := r+(p.n : ℝ)^2/(((p.n : ℝ)-r)^2-r)
  let κ := c-C₀
  let W := 48*c/κ
  let Z := 131072*r*c/min κ 1
  let w := (p.n : ℝ)*p.ε
  let L := Real.log (1/(2*w))
  let M := max 4 (max ⌈4*c/((p.n : ℝ)-r)⌉₊ ⌈2*(p.n : ℝ)*c/((p.n : ℝ)-r)^2⌉₊)
  let m := min (⌊(L-24*Real.log Z)/(96*(r : ℝ)*Real.log W)⌋₊-1)
    ⌊Real.exp ((L/(27*M)-Real.log (4096*M))/r)/2⌋₊
  have hn' : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hg : 0 < g := div_pos hγ hR
  have hcg : c*g^2 = 1 := by dsimp only [c,g]; field_simp
  unfold count at ht
  dsimp only at ht
  split at ht
  next h =>
    obtain ⟨hr,hN2,hrN,hc⟩ := h
    rw [mul_assoc 2 (p.n : ℝ) p.ε,show (2:ℝ)^17 = 131072 by norm_num] at ht
    change t ≤ m^(r-1) at ht
    change C₀ < c at hc
    have hκ : 0 < κ := by dsimp only [κ]; linarith only [hc]
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
    have hrn : (r : ℝ) < p.n := by linarith only [hN2]
    have hden : 0 ≤ ((p.n : ℝ)-r)^2-r := by linarith only [hrN,hr']
    have hCr : (r : ℝ) ≤ C₀ := by
      dsimp only [C₀]
      linarith only [div_nonneg (sq_nonneg (p.n : ℝ)) hden]
    have hc2 : 2 < c := by linarith only [hCr,hc,hr']
    have hκc : κ < c := by dsimp only [κ]; linarith only [hCr,hr']
    have hrn' : r < (p.n : ℕ) := by exact_mod_cast hrn
    let N := (p.n : ℕ)-r
    have hh : r+N=(p.n : ℕ) := by dsimp only [N]; omega
    have hNcast : (N : ℝ) = (p.n : ℝ)-r := by
      dsimp only [N]; rw [Nat.cast_sub hrn'.le]
    have hm : 0 < m := by
      by_contra! h
      have h₁ : m=0 := by omega
      rw [h₁,zero_pow (by omega : r-1 ≠ 0)] at ht
      omega
    have hc0 : 0 < c := by linarith
    have hg2 : g^2 = 1/c := by field_simp; linarith
    have hκ₁ : 0 < min κ 1 := lt_min hκ one_pos
    have hWeq : W = 48/(κ*g^2) := by
      dsimp only [W]; rw [hg2]; field_simp
    have hZeq : Z = 131072*r/(min κ 1*g^2) := by
      dsimp only [Z]; rw [hg2]; field_simp
    have hW : 1 < W := by
      dsimp only [W]; rw [lt_div_iff₀ hκ]
      linarith only [hκc,hc0]
    have hZpos : 0 < Z := by dsimp only [Z]; positivity
    have hw : 0 < w := by dsimp [w]; positivity
    let B := η*p.R^2/(p.n : ℝ)
    have hBp : 0 < B := by dsimp [B]; positivity
    have hη' : B*(p.n : ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    have hgeo : g^2*((r : ℝ)+((N : ℝ)+r)^2/((N : ℝ)^2-r)+κ) ≤ 1 := by
      rw [hNcast,sub_add_cancel]
      have : C₀+κ ≤ c := by dsimp only [κ]; linarith only []
      have h := mul_le_mul_of_nonneg_left this (sq_nonneg g)
      dsimp only [C₀] at h
      linarith only [h,hcg]
    have hM4 : 4 ≤ M := le_max_left _ _
    have hNpos : (0:ℝ) < (p.n : ℝ)-r := by linarith only [hN2]
    have hMg : 4 ≤ (M : ℝ)*((N : ℝ)*g^2) := by
      rw [hNcast]
      have h1 : 4*c/((p.n : ℝ)-r) ≤ M :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right 4 _)))
      rw [div_le_iff₀ hNpos] at h1
      nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg g),hcg]
    have hMr : 2*((N : ℝ)+r) ≤ (M : ℝ)*((N : ℝ)*g^2)*N := by
      rw [hNcast]
      have h1 : 2*(p.n : ℝ)*c/((p.n : ℝ)-r)^2 ≤ M :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right 4 _)))
      rw [div_le_iff₀ (by positivity)] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg g)
      have e : 2*(p.n : ℝ)*c*g^2 = 2*(p.n : ℝ) := by rw [mul_assoc,hcg,mul_one]
      linarith only [h2,e]
    have hZ1 : 1 ≤ Z := by
      dsimp only [Z]; rw [le_div_iff₀ hκ₁]
      nlinarith only [min_le_right κ 1,mul_le_mul hr' hc2.le (by norm_num) (by linarith only [hr'])]
    obtain ⟨hac1,hac2⟩ := accuracy (w := w) (L := L) (Z := Z) (W := W) (M := M) (r := r)
      (m := m) hw rfl hZ1 hW hM4 hr hm (min_le_left _ _) (min_le_right _ _)
    obtain ⟨I,hI⟩ := hard (N := N) hh hr hg hκ hgeo (by rw [hNcast]; exact hN2)
      (by rw [hNcast]; exact hrN) M hM4 hMg hMr
      (by dsimp only [g]; field_simp) hR hε he m hm (by rw [← hWeq,← hZeq]; exact hac1)
      (by rw [← hWeq,← hZeq]; exact hac2) B hBp
    exact ⟨I,by simpa only [hη'] using hI t ht⟩
  next _ => exact hzero (by omega)

lemma deep_geometry {R N g κ κ₁ s D : ℝ} (hR : 2 ≤ R) (hN : 1 ≤ N) (hg : 0 < g)
    (hκ : κ = N-(2*R+N)*g) (hκ₁ : 0 < κ₁) (hκκ : κ₁ ≤ κ) (hκ1 : κ₁ ≤ 1) (hs : s = N*g)
    (hD0 : 0 < D) (hD : D*(64*R) ≤ κ₁*g^2) :
    g < 1 ∧ 0 < s-R*g^2 ∧ g^2+R*(g^2+(s+2*D)/N)^2/(s-R*g^2)+16*D^2/s ≤ 1 ∧
      g^2+R*(g^2+s/N)^2/(s-R*g^2) ≤ 1 := by
  have hNp : 0 < N := by linarith only [hN]
  have hRp : 0 < R := by linarith only [hR]
  have hκp : 0 < κ := hκ₁.trans_le hκκ
  have hg1 : g < 1 := by nlinarith only [hκ, hκp, hg, hRp, hNp]
  have hg2 : g^2 ≤ g := by nlinarith only [hg, hg1]
  set P := N-R*g with hP
  have hPp : N/2 < P := by rw [hP]; nlinarith only [hκ, hκp, hg, hNp]
  have hP0 : 0 < P := by linarith only [hPp, hNp]
  have hPN : P ≤ N := by rw [hP]; nlinarith only [hg, hRp]
  have hρeq : s-R*g^2 = g*P := by rw [hs, hP]; ring
  have hgP : 0 < g*P := mul_pos hg hP0
  have hsp : 0 < s := by rw [hs]; positivity
  have hid : (1-g^2)*(g*P)-R*(g^2+g)^2 = g*(1+g)*κ := by rw [hκ, hP]; ring
  have hsN : s/N = g := by rw [hs]; field_simp
  set e := 2*D/N with he
  have he0 : 0 ≤ e := by rw [he]; positivity
  have he2 : e ≤ 2*D := by rw [he]; exact div_le_self (by positivity) hN
  have hsD : (s+2*D)/N = g+e := by rw [add_div, hsN]
  have hD128 : D*128 ≤ κ₁*g^2 := by nlinarith only [hD, hR, hD0]
  have hDg : D ≤ g^2/128 := by nlinarith only [hD128, hκ1, sq_nonneg g]
  have hRD : R*D ≤ κ*g^2/64 := by nlinarith only [hD, hκκ, sq_nonneg g]
  have heg : e ≤ g := by linarith only [he2, hDg, hg2, hg]
  have hT1 : R*((g^2+g+e)^2-(g^2+g)^2) ≤ 10*g*(R*D) := by
    have h1 : (g^2+g+e)^2-(g^2+g)^2 = e*(2*(g^2+g)+e) := by ring
    have h2 : 2*(g^2+g)+e ≤ 5*g := by linarith only [hg2, heg]
    have h3 : e*(2*(g^2+g)+e) ≤ 2*D*(5*g) :=
      mul_le_mul he2 h2 (by positivity) (by positivity)
    rw [h1]
    nlinarith only [mul_le_mul_of_nonneg_left h3 hRp.le]
  have hT1' : 10*g*(R*D) ≤ 10/64*(g*κ) := by
    have h1 := mul_le_mul_of_nonneg_left hRD (by positivity : (0:ℝ) ≤ 10*g)
    have h2 : g*g^2 ≤ g := by nlinarith only [hg, hg2, hg1]
    nlinarith only [h1, mul_le_mul_of_nonneg_right h2 hκp.le]
  have hprod : 16*D^2/s*(g*P) ≤ 16*D^2 := by
    have h1 : 16*D^2/s*(g*P) = 16*D^2*(P/N) := by rw [hs]; field_simp
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hNp).mpr hPN)
  have hT2 : 16*D^2 ≤ 1/64*(g*κ) := by
    have h1 : D ≤ 1/128 := by nlinarith only [hDg, hg2, hg1]
    have h2 : D*128 ≤ κ*g := by nlinarith only [hD128, hκκ, hg2, hκp, hκ₁, sq_nonneg g]
    nlinarith only [h1, h2, hD0]
  have hgκ : g*κ ≤ g*(1+g)*κ := by nlinarith only [mul_pos hg hκp, hg]
  have hmain : R*(g^2+g+e)^2 ≤ (1-g^2-16*D^2/s)*(g*P) := by
    have h1 : (1-g^2-16*D^2/s)*(g*P) = (1-g^2)*(g*P)-16*D^2/s*(g*P) := by ring
    rw [h1]
    have h2 : R*(g^2+g+e)^2 = R*(g^2+g)^2+R*((g^2+g+e)^2-(g^2+g)^2) := by ring
    linarith only [h2, hid, hT1, hT1', hprod, hT2, hgκ, mul_pos hg hκp]
  refine ⟨hg1, by rw [hρeq]; exact hgP, ?_, ?_⟩
  · rw [hρeq, hsD, ← add_assoc]
    have := (div_le_iff₀ hgP).mpr hmain
    linarith only [this]
  · rw [hρeq, hsN]
    have h0 : R*(g^2+g)^2 ≤ (1-g^2)*(g*P) := by
      linarith only [hid, mul_nonneg (mul_nonneg hg.le (by linarith only [hg] : (0:ℝ) ≤ 1+g)) hκp.le]
    have := (div_le_iff₀ hgP).mpr h0
    linarith only [this]

set_option maxHeartbeats 1600000 in
lemma deep {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN1 : 1 ≤ N)
    {g κ σ : ℝ} (hg : 0 < g) (hκ : 0 < κ) (hκe : κ = (N : ℝ)-(2*(r : ℝ)+N)*g)
    (hσ : 0 < σ) (hσe : σ = 1-(N : ℝ)*g)
    (M : ℕ) (hM4 : 4 ≤ M) (hM : 4 ≤ (M : ℝ)*((N : ℝ)*g^2))
    (hMr : 2*((N : ℝ)+r) ≤ (M : ℝ)*((N : ℝ)*g^2)*N)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (m : ℕ) (hm : 0 < m)
    (hacc : (p.n : ℝ)*p.ε*(131072*(r : ℝ)^2/(min κ 1*g^2*σ)*(12/σ)^(4*r*(m+1)))^12 < 1)
    (hacc2 : (p.n : ℝ)*p.ε*((4096*(M : ℝ)*((2*m : ℕ) : ℝ)^r)^(25*M)*
      (131072*(r : ℝ)^2/(min κ 1*g^2*σ)*(12/σ)^(4*r*(m+1)))) < 1) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ m^(r-1),p.ε <
      loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  classical
  let κ₁ := min κ 1
  let W := 12/σ
  let Z := 131072*(r : ℝ)^2/(κ₁*g^2*σ)
  let K := 4*r*(m+1)
  let Q := Z*W^K
  let a := σ*r/(3*((r : ℝ)-1))
  let f := a/(r : ℝ)
  let s := 1-σ
  let D := κ₁*g^2/(64*(r : ℝ))
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hρr : 0 < (r : ℝ) := by linarith only [hr']
  have hr1 : 0 < (r : ℝ)-1 := by linarith only [hr']
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hg2 : 0 < g^2 := sq_pos_of_pos hg
  have hκ₁ : 0 < κ₁ := lt_min hκ one_pos
  have hκ₁κ : κ₁ ≤ κ := min_le_left _ _
  have hκ₁1 : κ₁ ≤ 1 := min_le_right _ _
  have hsN : s = (N : ℝ)*g := by dsimp only [s]; linarith only [hσe]
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hDeq : D*(64*(r : ℝ)) = κ₁*g^2 := by dsimp only [D]; field_simp
  obtain ⟨hg1,hρ,hfit,hfit0⟩ := deep_geometry (R := (r : ℝ)) (N := (N : ℝ)) (κ := κ) (κ₁ := κ₁)
    (s := s) (D := D) hr' hN' hg hκe hκ₁ hκ₁κ hκ₁1 hsN hDpos hDeq.le
  have hg21 : g^2 ≤ 1 := by nlinarith only [hg, hg1]
  have hs : 0 < s := by rw [hsN]; positivity
  have hσ1 : σ ≤ 1 := by dsimp only [s] at hs; linarith only [hs]
  have ha : 0 < a := by dsimp only [a]; positivity
  have hf0 : 0 < f := by dsimp only [f]; positivity
  have hfr : f*r = a := by dsimp only [f]; field_simp
  have hfa : f ≤ a := by nlinarith only [hfr,hf0,hr']
  have ha3 : a*(3*((r : ℝ)-1)) = σ*r := by dsimp only [a]; field_simp
  have haσ : σ ≤ 3*a := by nlinarith only [ha3,ha,hσ,hr']
  have ha' : a ≤ 1 := by nlinarith only [ha3,ha,hσ1,hr',hσ]
  have hσeq : ((r : ℝ)-1)*f+2*(a-f) = σ := by
    have h : (r : ℝ)*(((r : ℝ)-1)*f+2*(a-f)) = (r : ℝ)*σ := by
      linear_combination ((r : ℝ)-3)*hfr+ha3
    exact mul_left_cancel₀ hρr.ne' h
  have hC0 := ring_coupled hr hf0.le hfa (by rw [hσeq]; exact hσ1)
  rw [hσeq] at hC0
  have hD128 : D ≤ g^2/128 := by nlinarith only [hDeq,hκ₁1,hr',hDpos,hg2]
  have hD64 : D ≤ 1/64 := by linarith only [hD128,hg21]
  have hDg : 8*D < g^2 := by linarith only [hD128,hg2]
  have hDs : D ≤ s/8 := by
    rw [hsN]; nlinarith only [hD128,hg,hg1,hN',mul_pos hg hg]
  have hW12 : 12 ≤ W := by
    dsimp only [W]; rw [le_div_iff₀ hσ]; linarith only [hσ1]
  have h1 : 1 ≤ W := by linarith only [hW12]
  have hσW : σ*W = 12 := by dsimp only [W]; field_simp
  have haW : 4 ≤ a*W := by nlinarith only [hσW,haσ,h1]
  have hden0 : 0 < κ₁*g^2*σ := by positivity
  have hden1 : κ₁*g^2*σ ≤ 1 := by
    have : κ₁*g^2 ≤ 1 := by nlinarith only [hκ₁1,hg21,hκ₁,hg2]
    nlinarith only [this,hσ1,hσ,mul_pos hκ₁ hg2]
  have hZden : Z*(κ₁*g^2*σ) = 131072*(r : ℝ)^2 := by dsimp only [Z]; field_simp
  have hZpos : 0 < Z := by dsimp only [Z]; positivity
  have hZr2 : 131072*(r : ℝ)^2 ≤ Z := by nlinarith only [hZden,hden1,hZpos,hden0]
  have hZr : 262144*(r : ℝ) ≤ Z := by nlinarith only [hZr2,hr']
  have hDZ : D*Z*σ = 2048*r := by dsimp only [D,Z]; field_simp; norm_num
  have hDZge : 2048*(r : ℝ) ≤ D*Z := by
    nlinarith only [hDZ,hσ1,hσ,mul_pos hDpos hZpos]
  have hfZ : 4 ≤ f*Z := by
    have hf3 : σ ≤ 3*(r : ℝ)*f := by linarith only [haσ,hfr]
    have hx : 0 ≤ Z*(κ₁*g^2) := by positivity
    have h2 : σ*(Z*(κ₁*g^2)) ≤ 3*(r : ℝ)*f*(Z*(κ₁*g^2)) := mul_le_mul_of_nonneg_right hf3 hx
    have h3 : 0 < f*Z := mul_pos hf0 hZpos
    have h4 : κ₁*g^2 ≤ 1 := by nlinarith only [hκ₁1,hg21,hκ₁,hg2]
    have h5 : 3*(r : ℝ)*(f*Z)*(κ₁*g^2) ≤ 3*(r : ℝ)*(f*Z) :=
      mul_le_of_le_one_right (by positivity) h4
    have h6 : (r : ℝ)*(131072*r) ≤ (r : ℝ)*(3*(f*Z)) := by nlinarith only [h2,h5,hZden]
    have h7 := le_of_mul_le_mul_left h6 hρr
    linarith only [h7,hr']
  have hWK : 1 ≤ W^K := one_le_pow₀ h1
  have hQZ : Z ≤ Q := by dsimp only [Q]; nlinarith only [hWK,hZpos]
  have hQpos : 0 < Q := by linarith only [hQZ,hZpos]
  have hMs : 2 ≤ (M : ℝ)*s := by
    rw [hsN]
    have hMp : (0:ℝ) ≤ M := Nat.cast_nonneg M
    have : (M : ℝ)*((N : ℝ)*g^2) ≤ (M : ℝ)*((N : ℝ)*g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith only [hg,hg1])
        (by linarith only [hN'])) hMp
    linarith only [this,hM]
  have hV1 : 1/Q^2+6*D ≤ (N : ℝ)*g^2/2 := by
    have hQ1 : 1 ≤ Q := by linarith only [hQZ,hZr,hr']
    have hQ2 : Z ≤ Q^2 := hQZ.trans (by nlinarith only [hQ1])
    have hZg : 4 ≤ Z*g^2 := by
      have hκσ : κ₁*σ ≤ 1 := by nlinarith only [hκ₁1,hσ1,hκ₁,hσ]
      have hval : Z*g^2*(κ₁*σ) = 131072*(r : ℝ)^2 := by rw [← hZden]; ring
      nlinarith only [hval,hκσ,hr',mul_pos hZpos hg2,mul_pos hκ₁ hσ]
    have hinv : 1/Q^2 ≤ g^2/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hQ2 hg2.le,hZg]
    nlinarith only [hinv,hD128,mul_le_mul_of_nonneg_right hN' hg2.le]
  cases hx : List.finRange r with
  | nil =>
    have h := congrArg List.length hx
    simp at h; omega
  | cons i l =>
    have hn' : (i :: l).Nodup := hx ▸ List.nodup_finRange r
    have hlink : linked (ring r a f) a (i :: l) := hx ▸ ring_linked hr hfa
    have hlen : r=l.length+1 := by simpa using congrArg List.length hx
    have hf : (2*m+1)*l.length+1 ≤ K := by
      have h4 : 4*(l.length+1)*(m+1) = 4*(l.length*m)+4*l.length+4*m+4 := by ring
      have h5 : (2*m+1)*l.length+1 = 2*(l.length*m)+l.length+1 := by ring
      have h6 : 4*r*(m+1) = 4*(l.length+1)*(m+1) := congrArg (fun x => 4*x*(m+1)) hlen
      change _ ≤ 4*r*(m+1)
      rw [h6,h4,h5]; omega
    have hFire0 := amplified (a := a) (D := D*Z) (W := W) ha.le (by positivity) h1
      (by linarith only [haW])
      ((by linarith only [hDZge,hr'] : (32:ℝ) ≤ D*Z).trans
        (le_mul_of_one_le_right (mul_pos hDpos hZpos).le h1))
      ((2*m+1)*l.length) K hf
    have hFire : 32 ≤ a^((2*m+1)*l.length)*D*Q := by
      have e : a^((2*m+1)*l.length)*D*Q = a^((2*m+1)*l.length)*(D*Z)*W^K := by
        dsimp only [Q]; ring
      rw [e]; exact hFire0
    have hM4r : (4:ℝ) ≤ M := by exact_mod_cast hM4
    have hX1 : (1:ℝ) ≤ ((2*m : ℕ) : ℝ)^r := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2*m))
    have hTX : ((schedule m i l).length : ℝ) ≤ ((2*m : ℕ) : ℝ)^r := by
      have h1 := schedule_le m hm i l
      have h2 : (2*m)^l.length ≤ (2*m)^r := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast h1.trans h2
    have hUs := scale_room hM4r hX1 (Nat.cast_nonneg _) hTX
    have hUT := hUs.2
    have hroom := schedule_room m hm i l (by omega : l.length ≤ r) hr (by linarith only [hW12] : 8 ≤ W)
    have hTQ : ((schedule m i l).length : ℝ)+4 ≤ Q := by
      have hZ1 : 1 ≤ Z := by linarith only [hZr,hr']
      have hWK0 : 0 ≤ W^K := by positivity
      change _ ≤ Z*W^K
      nlinarith only [hroom,hZ1,hWK0]
    obtain ⟨I,hI⟩ := combined hn hr hN1 i l hn' m hm hC0 hlink hg ha ha' hs rfl hρ
      hfit hfit0 hDg hDs hD64 hDpos M hM4 hM hMs hMr hV1 hγ hR hε h0
      (by linarith only [hQZ,hZr,hr'] : 1024 ≤ Q) (by linarith only [hQZ,hZr,hr'] : (r : ℝ)+2 ≤ Q)
      (hfZ.trans (mul_le_mul_of_nonneg_left hQZ hf0.le))
      (by nlinarith only [mul_le_mul_of_nonneg_left hQZ hDpos.le,hDZge,hr'] : 4 ≤ D*Q) hFire
      hTQ hUs.1 hUT hacc hacc2 B hB
    exact ⟨I,by simpa only [show r-1=l.length by omega] using hI⟩

noncomputable def deepCount (p : Params) (r : ℕ) : ℕ :=
  let c := (p.R/p.γ)^2
  let g := p.γ/p.R
  let N := (p.n : ℝ)-r
  let κ := N-(2*r+N)*g
  let σ := 1-N*g
  let M := max 4 ⌈2*((p.n : ℝ)+N)*c/N^2⌉₊
  if 2 ≤ r ∧ r < (p.n : ℕ) ∧ 0 < κ ∧ 0 < σ then
    (min (⌊(Real.log (1/(2*(p.n : ℝ)*p.ε))-24*Real.log (2^17*r^2*c/(min κ 1*σ)))/
        (96*r*Real.log (12/σ))⌋₊-1)
      ⌊Real.exp ((Real.log (1/(2*(p.n : ℝ)*p.ε))/(27*M)-Real.log (4096*M))/r)/2⌋₊)^(r-1)
  else 0

set_option maxHeartbeats 1600000 in
lemma deep_at {p : Params} (P : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (η : ℝ) (hη : 0 < η) (r t : ℕ) (ht : t ≤ deepCount p r) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hzero (h : t=0) : ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) :=
    ⟨P,by simpa only [h,Function.iterate_zero_apply,loss_zero] using he⟩
  by_cases ht0 : t=0
  · exact hzero ht0
  obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hγ
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let N₀ := (p.n : ℝ)-r
  let κ := N₀-(2*r+N₀)*g
  let σ := 1-N₀*g
  let W := 12/σ
  let Z := 131072*(r : ℝ)^2*c/(min κ 1*σ)
  let w := (p.n : ℝ)*p.ε
  let L := Real.log (1/(2*w))
  let M := max 4 ⌈2*((p.n : ℝ)+N₀)*c/N₀^2⌉₊
  let m := min (⌊(L-24*Real.log Z)/(96*(r : ℝ)*Real.log W)⌋₊-1)
    ⌊Real.exp ((L/(27*M)-Real.log (4096*M))/r)/2⌋₊
  have hn' : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hg : 0 < g := div_pos hγ hR
  have hcg : c*g^2 = 1 := by dsimp only [c,g]; field_simp
  unfold deepCount at ht
  dsimp only at ht
  split at ht
  next h =>
    obtain ⟨hr,hrn,hκ,hσ⟩ := h
    rw [mul_assoc 2 (p.n : ℝ) p.ε,show (2:ℝ)^17 = 131072 by norm_num] at ht
    change t ≤ m^(r-1) at ht
    change 0 < κ at hκ
    change 0 < σ at hσ
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
    let N := (p.n : ℕ)-r
    have hh : r+N=(p.n : ℕ) := by dsimp only [N]; omega
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    have hNcast : (N : ℝ) = N₀ := by
      dsimp only [N,N₀]; rw [Nat.cast_sub hrn.le]
    have hN' : (1:ℝ) ≤ N₀ := by rw [← hNcast]; exact_mod_cast hN1
    have hm : 0 < m := by
      by_contra! h
      have h₁ : m=0 := by omega
      rw [h₁,zero_pow (by omega : r-1 ≠ 0)] at ht
      omega
    have hc0 : 0 < c := by dsimp only [c]; positivity
    have hg2 : g^2 = 1/c := by field_simp; linarith only [hcg]
    have hκ₁ : 0 < min κ 1 := lt_min hκ one_pos
    have hσ1 : σ ≤ 1 := by
      dsimp only [σ]; nlinarith only [mul_pos (by linarith only [hN'] : (0:ℝ) < N₀) hg]
    have hZeq : Z = 131072*(r : ℝ)^2/(min κ 1*g^2*σ) := by
      dsimp only [Z]; rw [hg2]; field_simp
    have hW : 1 < W := by
      dsimp only [W]; rw [lt_div_iff₀ hσ]; linarith only [hσ1]
    have hZpos : 0 < Z := by dsimp only [Z]; positivity
    have hw : 0 < w := by dsimp [w]; positivity
    let B := η*p.R^2/(p.n : ℝ)
    have hBp : 0 < B := by dsimp [B]; positivity
    have hη' : B*(p.n : ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    have hM4 : 4 ≤ M := le_max_left _ _
    have hN0 : (0:ℝ) < N₀ := by linarith only [hN']
    have hMc : 2*((p.n : ℝ)+N₀)*c ≤ (M : ℝ)*N₀^2 := by
      have h1 : 2*((p.n : ℝ)+N₀)*c/N₀^2 ≤ M :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 4 _))
      rwa [div_le_iff₀ (by positivity)] at h1
    have hMg2 : 2*((p.n : ℝ)+N₀) ≤ (M : ℝ)*N₀^2*g^2 := by
      have := mul_le_mul_of_nonneg_right hMc (sq_nonneg g)
      have e : 2*((p.n : ℝ)+N₀)*c*g^2 = 2*((p.n : ℝ)+N₀) := by rw [mul_assoc,hcg,mul_one]
      linarith only [this,e]
    have hnN : (p.n : ℝ) = N₀+r := by dsimp only [N₀]; ring
    have hMr : 2*((N : ℝ)+r) ≤ (M : ℝ)*((N : ℝ)*g^2)*N := by
      rw [hNcast]; nlinarith only [hMg2,hnN,hN0]
    have hMg : 4 ≤ (M : ℝ)*((N : ℝ)*g^2) := by
      rw [hNcast]
      have h1 : 4*N₀ ≤ (M : ℝ)*(N₀*g^2)*N₀ := by nlinarith only [hMg2,hnN,hr']
      have h2 : N₀*4 ≤ N₀*((M : ℝ)*(N₀*g^2)) := by linarith only [h1]
      exact le_of_mul_le_mul_left h2 hN0
    have hZ1 : 1 ≤ Z := by
      have hc1 : 1 ≤ c := by
        have hg1 : g ≤ 1 := by
          change 0 < N₀-(2*r+N₀)*g at hκ
          nlinarith only [hκ,hg,hr',hN']
        have : g^2 ≤ 1 := by nlinarith only [hg,hg1]
        nlinarith only [hcg,this,hc0]
      have hd0 : 0 < min κ 1*σ := mul_pos hκ₁ hσ
      have hd1 : min κ 1*σ ≤ 1 := by nlinarith only [min_le_right κ 1,hσ1,hκ₁,hσ]
      dsimp only [Z]; rw [le_div_iff₀ hd0]
      nlinarith only [hd1,mul_le_mul (mul_le_mul hr' hr' (by norm_num) (by linarith only [hr']))
        hc1 (by norm_num) (by nlinarith only [hr'])]
    obtain ⟨hac1,hac2⟩ := accuracy (w := w) (L := L) (Z := Z) (W := W) (M := M) (r := r)
      (m := m) hw rfl hZ1 hW hM4 hr hm (min_le_left _ _) (min_le_right _ _)
    obtain ⟨I,hI⟩ := deep (N := N) (κ := κ) (σ := σ) hh hr hN1 hg hκ
      (by rw [hNcast]) hσ (by rw [hNcast]) M hM4 hMg hMr
      (by dsimp only [g]; field_simp) hR hε he m hm (by rw [← hZeq]; exact hac1)
      (by rw [← hZeq]; exact hac2) B hBp
    exact ⟨I,by simpa only [hη'] using hI t ht⟩
  next _ => exact hzero (by omega)

end LongTails.Proofs.SeparableLogisticRingBudget
