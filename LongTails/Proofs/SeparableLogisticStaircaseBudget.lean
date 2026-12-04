import LongTails.Proofs.SeparableLogisticStaircaseScale
import LongTails.TemplateLowerBound

open MeasureTheory OracleTemplate
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticCopiedModerate
open LongTails.Proofs.SeparableLogisticStaircaseScale

namespace LongTails.Proofs.SeparableLogisticStaircaseBudget

lemma miss_of_scores {p : Params} (I : Instance p) {B E η : ℝ} (x : ℕ → ℝ) (T : ℕ)
    (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hloss : ∀ t, Real.sigmoid (-(B*x t))/(p.n : ℝ) ≤ loss I.val ((step I.val η)^[t+1] 0))
    (hE : ∀ t < T, Real.exp (B*x t) ≤ E) (hacc : (p.n : ℝ)*p.ε*(1+E) < 1) :
    ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have miss (t : ℕ) (ht : t ≤ T) : p.ε < loss I.val ((step I.val η)^[t] 0) := by
    cases t with
    | zero => simpa only [Function.iterate_zero_apply,loss_zero] using h0
    | succ t =>
      apply lt_of_lt_of_le _ (hloss t)
      have hb := hE t (by omega)
      have hpos : 0 < 1+Real.exp (B*x t) := by positivity
      rw [Real.sigmoid_def,neg_neg,lt_div_iff₀ hn,← one_div,lt_div_iff₀ hpos]
      nlinarith [mul_le_mul_of_nonneg_left hb (mul_pos hn hε).le,mul_pos hn hε]
  intro j hj
  rw [stopped_of_miss I.val _ j (fun t h => miss t (by omega))]
  exact miss j hj

set_option maxHeartbeats 1600000 in
lemma combined {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hNr : r ≤ N)
    (i : Fin r) (tail : List (Fin r)) (hnod : (i :: tail).Nodup) (m : ℕ) (hm : 0 < m)
    {s a g D Q : ℝ} (hg : 0 < g) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : 0 < s) (hs2 : 1/2 ≤ s) (he : s=1-((r : ℝ)-1)*a) (hρ : 0 < s-(r : ℝ)*g^2)
    (hfit : g^2+(r : ℝ)*(g^2+(s+2*D)/(N : ℝ))^2/(s-(r : ℝ)*g^2)+24*D^2 ≤ 1)
    (hfit0 : g^2+(r : ℝ)*(g^2+s/(N : ℝ))^2/(s-(r : ℝ)*g^2) ≤ 1)
    (hDg : 4*D < g^2) (hDs : D ≤ s/8) (hD' : D ≤ 1/64) (hDpos : 0 < D)
    (M : ℕ) (hM4 : 4 ≤ M) (hM : 4 ≤ (M : ℝ)*((N : ℝ)*g^2))
    (hV1 : 1/Q^2+6*D ≤ (N : ℝ)*g^2/2) (hγ : p.R*g=p.γ) (hR : 0 < p.R)
    (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hQ : 1024 ≤ Q) (hrQ : (r : ℝ)+2 ≤ Q) (haQ : 4 ≤ a*Q) (hdQ : 4 ≤ D*Q)
    (hfire : 32 ≤ a^((2*m+1)*tail.length)*D*Q)
    (hTQ : ((schedule m i tail).length : ℝ)+4 ≤ Q)
    (hacc : (p.n : ℝ)*p.ε*Q^(25*M) < 1) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ m^tail.length,
      p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let T := (schedule m i tail).length
  let w := (p.n : ℝ)*p.ε
  have hw : 0 < w := by dsimp only [w]; positivity
  have hq : 0 < Q := by linarith
  have hq1 : 1 ≤ Q := by linarith
  have hlo : m^tail.length ≤ T := schedule_length m i tail
  change (T : ℝ)+4 ≤ Q at hTQ
  change w*Q^(25*M) < 1 at hacc
  have hM4' : (4:ℝ) ≤ M := by exact_mod_cast hM4
  have weaken {z : ℝ} (hz : z ≤ Q^(25*M)) : w*z < 1 := (mul_le_mul_of_nonneg_left hz hw.le).trans_lt hacc
  have hs1 : s ≤ 1 := by
    rw [he]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (r : ℝ)-1 by
      have : (2:ℝ) ≤ r := by exact_mod_cast hr
      linarith) ha.le]
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  have hTQ' : (T : ℝ) ≤ Q := by linarith
  by_cases hlarge : Q^8 ≤ B
  · let δ := 8/Q
    let V := 1/Q^2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ' : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one hq]; linarith
    have hprod : δ*Q=8 := div_mul_cancel₀ 8 hq.ne'
    have hV : 0 < V := by dsimp [V]; positivity
    have hVprod : V*Q^2=1 := div_mul_cancel₀ _ (sq_pos_of_pos hq).ne'
    have hvq : V ≤ 1/Q := by dsimp only [V]; apply one_div_le_one_div_of_le hq; nlinarith
    have hQinv : 1/Q ≤ 1/1024 := one_div_le_one_div_of_le (by norm_num) hQ
    have hv₁ : V+6*D ≤ (N : ℝ)*g^2/2 := hV1
    have hv₂ : V ≤ a*δ/4 := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hq)).mp
      nlinarith only [hVprod,congrArg (fun z : ℝ => a*Q*z) hprod,haQ]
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
      have h := weaken (show Q ≤ Q^(25*M) by
        simpa using pow_le_pow_right₀ hq1 (show 1 ≤ 25*M by omega))
      dsimp only [δ]; rw [div_div,lt_div_iff₀ (by positivity)]
      nlinarith
    obtain ⟨I,hI⟩ := SeparableLogisticCopiedWitness.horizon hn hr (by omega : 1 ≤ N) i tail hnod m hm
      hg ha.le ha' hs he hρ hfit hDg hDs hD' hDpos hγ hR ((one_le_pow₀ hq1).trans hlarge) hδ hδ'
      (by apply (mul_le_mul_iff_left₀ hq).mp; nlinarith only [hprod,hfire]) hwδ h0 hrQ
      hprod.ge hdQ hV hv₁ hv₂ hbscale
      (htime.trans (le_min hvD (le_min hv₂ (le_min (by linarith) hv4))))
      (by rw [show Real.log (2/δ)/B=(2*Real.log (2/δ)/B)/2 by ring]; linarith [hvδ,hfirst])
    exact ⟨I,fun j hj => hI j (hj.trans hlo)⟩
  · have hBQ : B ≤ Q^8 := le_of_not_ge hlarge
    have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
    have hlogQle : Real.log Q ≤ Q := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
    by_cases hsmall : B ≤ 11*M*Real.log Q
    · obtain ⟨I,x,k,c₁,c₂,hx0,_,_,_,_,hx,_,hloss⟩ := symmetric (θ := 0) (B := B) hn hr hNr hg
        ha.le hs he hρ hfit0 le_rfl (by linarith) (by positivity) hγ hR
      have hstep (t : ℕ) : x (t+1) ≤ x t+s*Real.sigmoid (-(B*x t)) := by
        rw [hx t]
        nlinarith [mul_nonneg (show 0 ≤ s-2*0 by linarith) (Real.sigmoid_nonneg (-(B*k t)))]
      have hup := slow_small hB hs1 x (by rw [hx0]; norm_num) hstep
      have hexpB : Real.exp B ≤ Q^(11*M) := by
        calc
          _ ≤ Real.exp (((11*M : ℕ) : ℝ)*Real.log Q) := Real.exp_le_exp.mpr (by push_cast; exact hsmall)
          _ = Q^(11*M) := by rw [Real.exp_nat_mul,Real.exp_log hq]
      have hMQ : (M : ℝ) ≤ Q^M := by
        have h2 : (M : ℝ) ≤ (2:ℝ)^M := by exact_mod_cast Nat.lt_two_pow_self.le
        exact h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) M)
      have hBM : B ≤ 11*Q^M*Q := by
        have h1 : 11*(M : ℝ)*Real.log Q ≤ 11*Q^M*Q :=
          mul_le_mul (by linarith) hlogQle hlogQ.le (by positivity)
        linarith
      let E := 1+B*Real.exp B+3*B*T
      refine ⟨I,fun j hj => miss_of_scores (E := E) I x T hε h0 hloss (fun t ht => ?_)
        (weaken ?_) j (hj.trans hlo)⟩
      · have htT : (t : ℝ) ≤ T := by exact_mod_cast ht.le
        exact (hup t).trans (by dsimp only [E]; nlinarith [mul_le_mul_of_nonneg_left htT hB.le])
      · dsimp only [E]
        obtain ⟨P,hP⟩ : ∃ P : ℝ, P = Q^(12*M+1) := ⟨_,rfl⟩
        have hP0 : 0 ≤ P := by rw [hP]; positivity
        have hP1 : (1:ℝ) ≤ P := by rw [hP]; exact one_le_pow₀ hq1
        have h45 : B*Real.exp B ≤ 11*P := by
          calc
            _ ≤ (11*Q^M*Q)*Q^(11*M) := mul_le_mul hBM hexpB (Real.exp_pos _).le (by positivity)
            _ = _ := by rw [hP]; ring
        have hBT : B*T ≤ P := by
          calc
            _ ≤ (11*Q^M*Q)*Q := mul_le_mul hBM hTQ' hT0 (by positivity)
            _ = 11*Q^(M+2) := by ring
            _ ≤ Q*Q^(M+2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = Q^(M+3) := by ring
            _ ≤ Q^(12*M+1) := pow_le_pow_right₀ hq1 (by omega)
            _ = P := hP.symm
        have hfinal : 16*P ≤ Q^(25*M) := by
          calc
            _ ≤ Q*P := mul_le_mul_of_nonneg_right (by linarith) hP0
            _ = Q^(12*M+2) := by rw [hP]; ring
            _ ≤ _ := pow_le_pow_right₀ hq1 (by omega)
        linarith only [hP1,h45,hBT,hfinal]
    · have hBbig : 11*M*Real.log Q < B := not_le.mp hsmall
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
        have := mul_le_mul_of_nonneg_left hΛ (by positivity : (0:ℝ) ≤ M)
        linarith
      have hΛB : 4*Λ ≤ B := by
        have := mul_le_mul_of_nonneg_right hM4' hΛ0
        linarith
      have hlogB : Real.log (1+B) ≤ Λ :=
        Real.log_le_log (by linarith) (by nlinarith [mul_nonneg hB.le hT0])
      let θ := Real.log (1+B)/B
      have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg (by linarith)) hB.le
      have hθ' : 2*θ ≤ s := by
        have : θ ≤ 1/4 := by dsimp only [θ]; rw [div_le_iff₀ hB]; linarith
        linarith
      have hNg0 : 0 ≤ (N : ℝ)*g^2 := by positivity
      have h3 : 4*Λ ≤ (N : ℝ)*g^2*B := by
        have h4 := mul_le_mul_of_nonneg_right hM hΛ0
        have h5 := mul_le_mul_of_nonneg_left hMΛ hNg0
        linarith
      have hθN : θ ≤ (N : ℝ)*g^2 := by
        dsimp only [θ]; rw [div_le_iff₀ hB]; linarith
      obtain ⟨I,x,k,c₁,c₂,hx0,hk0,hc1,hc1s,hC,hx,hk,hloss⟩ := symmetric (θ := θ) (B := B) hn hr hNr
        hg ha.le hs he hρ hfit0 hθ hθ' hθN hγ hR
      have hroom : (s+c₁)*Λ ≤ s*(B*k 0) := by
        have h1 : (s+c₁)*Λ ≤ (2*s)*Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ0
        have h2 : s*(B*((N : ℝ)*g^2/2)) ≤ s*(B*k 0) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk0 hB.le) hs.le
        have h6 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ s/2)
        linarith
      have hup := slow_large T hB hs hs1 (by linarith : 0 ≤ s-2*θ) (by linarith) hc1 hC x k
        hx0 hx hk hroom
      let E := 1+B+3*B*T
      refine ⟨I,fun j hj => miss_of_scores (E := E) I x T hε h0 hloss (fun t ht => ?_)
        (weaken ?_) j (hj.trans hlo)⟩
      · have htT : (t : ℝ) ≤ T := by exact_mod_cast ht.le
        exact (hup t ht.le).2.trans (by
          dsimp only [E]; nlinarith [mul_le_mul_of_nonneg_left htT hB.le])
      · dsimp only [E]
        have hp11 : (1:ℝ) ≤ Q^11 := one_le_pow₀ hq1
        have hfinal : 2*Q^11 ≤ Q^(25*M) := by
          calc
            _ ≤ Q*Q^11 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = Q^12 := by ring
            _ ≤ _ := pow_le_pow_right₀ hq1 (by omega)
        linarith only [harg,hp11,hfinal]

set_option maxHeartbeats 1600000 in
lemma hard {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r)
    {g κ : ℝ} (hg : 0 < g) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hgeo : g^2*((r : ℝ)+((N : ℝ)+r)^2/((N : ℝ)^2-r)+κ) ≤ 1) (hNR : (r : ℝ) ≤ N)
    (M : ℕ) (hM4 : 4 ≤ M) (hM : 4 ≤ (M : ℝ)*((N : ℝ)*g^2))
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (m : ℕ) (hm : 0 < m)
    (hacc : (p.n : ℝ)*p.ε*(4194304*r/(κ*g^2))^(100*M*r*(m+1)) < 1) (B : ℝ) (hB : 0 < B) :
    ∃ I : Instance p, ∀ j ≤ m^(r-1),p.ε <
      loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  classical
  let W := 4194304*r/(κ*g^2)
  let K := 4*r*(m+1)
  let Q := W^K
  let s := 1-κ*g^2/4
  let a := κ*g^2/(4*((r : ℝ)-1))
  let D := κ*g^2/64
  have hr' : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have hρr : 0 < (r : ℝ) := by linarith
  have hden : 0 < (r : ℝ)-1 := by linarith
  have hg2 : 0 < g^2 := sq_pos_of_pos hg
  obtain ⟨hρ,hfit,hfit0,hg1⟩ := geometry (R := (r : ℝ)) (q := κ) (G := g^2) (N := (N : ℝ))
    (s := s) (D := D) hr' hNR hκ hκ' hg2 hgeo rfl rfl
  have hg21 : g^2*3 ≤ 1 := by nlinarith only [hg1,hg2,hr']
  have hκg0 : 0 < κ*g^2 := by positivity
  have hκg : κ*g^2 ≤ 1/3 := by nlinarith only [hg21,hg2,hκ']
  have hs : 0 < s := by dsimp only [s]; linarith only [hκg]
  have hs2 : 1/2 ≤ s := by dsimp only [s]; linarith only [hκg]
  have hs7 : 7/8 ≤ s := by dsimp only [s]; linarith only [hκg]
  have ha : 0 < a := by dsimp only [a]; positivity
  have haeq : ((r : ℝ)-1)*a = κ*g^2/4 := by dsimp only [a]; field_simp
  have ha' : a ≤ 1 := by
    have h1 : 1*a ≤ ((r : ℝ)-1)*a := mul_le_mul_of_nonneg_right (by linarith only [hr']) ha.le
    linarith only [h1,haeq,hκg]
  have he : s=1-((r : ℝ)-1)*a := by rw [haeq]
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hDg : 4*D < g^2 := by dsimp only [D]; nlinarith only [hκ',hg2,hκg0]
  have hD64 : D ≤ 1/192 := by dsimp only [D]; linarith only [hκg]
  have hNr : r ≤ N := by exact_mod_cast hNR
  have hwp : 4194304*(r : ℝ)*3 ≤ W := by
    dsimp only [W]; rw [le_div_iff₀ hκg0]
    nlinarith only [mul_le_mul_of_nonneg_left hκg (by positivity : (0:ℝ) ≤ 4194304*(r : ℝ)*3)]
  have hW : 1024 ≤ W := by linarith only [hwp,hr']
  have h1 : 1 ≤ W := by linarith only [hW]
  have hDW : D*W=65536*r := by dsimp only [D,W]; field_simp; ring
  have haW : 4 ≤ a*W := by
    have hval : a*W*((r : ℝ)-1) = 1048576*r := by dsimp only [a,W]; field_simp; ring
    have haWpos : 0 < a*W := by positivity
    nlinarith only [hval,haWpos,hr']
  have hK : 1 ≤ K := by change 0 < 4*r*(m+1); positivity
  have hQW : W ≤ Q := by simpa [Q] using pow_le_pow_right₀ h1 hK
  have hKmul : K*(25*M)=100*M*r*(m+1) := by dsimp only [K]; ring
  have hQacc : (p.n : ℝ)*p.ε*Q^(25*M) < 1 := by dsimp only [Q]; rw [← pow_mul,hKmul]; exact hacc
  have hV1 : 1/Q^2+6*D ≤ (N : ℝ)*g^2/2 := by
    have hN2 : (2:ℝ) ≤ N := hr'.trans hNR
    have hQ2 : W ≤ Q^2 := hQW.trans (by nlinarith only [hQW,h1])
    have hWg : 4194304 ≤ W*g^2 := by
      have hval : W*g^2*κ = 4194304*r := by dsimp only [W]; field_simp
      nlinarith only [hval,hκ,hκ',hr',mul_pos (lt_of_lt_of_le zero_lt_one h1) hg2]
    have hinv : 1/Q^2 ≤ g^2/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hQ2 hg2.le,hWg]
    have hD6 : 6*D ≤ g^2/4 := by dsimp only [D]; nlinarith only [hκ',hg2,hκg0]
    nlinarith only [hinv,hD6,mul_le_mul_of_nonneg_right hN2 hg2.le]
  cases hx : List.finRange r with
  | nil =>
    have h := congrArg List.length hx
    simp at h; omega
  | cons i l =>
    have hn' : (i :: l).Nodup := hx ▸ List.nodup_finRange r
    have hlen : r=l.length+1 := by simpa using congrArg List.length hx
    have hf : (2*m+1)*l.length+1 ≤ K := by dsimp only [K]; nlinarith [Nat.zero_le (l.length*m)]
    have hFire := amplified ha.le hDpos.le h1 (by linarith : 1 ≤ a*W) (by linarith : 32 ≤ D*W)
      ((2*m+1)*l.length) K hf
    obtain ⟨I,hI⟩ := combined hn hr hNr i l hn' m hm hg ha ha' hs hs2 he hρ hfit hfit0 hDg
      (by linarith) (by linarith) hDpos M hM4 hM hV1 hγ hR hε h0
      (show 1024 ≤ Q by linarith) (show (r : ℝ)+2 ≤ Q by linarith)
      (haW.trans (mul_le_mul_of_nonneg_left hQW ha.le))
      (by nlinarith [mul_le_mul_of_nonneg_left hQW hDpos.le] : 4 ≤ D*Q) hFire
      (schedule_room m hm i l (by omega : l.length ≤ r) hr (by linarith : 8 ≤ W)) hQacc B hB
    exact ⟨I,by simpa only [show r-1=l.length by omega] using hI⟩

noncomputable def count (p : Params) (r : ℕ) : ℕ :=
  let c := (p.R/p.γ)^2
  let C := r+(p.n : ℝ)^2/(((p.n : ℝ)-r)^2-r)
  let q := min 1 (c-C)
  let M := max 4 ⌈4*c/((p.n : ℝ)-r)⌉₊
  if 2 ≤ r ∧ (r : ℝ) ≤ (p.n : ℝ)-r ∧ C < c then
    (⌊Real.log (1/(2*(p.n : ℝ)*p.ε))/(100*M*r*Real.log (2^22*r*c/q))⌋₊-1)^(r-1)
  else 0

set_option maxHeartbeats 1600000 in
lemma hard_at {p : Params} (P : Instance p) (hγ : 0 < p.γ) (hε : 0 < p.ε) (he : p.ε < Real.log 2)
    (η : ℝ) (hη : 0 < η) (r t : ℕ) (ht : t ≤ count p r) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have hzero (h : t=0) : ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) :=
    ⟨P,by simpa only [h,Function.iterate_zero_apply,loss_zero] using he⟩
  by_cases ht0 : t=0
  · exact hzero ht0
  obtain ⟨hR,_⟩ := rows_scaled P hγ
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let C₀ := r+(p.n : ℝ)^2/(((p.n : ℝ)-r)^2-r)
  let κ := min 1 (c-C₀)
  let W := 4194304*r*c/κ
  let w := (p.n : ℝ)*p.ε
  let L := Real.log (1/(2*w))
  let M := max 4 ⌈4*c/((p.n : ℝ)-r)⌉₊
  let C := 100*(M : ℝ)*(r : ℝ)*Real.log W
  let m := ⌊L/C⌋₊-1
  have hn' : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hg : 0 < g := div_pos hγ hR
  have hcg : c*g^2 = 1 := by dsimp only [c,g]; field_simp
  unfold count at ht
  dsimp only at ht
  split at ht
  next h =>
    obtain ⟨hr,hrN,hc⟩ := h
    rw [mul_assoc 2 (p.n : ℝ) p.ε,show (2:ℝ)^22 = 4194304 by norm_num] at ht
    change t ≤ m^(r-1) at ht
    change C₀ < c at hc
    have hκ : 0 < κ := lt_min (by norm_num) (by linarith only [hc])
    have hκ' : κ ≤ 1 := min_le_left _ _
    have hκc : κ ≤ c-C₀ := min_le_right _ _
    have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
    have hrn : (r : ℝ) < p.n := by linarith only [hrN,hr']
    have hden : 0 ≤ ((p.n : ℝ)-r)^2-r := by nlinarith only [hrN,hr']
    have hCr : (r : ℝ) ≤ C₀ := by
      dsimp only [C₀]
      linarith only [div_nonneg (sq_nonneg (p.n : ℝ)) hden]
    have hc2 : 2 < c := by linarith only [hCr,hc,hr']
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
    have hWeq : W = 4194304*r/(κ*g^2) := by
      dsimp only [W]
      have hg2 : g^2 = 1/c := by field_simp; linarith
      rw [hg2]; field_simp
    have hW : 1 < W := by
      dsimp only [W]; rw [lt_div_iff₀ hκ]
      nlinarith only [mul_le_mul hr' hc2.le (by norm_num) (by linarith only [hr']),hκ']
    have hMpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hC : 0 < C := mul_pos (by positivity) (Real.log_pos hW)
    have hF : 0 < ⌊L/C⌋₊ := by dsimp only [m] at hm; omega
    have hf := Nat.floor_le ((Nat.floor_pos.mp hF).trans' (by norm_num : (0:ℝ) ≤ 1))
    have hm' : m+1 ≤ ⌊L/C⌋₊ := by dsimp only [m]; omega
    have hcost := (le_div_iff₀ hC).mp ((Nat.cast_le.mpr hm').trans hf)
    have hw : 0 < w := by dsimp [w]; positivity
    have heq : W^(100*M*r*(m+1)) ≤ 1/(2*w) := by
      apply (Real.log_le_log_iff (pow_pos (by linarith) _) (by positivity)).mp
      rw [Real.log_pow]; push_cast
      change _ ≤ L
      dsimp only [C] at hcost
      push_cast at hcost; linarith only [hcost]
    have hac : w*W^(100*M*r*(m+1)) < 1 := by
      have hh := (le_div_iff₀ (by positivity)).mp heq
      nlinarith only [hh]
    let B := η*p.R^2/(p.n : ℝ)
    have hBp : 0 < B := by dsimp [B]; positivity
    have hη' : B*(p.n : ℝ)/p.R^2=η := by dsimp only [B]; field_simp
    have hgeo : g^2*((r : ℝ)+((N : ℝ)+r)^2/((N : ℝ)^2-r)+κ) ≤ 1 := by
      rw [hNcast,sub_add_cancel]
      have : C₀+κ ≤ c := by linarith only [hκc]
      have h := mul_le_mul_of_nonneg_left this (sq_nonneg g)
      dsimp only [C₀] at h
      linarith only [h,hcg]
    have hM4 : 4 ≤ M := le_max_left _ _
    have hNpos : (0:ℝ) < (p.n : ℝ)-r := by linarith only [hrN,hr']
    have hMg : 4 ≤ (M : ℝ)*((N : ℝ)*g^2) := by
      rw [hNcast]
      have h1 : 4*c/((p.n : ℝ)-r) ≤ M :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 4 _))
      rw [div_le_iff₀ hNpos] at h1
      nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg g),hcg]
    obtain ⟨I,hI⟩ := hard (N := N) hh hr hg hκ hκ' hgeo (by rw [hNcast]; exact hrN) M hM4 hMg
      (by dsimp only [g]; field_simp) hR hε he m hm (by rw [← hWeq]; exact hac) B hBp
    exact ⟨I,by simpa only [hη'] using hI t ht⟩
  next _ => exact hzero (by omega)

noncomputable def exactOracle {p : Params} (D : Instance p) : Oracle (Point p) (Point p × Bool) where
  answer _ q _ := answer D.val q.2

lemma misses {p : Params} (D : Instance p) (η : ℝ) (b : Fin 1 → ℕ)
    (hf : p.ε < loss D.val ((stoppedStep D.val η)^[b 0] 0)) :
    let O := exactOracle D
    let A := gd p η
    let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
    ¬ spec.successful p D out ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ := by
  have hb : b = fun _ => b 0 := funext fun i => by fin_cases i; rfl
  have hO : spec.admissible p D (exactOracle D) := fun _ _ _ => rfl
  dsimp only
  intro hh
  change ∀ᵐ s ∂((gd p η).law : Measure _).prod ((exactOracle D).law : Measure _),
    loss D.val (execute (exactOracle D) (gd p η) b s.1 s.2) ≤ p.ε at hh
  obtain ⟨s,hs⟩ := hh.exists
  change loss D.val (execute (exactOracle D) (gd p η) b s.1 s.2) ≤ p.ε at hs
  rw [hb] at hs
  have he := congrArg (loss D.val) (execute_stopped p D η _ hO (b 0) s.1 s.2)
  exact hf.not_ge (he.symm.le.trans hs)

end LongTails.Proofs.SeparableLogisticStaircaseBudget
