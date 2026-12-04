import LongTails.Proofs.SeparableLogisticRepeatedHorizon
import LongTails.Proofs.SeparableLogisticModerateScale

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSchedule

namespace LongTails.Proofs.SeparableLogisticRepeatedScale

set_option maxHeartbeats 900000 in
lemma from_start {p : Params} {r k : ℕ} (hk : 0<k) (hn : r+k=(p.n : ℕ)) (hr : 2 ≤ r)
    (i : Fin r) (tail : List (Fin r)) (hnod : (i :: tail).Nodup) (m : ℕ) (hm : 0 < m)
    {s a g D Q : ℝ} (hg : 0 < g) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : 0 < s) (he : s=1-((r : ℝ)-1)*a) (hgap : 0<s-r*g^2)
    (J : ℕ)
    (hnJ : (p.n:ℝ)*J≤Q)
    (hD : 2*D ≤ (p.n:ℝ)*g^2/2) (hD' : D ≤ 1/4) (hDpos : 0 < D) (hγ : p.R*g=p.γ) (hR : 0 < p.R)
    (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hQ : 1024 ≤ Q) (hrQ : (r : ℝ)+2 ≤ Q) (haQ : 4 ≤ a*Q) (hdQ : 4 ≤ D*Q)
    (hhQ : 2 ≤ ((p.n : ℝ)*g^2)*Q) (hfire : 32 ≤ a^((2*m+1)*tail.length)*D*Q)
    (hTQ : ((schedule m i tail).length : ℝ)+4 ≤ Q)
    (hacc : (p.n : ℝ)*p.ε*Q^100 < 1) (B : ℝ) (hB : 0 < B)
    (start : ∀ V : ℝ, 0<V → V≤1/Q →
      (p.n:ℝ)*J*Real.exp (-(B*(2*V)))≤min (2*V) (Real.exp (-(B*V))) →
      SeparableLogisticRepeatedHorizon.Starts (p:=p) r k J a g D B V)
    (hmoderate : B ≤ Q^8 → ∀ T : ℕ, (T:ℝ)+4 ≤ Q →
      ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0)) :
    ∃ I : Instance p, ∀ j ≤ m^tail.length, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let T := (schedule m i tail).length
  let w := (p.n : ℝ)*p.ε
  have hw : 0 < w := by dsimp only [w]; positivity
  have hq : 0 < Q := by linarith
  have hq1 : 1 ≤ Q := by linarith
  have hq2 : 1 ≤ Q^2 := one_le_pow₀ hq1
  have hlo : m^tail.length ≤ T := schedule_length m i tail
  change (T : ℝ)+4 ≤ Q at hTQ
  change w*Q^100 < 1 at hacc
  have weaken {z : ℝ} (hz : z ≤ Q^100) : w*z < 1 := (mul_le_mul_of_nonneg_left hz hw.le).trans_lt hacc
  by_cases hlarge : Q^8 ≤ B
  · let δ := 8/Q
    let V := 1/Q^2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ' : δ ≤ 1 := by dsimp only [δ]; rw [div_le_one hq]; linarith
    have hprod : δ*Q=8 := div_mul_cancel₀ 8 hq.ne'
    have hV : 0 < V := by dsimp [V]; positivity
    have hVprod : V*Q^2=1 := div_mul_cancel₀ _ (sq_pos_of_pos hq).ne'
    have hvq : V ≤ 1/Q := by dsimp only [V]; apply one_div_le_one_div_of_le hq; nlinarith
    have hv₁ : V ≤ (p.n : ℝ)*g^2/2 := by
      apply hvq.trans
      rw [div_le_iff₀ hq]; linarith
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
      have h := weaken (pow_one Q ▸ (pow_le_pow_right₀ hq1 (show 1 ≤ 100 by decide)))
      dsimp only [δ]; rw [div_div,lt_div_iff₀ (by positivity)]
      nlinarith
    have hW : Q^2≤B*V := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hq)).mp
      rw [mul_assoc B,hVprod,mul_one]
      exact (show Q^2*Q^2=Q^4 by ring).trans_le ((pow_le_pow_right₀ hq1 (show 4≤8 by decide)).trans hlarge)
    have hexp := Real.add_one_le_exp (B*V)
    have hsmallE : Real.exp (-(B*V))≤V := by
      rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) hV]
      change (1/Q^2)⁻¹≤_
      rw [one_div,inv_inv]
      linarith
    have hprefix : (p.n:ℝ)*J*Real.exp (-(B*(2*V)))≤Real.exp (-(B*V)) := by
      rw [show -(B*(2*V))= -(B*V) + -(B*V) by ring,Real.exp_add,← mul_assoc]
      apply (le_of_le_of_eq (mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le) (one_mul _))
      have hnj : (p.n:ℝ)*J≤Real.exp (B*V) := hnJ.trans (by
        nlinarith only [hW,hexp,mul_le_mul_of_nonneg_right hq1 hq.le])
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      exact hnj
    obtain ⟨I,hI⟩ := SeparableLogisticRepeatedHorizon.from_start hk hn hr i tail hnod m hm hg ha.le
      ha' hs he hgap J (start V hV hvq (le_min (hprefix.trans (by linarith only [hsmallE,hV])) hprefix))
      hD hD' hDpos hγ hR ((one_le_pow₀ hq1).trans hlarge) hδ hδ'
      (by apply (mul_le_mul_iff_left₀ hq).mp; nlinarith only [hprod,hfire]) hwδ h0 hrQ
      hprod.ge hdQ hV hv₁ hv₂ hbscale
      (htime.trans (le_min hvD (le_min hv₂ (le_min (by linarith) hv4))))
      (by rw [show Real.log (2/δ)/B=(2*Real.log (2/δ)/B)/2 by ring]; linarith [hvδ,hfirst])
    exact ⟨I,fun j hj => hI j (hj.trans hlo)⟩
  · obtain ⟨I,hI⟩ := hmoderate (le_of_not_ge hlarge) T hTQ
    exact ⟨I,fun j hj => hI j (hj.trans hlo)⟩

set_option maxHeartbeats 900000 in
lemma combined {p : Params} {r k : ℕ} (hk : 0<k) (hn : r+k=(p.n : ℕ)) (hr : 2 ≤ r)
    (i : Fin r) (tail : List (Fin r)) (hnod : (i :: tail).Nodup) (m : ℕ) (hm : 0 < m)
    {s a g D Q : ℝ} (hg : 0 < g) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : 0 < s) (he : s=1-((r : ℝ)-1)*a) (hgap : 0<s-r*g^2)
    (J : ℕ) (U L : ℝ) (hU : U=2*(J:ℝ)+1)
    (hL : L=g^2+r*(g^2+s/(U*k))^2/(s-r*g^2)) (hcap : L≤1)
    (hwarm : 0<J → 4*D≤s ∧ 8*U≤s*Q ∧ 2*r*D/(U*k)+8/Q≤r*s/(U*k)-k*(U-2)*L)
    (hnJ : (p.n:ℝ)*J≤Q)
    (hD : 2*D ≤ (p.n:ℝ)*g^2/2) (hDs : 2*D ≤ s) (hD' : D ≤ 1/4) (hDpos : 0 < D) (hγ : p.R*g=p.γ) (hR : 0 < p.R)
    (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hQ : 1024 ≤ Q) (hrQ : (r : ℝ)+2 ≤ Q) (haQ : 4 ≤ a*Q) (hdQ : 4 ≤ D*Q)
    (hhQ : 2 ≤ ((p.n : ℝ)*g^2)*Q) (hfire : 32 ≤ a^((2*m+1)*tail.length)*D*Q)
    (hTQ : ((schedule m i tail).length : ℝ)+4 ≤ Q)
    (hacc : (p.n : ℝ)*p.ε*Q^100 < 1) (B : ℝ) (hB : 0 < B)
    (hmoderate : B ≤ Q^8 → ∀ T : ℕ, (T:ℝ)+4 ≤ Q →
      ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0)) :
    ∃ I : Instance p, ∀ j ≤ m^tail.length, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  apply from_start hk hn hr i tail hnod m hm hg ha ha' hs he hgap J hnJ hD hD' hDpos hγ hR hε h0 hQ hrQ
    haQ hdQ hhQ hfire hTQ hacc B hB _ hmoderate
  intro V hV hvq hstart
  have hq : 0<Q := by linarith
  have hUpos : 0<U := by rw [hU]; positivity
  have hlaunch (hj : 0<J) : 4*D≤s ∧ 8*V*U≤s ∧
      2*r*D/(U*k)+8*V≤r*s/(U*k)-k*(U-2)*L := by
    obtain ⟨hd,hu,hl⟩ := hwarm hj
    refine ⟨hd,?_,?_⟩
    · have hh := (div_le_iff₀ hq).mpr hu
      nlinarith only [hh,mul_le_mul_of_nonneg_right hvq hUpos.le,show 8*U/Q=8*(1/Q)*U by ring]
    · exact le_trans (by linarith only [hvq,show 8/Q=8*(1/Q) by ring]) hl
  have hrr : 2≤(r:ℝ) := by exact_mod_cast hr
  apply SeparableLogisticRepeatedHorizon.hot_start hk ha.le he hgap _ hU hL hcap hlaunch hstart hDs hB hV
  nlinarith only [he,mul_nonneg (show 0≤(r:ℝ)-1 by linarith) ha.le]

end LongTails.Proofs.SeparableLogisticRepeatedScale
