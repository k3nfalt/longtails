import LongTails.Proofs.SeparableLogisticSimplexHorizon
import LongTails.Proofs.SeparableLogisticModerateScale

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticSchedule

namespace LongTails.Proofs.SeparableLogisticFiniteWitness

lemma schedule_upper {ι : Type*} (m : ℕ) (hm : 0 < m) (i : ι) (l : List ι) :
    (schedule m i l).length ≤ (2*m)^l.length := by
  induction l generalizing i with
  | nil => simp [schedule]
  | cons j t ih =>
    simp only [schedule,length_repeats,List.length_cons,pow_succ]
    have hh := ih j
    have hpos : 1 ≤ (2*m)^t.length := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left m hh,Nat.mul_le_mul_left m hpos]

set_option maxHeartbeats 900000 in
lemma combined {p : Params} {r : ℕ} (hn : r+1=(p.n : ℕ)) (hr : 2 ≤ r)
    (i : Fin r) (tail : List (Fin r)) (hnod : (i :: tail).Nodup) (m : ℕ) (hm : 0 < m)
    {s a g D Q : ℝ} (hg : 0 < g) (hg' : g ≤ 1/8) (ha : 0 < a) (ha' : a ≤ 1)
    (hs : 0 < s) (he : s=1-((r : ℝ)-1)*a) (hnorm : (r : ℝ)*s=1/4)
    (hgeom : (r : ℝ)*g^2 ≤ s/6) (hD : D ≤ ((r : ℝ)*g^2/s)/4096)
    (hDs : D ≤ s/8) (hD' : D ≤ 1/64) (hDpos : 0 < D) (hγ : p.R*g=p.γ) (hR : 0 < p.R)
    (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (hQ : 1024 ≤ Q) (hrQ : (r : ℝ)+2 ≤ Q) (haQ : 4 ≤ a*Q) (hdQ : 4 ≤ D*Q)
    (hhQ : 128 ≤ ((r : ℝ)*g^2/s)*Q) (hfire : 32 ≤ a^((2*m+1)*tail.length)*D*Q)
    (hTQ : ((schedule m i tail).length : ℝ)+4 ≤ Q)
    (hacc : (p.n : ℝ)*p.ε*Q^100 < 1) (B : ℝ) (hB : 0 < B) :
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
    have hv₁ : V ≤ (r : ℝ)*g^2/s/128 := by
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
    obtain ⟨I,hI⟩ := SeparableLogisticSimplexHorizon.horizon hn hr i tail hnod m hm hg hg' ha.le
      ha' hs he hnorm hgeom hD hDs hD' hDpos hγ hR ((one_le_pow₀ hq1).trans hlarge) hδ hδ'
      (by apply (mul_le_mul_iff_left₀ hq).mp; nlinarith only [hprod,hfire]) hwδ h0 hrQ
      hprod.ge hdQ hV hv₁ hv₂ hbscale
      (htime.trans (le_min hvD (le_min hv₂ (le_min (by linarith) hv4))))
      (by rw [show Real.log (2/δ)/B=(2*Real.log (2/δ)/B)/2 by ring]; linarith [hvδ,hfirst])
    exact ⟨I,fun j hj => hI j (hj.trans hlo)⟩
  · have hT : (T : ℝ) ≤ Q := by linarith
    have hU : (T : ℝ)+1 ≤ Q := by linarith
    have hExp6 : Real.exp 6 ≤ Q := by
      have h : Real.exp 6 = (Real.exp 1)^6 := by convert Real.exp_nat_mul 1 6 using 1; norm_num
      nlinarith only [h,pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6,hQ]
    have hExp : Real.exp 192 ≤ Q^32 := by
      calc
        _ = (Real.exp 6)^32 := by convert Real.exp_nat_mul 6 32 using 1; norm_num
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hExp6 32
    obtain ⟨I,hI⟩ := SeparableLogisticModerateScale.uniform (by omega : 0 < r) hn hg hg' hR hγ hB
      (le_of_not_ge hlarge) hε h0 T (weaken (by
        calc
          _ ≤ 2+Q*(Q^32*Q^32) := by gcongr
          _ ≤ Q^100 := by
            have hpow := pow_le_pow_right₀ hq1 (show 66 ≤ 100 by decide)
            have hbase : 2 ≤ Q^65 := (show 2 ≤ Q by linarith).trans (by simpa using pow_le_pow_right₀ hq1 (show 1 ≤ 65 by decide))
            nlinarith only [hpow,hbase,mul_le_mul_of_nonneg_right (show 2 ≤ Q by linarith) (show 0 ≤ Q^65 by positivity)]))
      (weaken (by
        have hC : 0 ≤ Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
        calc
          _ ≤ 1+Q^8*(1+Q*Q) := by gcongr; linarith
          _ ≤ Q^100 := by
            have hpow := pow_le_pow_right₀ hq1 (show 11 ≤ 100 by decide)
            have h₁ := pow_le_pow_right₀ hq1 (show 8 ≤ 10 by decide)
            have h₂ := one_le_pow₀ (n := 10) hq1
            nlinarith only [hpow,h₁,h₂,mul_le_mul_of_nonneg_right (show 3 ≤ Q by linarith) (show 0 ≤ Q^10 by positivity)]))
    exact ⟨I,fun j hj => hI j (hj.trans hlo)⟩

end LongTails.Proofs.SeparableLogisticFiniteWitness
