import LongTails.Proofs.SeparableLogisticModerateScale

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticTwoTypeHorizon
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticModerateHorizon
open LongTails.Proofs.SeparableLogisticModerateScale

namespace LongTails.Proofs.SeparableLogisticModerateBridge

lemma tune (k : ℕ) {g b B : ℝ} (hg : 0<g) (hb : 0<b) (hgb : g≤b)
    (hunit : g^2+b^2=1) (hB : 0<B) (hneg : 1≤(k:ℝ)*(1-2*g^2)) :
    ∃ s : ℝ,0<s ∧ s≤b ∧ g^2-b*s≤0 ∧ g^2+s^2≤1 ∧
      B*(g^2+s^2+k*(g^2-b*s))/2=Real.log (1+B*(g^2+s^2)/2) := by
  let lo := g^2/b
  let f := fun s : ℝ => B*(g^2+s^2+k*(g^2-b*s))/2-Real.log (1+B*(g^2+s^2)/2)
  have hp : 0<lo := div_pos (sq_pos_of_pos hg) hb
  have hh : lo≤b := (div_le_iff₀ hb).mpr (by nlinarith only [pow_le_pow_left₀ hg.le hgb 2])
  have eq : g^2-b*lo=0 := by dsimp only [lo];field_simp;ring
  have lf : 0≤f lo := by
    dsimp only [f]
    rw [eq,mul_zero,add_zero]
    have hh := Real.log_le_sub_one_of_pos (show 0<1+B*(g^2+lo^2)/2 by positivity)
    linarith
  have rf : f b≤0 := by
    dsimp only [f]
    rw [hunit]
    have hr : g^2-b*b= -(1-2*g^2) := by nlinarith only [hunit]
    have hz := mul_nonpos_of_nonneg_of_nonpos hB.le (show 1+(k:ℝ)*(g^2-b*b)≤0 by rw [hr,mul_neg];linarith)
    linarith only [hz,Real.log_nonneg (show 1≤1+B*1/2 by linarith)]
  have cont : Continuous f := by
    unfold f
    refine (by fun_prop : Continuous (fun s : ℝ => B*(g^2+s^2+k*(g^2-b*s))/2)).sub ?_
    exact (by fun_prop : Continuous (fun s : ℝ => 1+B*(g^2+s^2)/2)).log (fun t => ne_of_gt (by positivity))
  obtain ⟨s,hs,hf⟩ := intermediate_value_Icc' hh cont.continuousOn (show 0 ∈ Set.Icc (f b) (f lo) from ⟨rf,lf⟩)
  have hs' := hp.trans_le hs.1
  refine ⟨s,hs',hs.2,?_,?_,sub_eq_zero.mp hf⟩
  · nlinarith only [eq,mul_le_mul_of_nonneg_left hs.1 hb.le]
  · nlinarith only [hunit,pow_le_pow_left₀ hs'.le hs.2 2]

lemma tuned {p : Params} {k : ℕ} (hk : 2≤k) (hn : k+1=(p.n : ℕ)) {g b B : ℝ}
    (hg : 0<g) (hb : 0<b) (hgb : g≤b) (hunit : g^2+b^2=1) (hneg : 1≤(k:ℝ)*(1-2*g^2))
    (hR : 0<p.R) (hγ : p.R*g=p.γ) (hB : 0<B)
    (hε : 0<p.ε) (he : p.ε<Real.log 2) (T : ℕ)
    (hghost : T*(B*k*Real.exp (-(B*k/8)))≤1)
    (hroom : Real.log (1+T*(Real.exp 6-1))≤B*k/8)
    (hT : ((p.n:ℝ)*p.ε)*(1+(1+B)*(1+T*(Real.exp 6-1)))<1) :
    ∃ I : Instance p,∀ j≤T,p.ε< loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  obtain ⟨s,hs,hsb,hc,hd',hZ⟩ := tune k hg hb hgb hunit hB hneg
  let c := g^2-b*s
  let d := g^2+s^2
  let A := B*(k+c)/2
  let X := 1+B*d/2
  have hd : 0<d := by dsimp only [d];positivity
  have hX : 1≤X := by dsimp only [X];linarith only [mul_pos hB hd]
  have hXr : X≤1+B := by dsimp only [X,d];nlinarith only [mul_le_mul_of_nonneg_left hd' hB.le,hB]
  have hβ : B*(d+k*c)/2=Real.log X := hZ
  have hcd' : 0≤d+k*c := by by_contra! h;nlinarith only [hβ,Real.log_nonneg hX,mul_neg_of_pos_of_neg hB h]
  have hk' : 2≤(k:ℝ) := by exact_mod_cast hk
  have hc' : c≤0 := hc
  have hcd : -c≤d := by nlinarith only [hcd',mul_le_mul_of_nonpos_right (show 1≤(k:ℝ) by linarith) hc']
  have hA : B*k/8≤A/2 := by dsimp only [A];nlinarith only [mul_le_mul_of_nonneg_left (show -((k:ℝ)/2)≤c by change d≤1 at hd';linarith only [hk',hcd,hd']) hB.le]
  have hZ' : B*(k*c+d)/2=Real.log X := by rwa [add_comm]
  let q := coeff B A (Real.log X) c d k
  have hslow := slow_path (X:=X) (A:=A) (c:=c) (d:=d) k T hB (by linarith) hX hd
    (by dsimp only [X];linarith) hc' hcd (by change d≤1 at hd';linarith only [hcd,hd'])
    (fun t => (q t).1) (fun t => (q t).2) rfl rfl (fun t => rfl) (fun t => rfl) (by apply le_trans _ hghost;gcongr) (hroom.trans hA)
  apply of_term (by omega : 0<k) hn hg hb hs hsb hunit hR hγ he T
  dsimp only
  change ∀ t<T,_ < Real.log (1+Real.exp (-(B*(k*c+d)/2+c*(coeff B A (B*(k*c+d)/2) c d k t).1+d*(coeff B A (B*(k*c+d)/2) c d k t).2)))
  rw [hZ']
  intro t ht
  apply risk_of_exp (hslow t ht.le) (by positivity)
  have hC : 0≤Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
  have htt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht.le : (t:ℝ)≤T) hC
  apply lt_of_le_of_lt _ hT
  gcongr

lemma uniform {p : Params} {k : ℕ} (hk : 2 ≤ k) (hn : k+1=(p.n : ℕ)) {g B H : ℝ}
    (hg : 0 < g) (hneg : 1 ≤ (k:ℝ)*(1-2*g^2)) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (hB : 0 < B) (hH : B ≤ H) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (T : ℕ)
    (h₁ : (p.n : ℝ)*p.ε*(2+T*(Real.exp 192*((T : ℝ)+1)^32)) < 1)
    (h₂ : (p.n : ℝ)*p.ε*(1+(1+H)*(1+T*(Real.exp 6-1))) < 1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/p.R^2))^[j] 0) := by
  let b := Real.sqrt (1-g^2)
  let U := (T : ℝ)+1
  let Z := 6+Real.log U
  have hU : 0 < U := by dsimp [U]; positivity
  have hU' : 1 ≤ U := by dsimp [U]; linarith [(Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
  have hk₂ : 2≤(k:ℝ) := by exact_mod_cast hk
  have hsq : g^2<1/2 := by by_contra! h;nlinarith only [hneg,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k : 0≤(k:ℝ)) (show 1-2*g^2≤0 by linarith only [h])]
  have hbr : b^2=1-g^2 := Real.sq_sqrt (by nlinarith)
  have hb : 1/2 ≤ b := by nlinarith [show 0 ≤ b from Real.sqrt_nonneg _]
  have hgb : g≤b := (sq_le_sq₀ hg.le (Real.sqrt_nonneg _)).mp (by linarith only [hsq,hbr])
  have hk' : 1 ≤ (k : ℝ) := by linarith
  have hlog := Real.log_nonneg hU'
  have hZ : 6 ≤ Z := by dsimp only [Z]; linarith
  by_cases hX : B*g^2 ≤ 16*Z
  · apply small (by omega) hn hg (by linarith : 0<b) hgb (by linarith) hR hγ hB hε he T
    apply lt_of_le_of_lt _ h₁
    have heq : Real.exp (32*Z)=Real.exp 192*U^32 := by
      dsimp only [Z]
      rw [show 32*(6+Real.log U)=192+32*Real.log U by ring,Real.exp_add]
      congr 1
      simpa using Real.exp_nat_mul (Real.log U) 32 |>.trans (by rw [Real.exp_log hU])
    have hh : Real.exp (2*B*g^2) ≤ Real.exp 192*U^32 := by
      rw [← heq]; apply Real.exp_le_exp.mpr; linarith
    gcongr
  · have hG : g^2 ≤ k := by linarith
    have hX' : 16*Z ≤ B*k := (le_of_not_ge hX).trans (mul_le_mul_of_nonneg_left hG hB.le)
    have hX₁ : 1 ≤ B*g^2 := by linarith
    have hC : 0 ≤ Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
    apply tuned hk hn hg (by linarith) hgb (by linarith only [hbr]) hneg hR hγ hB hε he T
    · have ht := tail (B*k)
      have hp := Real.exp_le_exp.mpr (show -(B*k/16) ≤ -Z by linarith)
      have hE : Real.exp (-Z)=(Real.exp 6)⁻¹/U := by
        dsimp only [Z]; rw [Real.exp_neg,Real.exp_add,Real.exp_log hU]; field_simp
      rw [hE] at hp
      have h16 : 16 ≤ Real.exp 6 := by
        have h := Real.add_one_le_exp (3:ℝ)
        rw [show (6:ℝ)=3+3 by norm_num,Real.exp_add]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by linarith : 4 ≤ Real.exp 3) 2]
      have hscale : 16*((Real.exp 6)⁻¹/U) ≤ 1/U := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hU.le
        rw [← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
        exact h16
      have hshort : B*k*Real.exp (-(B*k/8)) ≤ 1/U := ht.trans
        ((mul_le_mul_of_nonneg_left hp (by norm_num)).trans hscale)
      calc
        _ ≤ T*(1/U) := mul_le_mul_of_nonneg_left hshort (Nat.cast_nonneg T)
        _ ≤ 1 := by rw [mul_one_div,div_le_one hU]; dsimp only [U]; linarith
    · have hroom : 1+T*(Real.exp 6-1) ≤ U*Real.exp 6 := by
        dsimp only [U]; nlinarith [Real.add_one_le_exp (6:ℝ),(Nat.cast_nonneg T : 0 ≤ (T : ℝ))]
      have hh := Real.log_le_log (by positivity : 0 < 1+(T : ℝ)*(Real.exp 6-1)) hroom
      rw [Real.log_mul hU.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
      dsimp only [Z] at hX'; linarith
    · apply lt_of_le_of_lt _ h₂
      gcongr

lemma scaled {p : Params} {k : ℕ} (hk : 2 ≤ k) (hn : k+1=(p.n : ℕ)) {g B Q : ℝ}
    (hg : 0 < g) (hneg : 1 ≤ (k:ℝ)*(1-2*g^2)) (hR : 0 < p.R) (hγ : p.R*g=p.γ)
    (hB : 0 < B) (hQ : 1024 ≤ Q) (hlarge : B ≤ Q^8) (hε : 0 < p.ε) (h0 : p.ε < Real.log 2)
    (T : ℕ) (hTQ : (T:ℝ)+4 ≤ Q) (hacc : (p.n:ℝ)*p.ε*Q^100<1) :
    ∃ I : Instance p, ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0) := by
  let w := (p.n:ℝ)*p.ε
  have hw : 0 < w := by dsimp [w]; positivity
  have hq1 : 1 ≤ Q := by linarith
  have weaken {z : ℝ} (hz : z ≤ Q^100) : w*z < 1 := (mul_le_mul_of_nonneg_left hz hw.le).trans_lt hacc
  have hT : (T : ℝ) ≤ Q := by linarith
  have hU : (T : ℝ)+1 ≤ Q := by linarith
  have hExp6 : Real.exp 6 ≤ Q := by
    have h : Real.exp 6 = (Real.exp 1)^6 := by convert Real.exp_nat_mul 1 6 using 1; norm_num
    nlinarith only [h,pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 6,hQ]
  have hExp : Real.exp 192 ≤ Q^32 := by
    calc
      _ = (Real.exp 6)^32 := by convert Real.exp_nat_mul 6 32 using 1; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hExp6 32
  exact uniform hk hn hg hneg hR hγ hB hlarge hε h0 T (weaken (by
      calc
        _ ≤ 2+Q*(Q^32*Q^32) := by gcongr
        _ ≤ Q^100 := by
          have hpow := pow_le_pow_right₀ hq1 (show 66 ≤ 100 by decide)
          have hbase : 2 ≤ Q^65 := (show 2 ≤ Q by linarith).trans (by simpa using pow_le_pow_right₀ hq1 (show 1 ≤ 65 by decide))
          nlinarith only [hpow,hbase,mul_le_mul_of_nonneg_right (show 2 ≤ Q by linarith) (show 0 ≤ Q^65 by positivity)]))
    (weaken (by
      have hC : 0 ≤ Real.exp 6-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by norm_num))
      calc
        _ ≤ 1+(1+Q^8)*(1+Q*Q) := by gcongr; linarith
        _ ≤ Q^100 := by
          have hpow := pow_le_pow_right₀ hq1 (show 11 ≤ 100 by decide)
          have h₁ := pow_le_pow_right₀ hq1 (show 8 ≤ 10 by decide)
          have h₂ := one_le_pow₀ (n := 10) hq1
          nlinarith only [hpow,h₁,h₂,pow_le_pow_right₀ hq1 (show 2≤10 by decide),mul_le_mul_of_nonneg_right (show 6 ≤ Q by linarith) (show 0 ≤ Q^10 by positivity)]))

end LongTails.Proofs.SeparableLogisticModerateBridge
