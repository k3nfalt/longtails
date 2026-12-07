import LongTails.Proofs.SeparableLogisticDimer.LargeMargin
import LongTails.Proofs.SeparableLogisticDimer.Result

namespace LongTails.Proofs.SeparableLogisticDimer

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate Real
open LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison (directLog)

lemma upperCap (p:Params):SeparableLogisticLossGD.budget p (0:Fin 1)≤commonCap p.n ((p.R/p.γ)^2) p.ε:=by
  unfold SeparableLogisticLossGD.budget
  apply le_trans (min_le_right ..)
  apply le_trans (min_le_right ..)
  apply le_trans ((LongTails.Proofs.SeparableLogisticFiniteFace.rendered p).le.trans (LongTails.Proofs.SeparableLogisticFiniteFace.oldCap p))
  dsimp only [commonCap,LongTails.Algorithms.SeparableLogisticIntervalChoice.cap]
  omega

lemma lowerCap (p:Params):allowance p≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  unfold SeparableLogisticLossGDLowerBound.budget
  exact ((((le_max_left _ _).trans (le_max_right ..)).trans (le_max_left ..)).trans (le_max_right ..)).trans (le_max_left ..)

lemma exactShapeLower (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let u:=min n c
    let S:=log (1/(n*p.ε))/12
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    64≤c → 1+log n+wanted u c S≤10^8*log (1+D):=by
  intro n c u S D cm
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have up:1≤u:=le_min (by linarith only [nr]) (by linarith only [cm])
  have uc:u≤c:=min_le_right ..
  have cp:0<c:=by linarith only [cm]
  have lc:=log_nonneg (show 1≤c by linarith only [cm])
  have d1:1≤D:=by dsimp only [D];exact_mod_cast Sample.floorOne p n5 ep prec (by linarith only [cm])
  have fg:=log_le_log (by norm_num:0<(2:ℝ)) (show 2≤1+D by linarith only [d1])
  have lg:log (D+5)≤3*log (1+D):=by
    have h:=log_le_log (by linarith only [d1]:0<D+5) (show D+5≤(1+D)^3 by nlinarith only [d1,mul_nonneg (by linarith only [d1]:0≤D-1) (sq_nonneg (D+1)),sq_nonneg (D-1)])
    rw [log_pow] at h;norm_num at h;exact h
  have prod:=Sample.productLog p n5 ep rp gp prec (by linarith only [cm])
  change log n+log c≤18000*log 2+log (1+D) at prod
  have nl:=log_nonneg (show 1≤n by linarith only [nr])
  by_cases warm:2048*(1+log (256*c))≤S
  · have l256:=log_le_log cp (show c≤256*c by linarith only [cp])
    have ss:1024*(1+log c)≤S:=by linarith only [warm,l256,lc]
    by_cases big:1024≤u
    · have hv:=lowerCap p
      change (if 1024≤u ∧ 2048*(1+log (256*c))≤S then horizon u c S else 0)≤_ at hv
      rw [ite_eq_left ⟨big,warm⟩] at hv
      have v:(horizon u c S:ℝ)≤D:=by dsimp only [D];exact_mod_cast hv
      have b:=log_le_log (by positivity:0<(horizon u c S:ℝ)+5) (show (horizon u c S:ℝ)+5≤D+5 by linarith only [v])
      linarith only [gain big uc warm,b,prod,lc,lg,fg,log_two_gt_d9]
    · have small:=tinyWanted (S:=S) up uc (le_of_not_ge big) (by linarith only [ss,lc])
      have r:=oneRank p n5 cm ss
      change log (c*S)≤8+log (D+5) at r
      linarith only [small,r,prod,lc,lg,fg,log_two_gt_d9]
  · have cool:=lt_of_not_ge warm
    rw [log_mul (by norm_num) cp.ne',show log 256=8*log 2 by rw [show (256:ℝ)=2^8 by norm_num,log_pow];norm_num] at cool
    have w:wanted u c S≤S:=min_le_left ..
    linarith only [w,cool,prod,nl,lc,fg,log_two_gt_d9,log_two_lt_d9]

lemma magnitude (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let u:=min n c
    let S:=log (1/(n*p.ε))/12
    let A:=log n+min S (u*(1+log (c/u)+log (1+S/u)))
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    64≤c → c≤1/sqrt p.ε → A≤10^8*log (1+D) ∧ log (1+U)≤64*A:=by
  intro n c u S A U D cm hc
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have np:0<n:=by linarith only [nr]
  have cp:0<c:=by linarith only [cm]
  have up:1≤u:=le_min (by linarith only [nr]) (by linarith only [cm])
  have up':0<u:=zero_lt_one.trans_le up
  have ns:log n≤12*S:=by
    have nf:n≤1/(n*p.ε):=by apply (le_div_iff₀ (mul_pos np ep)).mpr;change n^2*p.ε<1 at prec;nlinarith only [prec]
    have h:=log_le_log np nf
    dsimp only [S];linarith only [h]
  have l2:=log_le_log (by norm_num:0<(2:ℝ)) (by linarith only [nr]:2≤n)
  have s0:0≤S:=by linarith only [ns,l2,log_two_gt_d9]
  have w:0≤wanted u c S:=by
    apply le_min s0
    apply mul_nonneg up'.le
    linarith only [log_nonneg ((one_le_div up').mpr (show u≤c from min_le_right ..)),log_nonneg (show 1≤1+S/u by linarith only [div_nonneg s0 up'.le])]
  change log n+wanted u c S≤_ ∧ _≤64*(log n+wanted u c S)
  constructor
  · have lower:=exactShapeLower p n5 ep rp gp prec cm
    change 1+log n+wanted u c S≤10^8*log (1+D) at lower
    linarith only [lower]
  · rcases le_total c n with left|right
    · have upper:=sampleShape p ep prec cm left
      change log (1+U)≤42+2*log n+48*wanted c c S at upper
      rw [show u=c from min_eq_right left] at w ⊢
      linarith only [upper,w,l2,log_two_gt_d9]
    · rw [show u=n from min_eq_left right]
      have ne:n*p.ε≤1:=by
        change n^2*p.ε<1 at prec
        nlinarith only [prec,mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [nr,sq_nonneg (n-1)]) ep.le]
      have rel:log (1/sqrt p.ε)=6*S+log n/2:=by
        dsimp only [S];rw [one_div,log_inv,log_sqrt ep.le,one_div,log_inv,log_mul np.ne' ep.ne'];ring
      have logs:=log_le_log cp hc
      rw [rel] at logs
      have direct:=directLog p ep ne right
      change log (1+U)≤40+2*log c+12*S at direct
      have packed:=commonPriceControlled p.n nr right ep prec (show S=log (1/((p.n:ℝ)*p.ε))/12 from rfl) (by linarith only [logs,ns])
      have held:(U:ℝ)≤(commonCap p.n c p.ε:ℝ):=by dsimp only [U];exact_mod_cast upperCap p
      have u0:0≤U:=Nat.cast_nonneg _
      have inc:=log_le_log (by linarith only [u0]:0<1+U) (show 1+U≤1+(commonCap p.n c p.ε:ℝ) by linarith only [held])
      change log (1+(commonCap p.n c p.ε:ℝ))≤64*n*(1+log (c/n)+log (1+S/n)) at packed
      rcases min_cases S (n*(1+log (c/n)+log (1+S/n))) with ⟨eq,_⟩|⟨eq,_⟩
      · rw [wanted,eq];linarith only [direct,logs,l2,log_two_gt_d9,s0]
      · rw [wanted,eq];nlinarith only [inc,packed,l2,log_two_gt_d9]

lemma power (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1)
    (large:64≤(p.R/p.γ)^2)(small:(p.R/p.γ)^2≤1/sqrt p.ε):
    log (1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))≤
      10^10*log (1+(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)):=by
  obtain ⟨lower,upper⟩:=magnitude p n5 ep rp gp prec large small
  have ds : 0≤log (1+(SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ)) :=
    log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) (SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)); linarith)
  linarith only [lower,upper,ds]

end LongTails.Proofs.SeparableLogisticDimer
