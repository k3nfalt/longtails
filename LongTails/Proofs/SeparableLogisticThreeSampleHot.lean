import LongTails.Proofs.SeparableLogisticGuardedPath
import LongTails.Proofs.SeparableLogisticCorrectedTime
import LongTails.Proofs.SeparableLogisticThreeSampleModerate
import LongTails.Proofs.SeparableLogisticMixedData
import LongTails.Proofs.SeparableLogisticThreeSampleTime
import LongTails.Proofs.SeparableLogisticThreeSamplePhysical

namespace LongTails.Proofs.SeparableLogisticThreeSampleHot

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open SeparableLogisticMixedEpoch SeparableLogisticShiftedShape SeparableLogisticMixedStages
open SeparableLogisticShiftedCalibration SeparableLogisticMixedPivots SeparableLogisticMixedRows
open SeparableLogisticShiftedScale (frame)
open SeparableLogisticMixedData SeparableLogisticThreeSampleTime
open SeparableLogisticThreeSampleModerate (cutoff)

lemma hot {p : Params} (hn : (p.n:ℕ)=3) {B η c g D L : ℝ}
    (hc : 10^9≤c) (hR : 0<p.R) (hg : 0<g) (hγ : p.R*g=p.γ) (norm : c*g^2=1)
    (bp : 0<B) (stepSize : 3*B=η*p.R^2) (big : cutoff c D L≤B) (risk : 6*c*p.ε<Real.exp (-D/256))
    (deep : 16384≤D) (dl : D≤L) (accuracy : 2*Real.log c+Real.log D+Real.log L+240+D/256≤L) (T : ℕ) (cap : (T:ℝ)≤c^2*D/2^40) :
    ∃ I : Instance p,∀ j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  have cp : 0<c := by linarith only [hc]
  obtain ⟨J,hnn,lo,hi⟩ := SeparableLogisticShiftedScale.select_size hc
  let N : ℤ := 2*(J:ℤ)+1
  have castN : (N:ℝ)=2*(J:ℝ)+1 := by dsimp only [N];push_cast;ring
  rw [←castN] at hnn lo hi
  let δ := 1/(107*(N:ℝ)+1)
  let r := 1/(c-2/δ)
  let v := (N:ℝ)/2
  have S : Scale δ r v := SeparableLogisticShiftedShape.scale hnn lo hi
  have δpos := S.pos
  have tiny := S.tiny
  have cl : 4520/1000≤c*δ := by simpa only [δ,one_div,div_eq_mul_inv,one_mul] using lo
  have cu : c*δ≤4524/1000 := by simpa only [δ,one_div,div_eq_mul_inv,one_mul] using hi
  have ld : -Real.log δ≤Real.log c := by
    have q := Real.log_nonneg (by linarith only [cl] : 1≤c*δ)
    rw [Real.log_mul cp.ne' δpos.ne'] at q;linarith only [q]
  have c1 : 1≤c := by linarith only [hc]
  have hnI : (100000:ℤ)≤N := by exact_mod_cast hnn
  have good : SeparableLogisticMixedBurn.Good N ⟨-1,1,1⟩ := by
    refine ⟨by decide,le_rfl,by change 1≤N;omega,le_rfl,?_,⟨J,?_⟩,⟨0,by decide⟩,by intro h;contradiction⟩
    · change 1-1≤6*N;omega
    · change 1=N-2*(J:ℤ);dsimp only [N];ring
  obtain ⟨b,prefixCap,term,live⟩ := SeparableLogisticPivotActions.choice (show 2≤N by omega) _ good
  let P := pairs δ D
  let K := epochs δ
  let J₀ := SeparableLogisticPivotClock.length b K P
  let word := SeparableLogisticClockAddress.stream (K:=K) (P:=P) N b
  let loc := SeparableLogisticPivotClock.slot (K:=K) (P:=P) b
  let τ := noise δ D
  let ξ := SeparableLogisticCorrectedTime.tolerance τ J₀
  have castB : (b:ℤ)≤24*N+10 := by dsimp only [SeparableLogisticMixedBurn.rank] at prefixCap;omega
  have jcap := SeparableLogisticCorrectedTime.count δpos tiny deep hnn
    (by dsimp only [δ];field_simp [show 107*(N:ℝ)+1≠0 by linarith only [hnn]])
    (by linarith only [cl] : 4≤c*δ) (by exact_mod_cast castB : (b:ℝ)≤24*(N:ℝ)+10)
  obtain ⟨tim,_,xp,res,tu,logit,heat,box,lip,err,_,smallXi⟩ :=
    SeparableLogisticCorrectedTime.resources δpos tiny c1 ld deep dl accuracy big J₀ jcap
  obtain ⟨w,e,M⟩ := SeparableLogisticCorrectedTrace.exists_matched S tim (fun j : Fin J₀ => word j) loc
    bp xp res tu logit heat box lip
  let f := frame δ r w.β w.κ
  let m := lower δ (pairs δ D)
  have C := (S.bounds M.box.1 M.box.2.1).1
  have a : f.a∈Set.Ico (0:ℝ) 1 := by change 0≤1-δ ∧ 1-δ<1;constructor <;> linarith only [tiny,δpos]
  have b : 0≤f.b := by linarith only [C.first.1]
  have k : 0≤f.k := by linarith only [C.multiple.1]
  have hm : 0≤f.m := δpos.le.trans C.m_range.1
  have den : 0<c-2/δ := by rw [sub_pos,div_lt_iff₀ δpos];linarith only [cl]
  let y := 1+f.b+f.k*(1+f.a)
  have yp : 0<y := by dsimp only [y];positivity [a.1]
  have se : f.s=r*y^2 := rfl
  have rs : 0<r := one_div_pos.mpr den
  have hs : 0<f.s := se ▸ mul_pos rs (sq_pos_of_pos yp)
  have dist : 2/(1-f.a)+y^2/f.s=c := by
    change 2/(1-(1-δ))+y^2/f.s=c
    rw [show 1-(1-δ)=δ by ring,se]
    dsimp only [r]
    field_simp [δpos.ne',den.ne',yp.ne']
    ring
  have data := exact_data hn f a b k hm hs C.diag.2 hg hR hγ (dist ▸ norm)
  have posK : 0<epochs δ := by
    by_contra! zero
    have e : epochs δ=0 := by omega
    have low := (SeparableLogisticThreeSampleTime.rounds δpos tiny).1
    rw [e] at low
    norm_num at low
  have W := SeparableLogisticGuardedPath.complete hnI term live S tim posK w e M
  have epochLow : 1/2^21≤(epochs δ:ℝ)*δ := (SeparableLogisticThreeSampleTime.rounds δpos tiny).1
  have pairLow := (SeparableLogisticThreeSampleTime.depth δpos tiny deep).2.2
  have massLen := mul_le_mul epochLow pairLow (by linarith only [deep] : 0≤D)
    (mul_nonneg (Nat.cast_nonneg (epochs δ)) δpos.le)
  have csq := mul_self_le_mul_self (mul_nonneg cp.le δpos.le) (show c*δ≤5 by linarith only [cu])
  have dur : (T:ℝ)<(epochs δ:ℝ)*(2*(pairs δ D:ℝ)+3)+1 := by
    apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos δpos)).mp
    nlinarith only [mul_le_mul_of_nonneg_right cap (sq_nonneg δ),massLen,
      mul_le_mul_of_nonneg_right csq (by linarith only [deep] : 0≤D),
      sq_pos_of_pos δpos,mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (epochs δ) (α:=ℝ))]
  have dur' : T<epochs δ*(2*pairs δ D+3)+1 := by exact_mod_cast dur
  have absG (i j : Fin 3) : |gram f i j|≤1 := by
    have ab : |f.a|≤1 := abs_le.mpr ⟨by linarith only [a.1],a.2.le⟩
    have bb := abs_of_nonneg b
    have dd : |f.d|≤1 := abs_le.mpr ⟨by linarith only [C.gap.2,C.first.1],by linarith only [C.gap.1,C.first.2]⟩
    have zz : |f.z|≤1 := abs_le.mpr ⟨by linarith only [C.diag.1],C.diag.2⟩
    have ub : f.b≤1 := C.first.2
    fin_cases i <;> fin_cases j <;> simp [gram,ab,bb,ub,dd,zz]
  have drop : 3*p.ε<m-ξ := by
    have low := (depth δpos tiny deep).1
    change Real.exp (-D/256)≤tail δ D at low
    have mp : 0<tail δ D := (Real.exp_pos _).trans_le low
    change ξ≤m/2 at smallXi
    have eq : m=tail δ D*δ/3 := rfl
    have bound : Real.exp (-D/256)≤c*m := by
      rw [eq];nlinarith only [mul_le_mul_of_nonneg_right cl mp.le,low,mp]
    have comp : 6*p.ε<m := (mul_lt_mul_iff_left₀ cp).mp (by linarith only [risk,bound])
    linarith only [comp,smallXi]
  have len : T<J₀ := by
    dsimp only [J₀,SeparableLogisticPivotClock.length,SeparableLogisticPivotClock.width,K,P];omega
  refine ⟨⟨_,data⟩,SeparableLogisticThreeSamplePhysical.execution hn hm hs.le hR stepSize drop len ?_⟩
  intro X zero step
  exact SeparableLogisticGuardedRun.exact M W absG xp.le err
    (fun s a => (SeparableLogisticClockAddress.named N s a).1)
    (fun s a => (SeparableLogisticClockAddress.named N s a).2) X zero step

end LongTails.Proofs.SeparableLogisticThreeSampleHot
