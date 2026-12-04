import LongTails.Proofs.SeparableLogisticFiniteWitness
import LongTails.Proofs.SeparableLogisticFourSeedBurn
import LongTails.Proofs.SeparableLogisticFourSeedCount
import LongTails.Proofs.SeparableLogisticRepeatedScale
import LongTails.Proofs.SeparableLogisticModerateBridge
open LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution LongTails.Proofs.SeparableLogisticSchedule
open LongTails.Proofs.SeparableLogisticFourSeedGeometry LongTails.Proofs.SeparableLogisticFourSeedCount

namespace LongTails.Proofs.SeparableLogisticFourSeedHard
noncomputable section
theorem capped {p : Params} (P : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε)
    (he : p.ε<Real.log 2) (n4 : (p.n:ℕ)=4)
    (cl : 7<(p.R/p.γ)^2) (cu : (p.R/p.γ)^2≤10) (η : ℝ) (ηp : 0<η) :
    let a:=min (((p.R/p.γ)^2-7)/64) (1/32)
    let m:=⌊Real.log (1/p.ε)/(2000*Real.log (1/a))⌋₊
    ∃I : Instance p,∀t≤m,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let a:=min ((c-7)/64) (1/32)
  let m:=⌊Real.log (1/p.ε)/(2000*Real.log (1/a))⌋₊
  change ∃I : Instance p,∀t≤m,_
  by_cases hm : 0<m
  · let Q:=(1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
    let D:=a/32
    let B:=η*p.R^2/(p.n:ℝ)
    have hg : 0<g:=div_pos hγ hR
    have bp : 0<B:=div_pos (mul_pos ηp (sq_pos_of_pos hR)) (by exact_mod_cast p.n.pos)
    have cg : c*g^2=1:=by dsimp only [c,g];field_simp
    have gu : g^2≤1/7:=by nlinarith only [cg,mul_le_mul_of_nonneg_right cl.le (sq_nonneg g)]
    obtain ⟨ap,au,hprice0,hprice1⟩:=price cl cu (rfl:a=min ((c-7)/64) (1/32))
    have cut : (m:ℝ)≤Real.log (1/p.ε)/(2000*Real.log (1/a)):=by
      apply Nat.floor_le
      exact (by norm_num : (0:ℝ)≤1).trans (Nat.floor_pos.mp hm)
    have nr : (p.n:ℝ)=4:=by exact_mod_cast n4
    have qdef : Q=(1/(8*p.ε))^(1/100:ℝ):=by simp only [Q,nr];norm_num
    obtain ⟨qsize,duration,fire⟩:=depth ap au hε qdef hm cut
    obtain ⟨qp,accuracy⟩:=SeparableLogisticRepeatTuning.normalized (by exact_mod_cast p.n.pos : 0<(p.n:ℝ)) hε
    change (p.n:ℝ)*p.ε*Q^100<1 at accuracy
    have aq : 1024≤a*Q:=by
      have pw : a^(2*m+1)≤1:=pow_le_one₀ ap.le (by linarith)
      have h:=mul_le_mul_of_nonneg_right pw (mul_nonneg (div_nonneg ap.le (by norm_num : 0≤(32:ℝ))) (show 0≤Q by linarith only [qsize]))
      nlinarith only [h,fire]
    let i:Fin 2:=0
    let l : List (Fin 2):=[1]
    have bound : ((schedule m i l).length:ℝ)+4≤Q:=by
      have v:=SeparableLogisticFiniteWitness.schedule_upper m hm i l
      change (schedule m i l).length≤(2*m)^1 at v
      have v':((schedule m i l).length:ℝ)≤2*(m:ℝ):=by exact_mod_cast (by simpa using v : (schedule m i l).length≤2*m)
      linarith only [v',duration]
    have eqη : B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];field_simp
    have hd : (2:ℝ)*D≤(p.n:ℝ)*g^2/2:=by
      dsimp only [D];rw [nr];have lo : 1/10≤g^2:=by nlinarith only [cg,mul_le_mul_of_nonneg_right cu (sq_nonneg g)]
      linarith
    have starts (V : ℝ) (vp : 0<V) (small : V≤1/Q)
        (room : (p.n:ℝ)*(2:ℕ)*Real.exp (-(B*(2*V)))≤min (2*V) (Real.exp (-(B*V)))) :
        SeparableLogisticRepeatedHorizon.Starts (p:=p) 2 2 2 a g D B V := by
      apply SeparableLogisticFourSeedBurn.starts (a:=a) (c:=c) (D:=D) cl cu rfl cg (by dsimp only [D];linarith only [ap]) bp vp
      · have small' : 64/Q≤a := (div_le_iff₀ (by linarith only [qsize])).mpr (by linarith only [aq])
        nlinarith only [small',small,show 64*(1/Q)=64/Q by ring]
      · simpa only [nr,Nat.cast_ofNat,show (4:ℝ)*2=8 by norm_num] using room
    obtain ⟨I,hI⟩:=SeparableLogisticRepeatedScale.from_start (p:=p) (r:=2) (k:=2) (by decide) (by omega) (by decide)
      i l (by decide) m hm hg ap (by linarith) (s:=1-a) (by linarith) (by norm_num)
      (by norm_num;linarith) 2 (by rw [nr];norm_num;linarith)
      hd (by dsimp [D];linarith) (by dsimp [D];positivity) (by dsimp only [g];field_simp)
      hR hε he qsize (by norm_num;linarith) (by linarith) (by dsimp [D];linarith) (by
        rw [nr];have lo : 1/10≤g^2:=by nlinarith only [cg,mul_le_mul_of_nonneg_right cu (sq_nonneg g)]
        nlinarith only [mul_le_mul lo qsize (by norm_num : (0:ℝ)≤1024) (sq_nonneg g)])
      (by simpa [l,D] using fire) bound accuracy B bp starts (fun below T hT=>
        SeparableLogisticModerateBridge.scaled (k:=3) (by decide) (by omega) hg (by norm_num;linarith) hR
          (by dsimp only [g];field_simp) bp qsize below hε he T hT accuracy)
    exact ⟨I,by simpa [l,eqη] using hI⟩
  · refine ⟨P,?_⟩;intro t ht
    have t0 : t=0:=by omega
    simpa [t0,loss_zero] using he
end
end LongTails.Proofs.SeparableLogisticFourSeedHard

namespace LongTails.Proofs.SeparableLogisticFourSeedHard
noncomputable section
open LongTails.Setups.SeparableLogisticLossGD
theorem hard {p : Params} (P : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε)
    (he : p.ε<Real.log 2) (n4 : (p.n:ℕ)=4)
    (cl : 7<(p.R/p.γ)^2) (cu : (p.R/p.γ)^2≤9) (η : ℝ) (ηp : 0<η) :
    let a:=((p.R/p.γ)^2-7)/64
    let m:=⌊Real.log (1/p.ε)/(2000*Real.log (1/a))⌋₊
    ∃I : Instance p,∀t≤m,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0) := by
  simpa only [min_eq_left (by linarith only [cu] : ((p.R/p.γ)^2-7)/64≤1/32)]
    using capped P hR hγ hε he n4 cl (by linarith) η ηp
end
end LongTails.Proofs.SeparableLogisticFourSeedHard
