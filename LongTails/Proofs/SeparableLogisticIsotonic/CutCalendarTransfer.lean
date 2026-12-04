import LongTails.Proofs.SeparableLogisticIsotonic.VirtualPopulation
import LongTails.Proofs.SeparableLogisticIsotonic.CutSingleScale
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeDiscount

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutCalendarTransfer
noncomputable section
open LongTails.Algorithms.SeparableLogisticContactStep CutTree

lemma priceRatio {n ε C D Z k:ℝ} (nn:1≤n) (ep:0<ε) (d:0≤D) (cost:1≤C-D)
    (k0:0≤k) (lg:Real.log (C*(131072*scale n C ε))≤Z)
    (bound:let A:=131072*scale n C ε
           let S:=Real.log (C*A)/C
           W A C≤(2:ℝ)^24*(C+4)^3*Real.exp (k*D*S*Real.sqrt S)*W (2*(C+4)^4*C*A) (C-D)):
    scale n (C-D) ε≤(2:ℝ)^25*(C+4)^5*Real.exp (k*D*(Z/C)*Real.sqrt (Z/C))*scale n C ε:=by
  let h:=scale n C ε
  let A:=131072*h
  let S:=Real.log (C*A)/C
  let u:=Z/C
  let R:=(2:ℝ)^24*(C+4)^3*Real.exp (k*D*S*Real.sqrt S)
  let M:=2*(C+4)^4*C
  let B:=(2:ℝ)^24*(C+4)^5*Real.exp (k*D*u*Real.sqrt u)
  have c1:1≤C:=by linarith only [cost,d]
  have cp:=zero_lt_one.trans_le c1
  have h1:1≤h:=nn.trans (Balance.crossing nn c1 ep).1
  have a1:1≤A:=by dsimp only [A];linarith only [h1]
  have s0:0≤S:=div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le c1 a1)) cp.le
  have su:S≤u:=div_le_div_of_nonneg_right lg cp.le
  have power:=mul_le_mul (mul_le_mul_of_nonneg_left su (mul_nonneg k0 d)) (Real.sqrt_le_sqrt su)
    (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg k0 d) (s0.trans su))
  have ee:=Real.exp_le_exp.mpr power
  have lo:1≤Real.exp (k*D*S*Real.sqrt S):=Real.one_le_exp (by positivity)
  have cc:1≤C+4:=by linarith only [c1]
  have fee:(C+4)^3≤(C+4)^5:=pow_le_pow_right₀ cc (by decide)
  have r1:1≤R:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ cc)) lo
  have rb:R≤B:=mul_le_mul (mul_le_mul_of_nonneg_left fee (by norm_num:(0:ℝ)≤2^24)) ee (Real.exp_pos _).le (by positivity)
  have m1:1≤M:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ cc)) c1
  have small:M≤(2:ℝ)^24*(C+4)^5:=by
    dsimp only [M];rw [pow_succ (C+4) 4];nlinarith only [pow_nonneg (zero_le_one.trans cc) 4,
      mul_nonneg (pow_nonneg (zero_le_one.trans cc) 4) cp.le]
  have mb:M≤B:=small.trans (le_mul_of_one_le_right (by positivity) (lo.trans ee))
  have t:=CutTransfer.transfer nn ep c1 cost (sub_le_self _ d) m1 r1 bound
  have cmp:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le mb rb) (by norm_num:0≤(2:ℝ))) (zero_le_one.trans h1)
  change scale n (C-D) ε≤2*max M R*h at t
  calc
    _ ≤ 2*B*h:=t.trans cmp
    _ = _:=by dsimp only [B,u,h];ring

lemma squareFee {C D Z k b:ℝ} (cp:0<C) (zp:0≤Z) (kn:0≤k) (fee:D≤b*Real.sqrt C):
    k*D*(Z/C)*Real.sqrt (Z/C)≤k*b*(Z*Real.sqrt Z)/C:=by
  rw [Real.sqrt_div zp]
  have bound:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left fee kn)
    (div_nonneg zp cp.le)) (div_nonneg (Real.sqrt_nonneg Z) (Real.sqrt_nonneg C))
  exact bound.trans_eq (by field_simp [(Real.sqrt_pos.mpr cp).ne'])
lemma logAmplitude {m n z C ε:ℝ} (X:CalendarNumbers.Window m C ε z) (nn:1≤n)
    (cover:scale n C ε≤1024*scale m C ε):
    Real.log (C*(131072*scale n C ε))≤10*z:=by
  have z1:1≤z:=by linarith only [X.large]
  have c1:1≤C:=by linarith only [X.floor,X.large]
  have cp:=zero_lt_one.trans_le c1
  have zp:=zero_lt_one.trans_le z1
  have m1:1≤m:=by rw [←Real.exp_log X.pop,←X.log];exact Real.one_le_exp zp.le
  have hp:0<scale m C ε:=X.pop.trans_le (Balance.crossing m1 c1 X.acc).1
  have gp:0<scale n C ε:=(zero_lt_one.trans_le nn).trans_le (Balance.crossing nn c1 X.acc).1
  have up:= (CalendarWindow.bounds X.log X.large X.pop X.acc X.left X.right X.floor X.top).2.2.2.2
  have near:=Real.log_le_log gp cover
  rw [Real.log_mul (by norm_num) hp.ne',show (1024:ℝ)=2^10 by norm_num,Real.log_pow] at near
  have cost:=Real.log_le_log cp X.top
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ zp.ne'),Real.log_pow] at cost
  rw [Real.log_mul cp.ne' (mul_pos (by norm_num) gp).ne',Real.log_mul (by norm_num) gp.ne',
    show (131072:ℝ)=2^17 by norm_num,Real.log_pow]
  push_cast at *
  linarith only [cost,Real.log_le_sub_one_of_pos zp,X.large,Real.log_two_lt_d9,near,up]

lemma physical {m n z C ε D b:ℝ} (X:CalendarNumbers.Window m C ε z) (nn:1≤n)
    (cover:scale n C ε≤1024*scale m C ε) (low:8589934592*z≤C)
    (dmin:16≤D) (dmax:256*D≤C) (fee:D≤b*Real.sqrt C):
    scale n (C-D) ε≤(2:ℝ)^25*(C+4)^5*Real.exp (2^26*b*(z*Real.sqrt z)/C)*scale n C ε:=by
  have c1:1≤C:=by linarith only [X.large,low]
  have cp:=zero_lt_one.trans_le c1
  have g1:=nn.trans (Balance.crossing nn c1 X.acc).1
  have a1:1≤131072*scale n C ε:=by linarith only [g1]
  have zp:0≤z:=by linarith only [X.large]
  have lg:=logAmplitude X nn cover
  have guard:(2:ℝ)^20*Real.log (C*(131072*scale n C ε))≤C:=by linarith only [lg,low,zp]
  have src:=priceRatio nn X.acc (by linarith only [dmin]:0≤D) (by linarith only [dmax,dmin]:1≤C-D)
    (by norm_num:0≤(2:ℝ)^20) lg (LogisticRenewal.MassCells.sensitivity a1 dmin dmax guard)
  have bn:0≤b:=nonneg_of_mul_nonneg_left (le_trans (by linarith only [dmin]:0≤D) fee) (Real.sqrt_pos.mpr cp)
  have cube:=squareFee cp (show 0≤10*z by positivity) (by norm_num:0≤(2:ℝ)^20) fee
  rw [Real.sqrt_mul (by norm_num:0≤(10:ℝ))] at cube
  have root:Real.sqrt 10≤4:=(Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have amt:((2:ℝ)^20)*b*((10*z)*(Real.sqrt 10*Real.sqrt z))/C≤2^26*b*(z*Real.sqrt z)/C:=by
    apply div_le_div_of_nonneg_right _ cp.le
    nlinarith only [mul_le_mul_of_nonneg_right root (show 0≤b*z*Real.sqrt z by positivity),
      show 0≤b*z*Real.sqrt z by positivity]
  exact src.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (cube.trans amt))
    (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [c1]) _))) (zero_le_one.trans g1))

lemma shallowInputs {m z C ε:ℝ} (X:CalendarNumbers.Window m C ε z) (low:8589934592*z≤C):
    let D:=CalendarPitch.spare z C
    16≤D ∧ 256*D≤C ∧ D≤2^96*Real.sqrt C:=by
  intro D
  have z1:1≤z:=by linarith only [X.large]
  have c1:1≤C:=by linarith only [X.large,low]
  have root:1≤CalendarPitch.pitch C:=Real.one_le_rpow c1 (by norm_num)
  have pos:=zero_le_one.trans z1
  have dw:=RadixReserve.positive z C
  have d1:D≤1024*z:=(min_le_left _ _).trans (div_le_self (by positivity) dw)
  refine ⟨?_,by linarith only [d1,low,pos],?_⟩
  · apply le_min
    · linarith only [CalendarDepth.widthRoom z1 c1,show 1024*z/RadixReserve.width z C=1024*(z/RadixReserve.width z C) by ring]
    · apply le_min
      · nlinarith only [one_le_pow₀ (n:=2) root]
      · apply le_min
        · linarith only [Real.one_le_rpow c1 (by norm_num:(0:ℝ)≤6/11)]
        · linarith only [show 1≤Real.sqrt C by simpa using Real.sqrt_le_sqrt c1]
  · dsimp only [D];rw [CalendarPitch.spare_form];exact min_le_right ..

lemma deepInputs {n z Z C ε:ℝ} {d:ℕ} (X:CalendarDepth.Window n C ε z Z d)
    (low:17179869184*((2:ℝ)^d)^2*Z≤C):
    let s:=(2:ℝ)^d
    let D:=s*CalendarDepth.tariff Z C
    1≤n ∧ scale n C ε≤1024*scale (Real.exp Z) C ε ∧ 8589934592*Z≤C ∧
    16≤D ∧ 256*D≤C ∧ D≤(s*2^94)*Real.sqrt C:=by
  intro s D
  obtain ⟨big,_,_,_,_,cf,nm,virtual⟩:=CalendarDepth.basic X
  have s1:1≤s:=one_le_pow₀ (by norm_num)
  have sn:=zero_le_one.trans s1
  have zp:0≤Z:=by linarith only [big]
  have z1:1≤Z:=by linarith only [big]
  have m1:=Real.one_le_exp zp
  have nn:1≤n:=by rw [←Real.exp_log X.pop,←X.log];exact Real.one_le_exp (by linarith only [X.large])
  have c1:1≤C:=by linarith only [cf,big]
  obtain ⟨mh,cross,_⟩:=Balance.crossing m1 c1 X.acc
  have cover:=PrecisionInterior.trial nn c1 X.acc (nm.trans mh) cross
  have src:128≤CalendarDepth.tariff Z C:=(CalendarDepth.discounted X low).1
  have s2:1≤s^2:=one_le_pow₀ s1
  have order:s≤s^2:=by nlinarith only [mul_le_mul_of_nonneg_left s1 sn]
  have short:CalendarDepth.tariff Z C≤128*Z:=(min_le_left _ _).trans
    (div_le_self (by positivity) (RadixReserve.positive _ _))
  have fee:CalendarDepth.tariff Z C≤2^94*Real.sqrt C:=by rw [CalendarDepth.tariff_form];exact min_le_right ..
  change 17179869184*s^2*Z≤C at low
  refine ⟨nn,by linarith only [cover,mh,m1],by nlinarith only [low,mul_le_mul_of_nonneg_right s2 zp,zp],?_,?_,?_⟩
  · change 16≤s*CalendarDepth.tariff Z C
    nlinarith only [mul_le_mul_of_nonneg_left src sn,s1]
  · change 256*(s*CalendarDepth.tariff Z C)≤C
    nlinarith only [mul_le_mul_of_nonneg_left short sn,mul_le_mul_of_nonneg_right order zp,low,
      mul_nonneg (sq_nonneg s) zp]
  · change s*CalendarDepth.tariff Z C≤s*2^94*Real.sqrt C
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left fee sn

lemma shallow {m n z C ε:ℝ} (X:CalendarNumbers.Window m C ε z) (nn:1≤n)
    (cover:scale n C ε≤1024*scale m C ε) (low:8589934592*z≤C):
    scale n (C-CalendarPitch.spare z C) ε≤
      (2:ℝ)^25*(C+4)^5*Real.exp (2^122*(z*Real.sqrt z)/C)*scale n C ε:=by
  obtain ⟨dmin,dmax,fee⟩:=shallowInputs X low
  simpa only [←pow_add] using physical X nn cover low dmin dmax fee

lemma deep {n z Z C ε:ℝ} {d:ℕ} (X:CalendarDepth.Window n C ε z Z d)
    (low:17179869184*((2:ℝ)^d)^2*Z≤C):
    scale n (CalendarDepth.subPrice Z C d) ε≤
      (2:ℝ)^25*(C+4)^5*Real.exp (2^(120+d)*(Z*Real.sqrt Z)/C)*scale n C ε:=by
  obtain ⟨nn,cover,room,dmin,dmax,fee⟩:=deepInputs X low
  have virtual:=(CalendarDepth.basic X).2.2.2.2.2.2.2
  have r:=physical virtual nn cover room dmin dmax fee
  rwa [show (2:ℝ)^26*(2^d*2^94)=2^(120+d) by rw [←pow_add,←pow_add];congr 1;omega] at r

lemma polynomial {C z K:ℝ} (cp:0<C) (zp:0<z) (kp:0≤K) (sector:z*Real.sqrt z≤C*Real.log z):
    Real.exp (K*(z*Real.sqrt z)/C)≤z^K:=by
  rw [Real.rpow_def_of_pos zp];apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ cp];nlinarith only [mul_le_mul_of_nonneg_left sector kp]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CutCalendarTransfer
