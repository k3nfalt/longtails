import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def scalar (target core gate : ℝ) := (target-core)/gate
noncomputable def tilt (target bulk core : E) (gate : ℝ) := gate⁻¹ • (target-bulk-core)

lemma mean_fraction {μ ν target core gate : ℝ} (hν : 1/64≤ν)
    (hT : |target-(μ+3*ν)|≤1/65536) (hC : |core-μ|≤1/65536) (hG : |gate-ν|≤1/65536) :
    1/128≤gate ∧ |scalar target core gate-3|≤1/64 ∧ target=core+scalar target core gate*gate := by
  have gp : 1/128≤gate := by linarith only [hν,(abs_le.mp hG).1]
  have p : 0<gate := by linarith only [gp]
  have eq : scalar target core gate*gate=target-core := by unfold scalar;field_simp
  have H : |target-core-3*gate|≤5/65536 := by
    obtain ⟨a,b⟩ := abs_le.mp hT
    obtain ⟨c,d⟩ := abs_le.mp hC
    obtain ⟨e,f⟩ := abs_le.mp hG
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have J : |scalar target core gate-3| *gate≤5/65536 := by
    calc _ = |(scalar target core gate-3)*gate| := by rw [abs_mul,abs_of_pos p]
         _ ≤ _ := by rw [sub_mul,eq];exact H
  refine ⟨gp,?_,by linarith only [eq]⟩
  nlinarith only [mul_le_mul_of_nonneg_left gp (abs_nonneg (scalar target core gate-3)),J]

lemma mean_response {t t' c c' b b' : ℝ} (hb : 1/128≤b) (hb' : 0<b') (hl : |scalar t' c' b'|≤4) :
    |scalar t c b-scalar t' c' b'|≤128*(|t-t'|+|c-c'|+4*|b-b'|) := by
  have bp : 0<b := by linarith only [hb]
  let ell := scalar t' c' b'
  have eq : (scalar t c b-scalar t' c' b')*b=(t-t')-(c-c')-ell*(b-b') := by
    dsimp only [ell,scalar]
    field_simp
    ring
  have bound := (abs_sub ((t-t')-(c-c')) (ell*(b-b'))).trans (add_le_add (abs_sub (t-t') (c-c')) (le_refl _))
  rw [←eq,abs_mul,abs_of_pos bp,abs_mul] at bound
  have r := mul_le_mul_of_nonneg_right hl (abs_nonneg (b-b'))
  nlinarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (scalar t c b-scalar t' c' b')),bound,r]

lemma vector_exact (z w u : E) {b : ℝ} (hb : b≠0) :
    w+u+b • tilt z w u b=z := by
  simp only [tilt,smul_smul,mul_inv_cancel₀ hb,one_smul];abel

lemma vector_response (z z' w w' u u' : E) {b b' h M : ℝ} (hh : 0<h)
    (hb : h/256≤b) (hb' : b'≠0) (hV : ‖tilt z' w' u' b'‖≤M) :
    ‖tilt z w u b-tilt z' w' u' b'‖≤(256/h)*(‖z-z'‖+‖w-w'‖+‖u-u'‖+|b-b'| *M) := by
  have bp : 0<b := by linarith
  let V := tilt z w u b
  let V' := tilt z' w' u' b'
  have eq : b • (V-V')=(z-z')-(w-w')-(u-u')-(b-b') • V' := by
    have a := vector_exact z w u bp.ne'
    have a' := vector_exact z' w' u' hb'
    change w+u+b • V=z at a
    change w'+u'+b' • V'=z' at a'
    rw [←a,←a',smul_sub,sub_smul];abel
  have H := (norm_sub_le ((z-z')-(w-w')-(u-u')) ((b-b') • V')).trans
    (add_le_add ((norm_sub_le ((z-z')-(w-w')) (u-u')).trans (add_le_add (norm_sub_le (z-z') (w-w')) (le_refl _))) (le_refl _))
  rw [←eq,norm_smul,Real.norm_eq_abs,abs_of_pos bp,norm_smul,Real.norm_eq_abs] at H
  have B := mul_le_mul_of_nonneg_right hb (norm_nonneg (V-V'))
  have M' := mul_le_mul_of_nonneg_left hV (abs_nonneg (b-b'))
  change ‖V-V'‖≤_
  rw [div_mul_eq_mul_div,le_div_iff₀ hh]
  change ‖V'‖≤M at hV
  change |b-b'| *‖V'‖≤_ at M'
  nlinarith only [H,M',B]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

noncomputable def countMass (init : ℝ) (regular : ℕ→ℝ) (last : ℝ) (T : ℕ) :=
  init+(∑ t∈Finset.range T,regular t)+last

lemma count_eq (init : ℝ) (regular : ℕ→ℝ) (last : ℝ) (T : ℕ) :
    countMass init regular last T=init+(∑ t∈Finset.range T,regular t)+last := by
  unfold countMass
  rfl

lemma count_near {m δ last : ℝ} (regular : ℕ→ℝ) (T : ℕ) (hd : 0≤δ)
    (hr : ∀ t<T,|regular t-m|≤δ) (hl : |last-m/2|≤δ) :
    |countMass m regular last T/((T:ℝ)+3/2)-m|≤δ := by
  let time : ℝ := (T:ℝ)+3/2
  have tp : 0<time := by dsimp only [time];positivity
  have err : |∑ t∈Finset.range T,(regular t-m)|≤(T:ℝ)*δ := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact (Finset.sum_le_sum (s:=Finset.range T) (fun t ht => hr t (Finset.mem_range.mp ht))).trans_eq (by simp)
  have eq : countMass m regular last T-time*m=(∑ t∈Finset.range T,(regular t-m))+(last-m/2) := by
    simp only [countMass,time,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
  change |countMass m regular last T/time-m|≤_
  rw [show countMass m regular last T/time-m=(countMass m regular last T-time*m)/time by field_simp,abs_div,abs_of_pos tp,div_le_iff₀ tp,eq]
  apply (abs_add_le ..).trans
  dsimp only [time]
  nlinarith only [err,hl,hd]

lemma count_lip (init : ℝ) (regular r' : ℕ→ℝ) (last last' : ℝ) (T : ℕ) {K : ℝ} (hp : 0≤K)
    (hr : ∀ t<T,|regular t-r' t|≤K) (hl : |last-last'|≤K) :
    |countMass init regular last T/((T:ℝ)+3/2)-countMass init r' last' T/((T:ℝ)+3/2)|≤K := by
  have tp : 0<(T:ℝ)+3/2 := by positivity
  have err : |∑ t∈Finset.range T,(regular t-r' t)|≤(T:ℝ)*K := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    exact (Finset.sum_le_sum (s:=Finset.range T) (fun t ht => hr t (Finset.mem_range.mp ht))).trans_eq (by simp)
  have eq : countMass init regular last T-countMass init r' last' T=(∑ t∈Finset.range T,(regular t-r' t))+(last-last') := by
    simp only [countMass,Finset.sum_sub_distrib];ring
  rw [←sub_div,abs_div,abs_of_pos tp,div_le_iff₀ tp,eq]
  exact (abs_add_le ..).trans (by nlinarith only [err,hl,hp])

end LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

noncomputable def bulkCount (target start scale μ ν : ℝ) := ⌊(target-start)/(scale*(μ+3*ν))-3/2⌋₊

lemma length_choice {target start scale μ ν : ℝ} (hs : 0<scale) (hμ : μ∈Set.Icc (1/128:ℝ) (5/32))
    (hν : ν∈Set.Icc (1/64:ℝ) (1/32)) (hT : 2^20≤(target-start)/(scale*(μ+3*ν))) :
    let T := bulkCount target start scale μ ν
    let τ : ℝ := (T:ℝ)+3/2
    2^19≤τ ∧ 0≤(target-start)/(scale*τ)-(μ+3*ν) ∧
      (target-start)/(scale*τ)-(μ+3*ν)≤1/2^18 ∧
      scale*τ/32≤target-start ∧ target-start≤scale*τ/2 := by
  let W := (target-start)/(scale*(μ+3*ν))
  let T := bulkCount target start scale μ ν
  let τ : ℝ := (T:ℝ)+3/2
  change (2:ℝ)^20≤W at hT
  change 2^19≤τ ∧ _ ∧ _ ∧ _ ∧ _
  have mpos : 0<μ+3*ν := by linarith only [hμ.1,hν.1]
  have mhi : μ+3*ν≤1/4 := by linarith only [hμ.2,hν.2]
  have mlo : 1/32≤μ+3*ν := by linarith only [hμ.1,hν.1]
  have tf : (T:ℝ)≤W-3/2 := Nat.floor_le (by linarith only [hT])
  have fc : W-3/2<(T:ℝ)+1 := Nat.lt_floor_add_one _
  have low : 2^19≤τ := by dsimp only [τ];linarith only [hT,fc]
  have Wt : W-τ∈Set.Icc (0:ℝ) 1 := by
    dsimp only [τ];constructor <;> linarith only [tf,fc]
  have pos : 0<τ := by linarith only [low]
  have M : target-start=W*(scale*(μ+3*ν)) := by
    dsimp only [W];rw [div_mul_cancel₀ _ (mul_pos hs mpos).ne']
  have E : (target-start)/(scale*τ)-(μ+3*ν)=(W-τ)*(μ+3*ν)/τ := by
    rw [M];field_simp
  have lo : 0≤(W-τ)*(μ+3*ν)/τ := by positivity [Wt.1]
  have hi : (W-τ)*(μ+3*ν)/τ≤1/2^18 := by
    rw [div_le_iff₀ pos]
    exact (mul_le_mul Wt.2 mhi mpos.le (by norm_num)).trans (by linarith only [low])
  have C : scale*τ*(μ+3*ν)≤target-start := by
    nlinarith only [mul_nonneg (mul_nonneg hs.le Wt.1) mpos.le,M]
  have B : target-start≤scale*τ*((μ+3*ν)+1/2^18) := by
    have H : (target-start)/(scale*τ)≤μ+3*ν+1/2^18 := by linarith only [E,hi]
    have e := (div_le_iff₀ (mul_pos hs pos)).mp H
    linarith only [e]
  refine ⟨low,E ▸ lo,E ▸ hi,?_,?_⟩
  · change scale*τ/32≤target-start
    nlinarith only [mul_le_mul_of_nonneg_left mlo (mul_nonneg hs.le pos.le),C]
  · change target-start≤scale*τ/2
    nlinarith only [mul_le_mul_of_nonneg_left (show μ+3*ν+1/2^18≤1/2 by linarith only [mhi]) (mul_nonneg hs.le pos.le),B]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration

noncomputable def axisScale (h g : ℝ) (t : ℕ) := h*g+(t:ℝ)*h*g^2
noncomputable def integral (h g start : ℝ) (f : ℕ→ℝ) (t : ℕ) := start+h*g^2*(∑ i∈Finset.range t,f i)

lemma scale_pos {h g : ℝ} (hh : 0<h) (hg : 0<g) (t : ℕ) : 0<axisScale h g t := by unfold axisScale;positivity

lemma scale_max {h g : ℝ} (hh : 0≤h) (_hg : 0≤g) (u t : ℕ) (hu : u≤t) : axisScale h g u≤axisScale h g t := by
  unfold axisScale
  gcongr

lemma prefix_box {h g L U y : ℝ} (hh : 0≤h) (_hg : 0≤g) (_hL : 0≤L) (hy : y∈Set.Icc (L*(h*g)) (U*(h*g))) (f : ℕ→ℝ) (t : ℕ)
    (hf : ∀ i<t,f i∈Set.Icc L U) : integral h g y f t ∈ Set.Icc (L*axisScale h g t) (U*axisScale h g t) := by
  have lo := Finset.sum_le_sum (s:=Finset.range t) fun i hi => (hf i (Finset.mem_range.mp hi)).1
  have hi := Finset.sum_le_sum (s:=Finset.range t) fun i hi => (hf i (Finset.mem_range.mp hi)).2
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at lo hi
  have m := mul_nonneg hh (sq_nonneg g)
  unfold integral axisScale
  constructor <;> nlinarith only [hy.1,hy.2,mul_le_mul_of_nonneg_left lo m,mul_le_mul_of_nonneg_left hi m]

lemma prefix_lip {h g L U y y' : ℝ} (hh : 0≤h) (hg : 0≤g) (hL : 0≤L) (hU : 0≤U)
    (hy : |y-y'|≤L*(h*g)) (f v : ℕ→ℝ) (t : ℕ) (hf : ∀ i<t,|f i-v i|≤U) :
    |integral h g y f t-integral h g y' v t|≤(L+U)*axisScale h g t := by
  have H : |∑ i∈Finset.range t,(f i-v i)|≤(t:ℝ)*U :=
    (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (s:=Finset.range t) (fun i hi => hf i (Finset.mem_range.mp hi))).trans_eq (by simp))
  have m := mul_nonneg hh (sq_nonneg g)
  rw [show integral h g y f t-integral h g y' v t=(y-y')+(h*g^2)*(∑ i∈Finset.range t,(f i-v i)) by
    unfold integral;rw [Finset.sum_sub_distrib];ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg m]
  unfold axisScale
  nlinarith only [hy,mul_le_mul_of_nonneg_left H m,mul_nonneg hU (mul_nonneg hh hg),mul_nonneg hL (mul_nonneg (Nat.cast_nonneg t) m)]

lemma gate_drift {μ ν l C G J : ℝ} (hm : μ∈Set.Icc (1/128:ℝ) (5/32)) (hn : ν∈Set.Icc (1/64:ℝ) (1/32))
    (hl : l∈Set.Icc (2:ℝ) 4) (hc : |C-μ*J|≤1/4096) (hg : |G-ν*J|≤1/4096) (hj : J∈Set.Icc (1/2:ℝ) 1) :
    C+l*G∈Set.Icc (1/128:ℝ) 1 := by
  obtain ⟨a,b⟩ := abs_le.mp hc
  obtain ⟨c,d⟩ := abs_le.mp hg
  have c₀ := mul_le_mul hm.1 hj.1 (by norm_num) (by linarith only [hm.1])
  have c₁ := mul_le_mul hm.2 hj.2 (by linarith only [hj.1]) (by norm_num)
  have g₀ := mul_le_mul hn.1 hj.1 (by norm_num) (by linarith only [hn.1])
  have g₁ := mul_le_mul hn.2 hj.2 (by linarith only [hj.1]) (by norm_num)
  have G0 : 1/256≤G := by linarith
  have G1 : G≤1/16 := by linarith
  constructor
  · nlinarith only [a,c₀,mul_le_mul hl.1 G0 (by norm_num) (by linarith only [hl.1])]
  · nlinarith only [b,c₁,mul_le_mul hl.2 G1 (by linarith only [G0]) (by norm_num)]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Calibration
