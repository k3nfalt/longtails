import LongTails.Proofs.SeparableLogisticExtremeMargin.CloudContraction
import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdOrbit
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace

lemma slope_unit (x : ℝ) : LongTails.Proofs.SeparableLogisticSecants.slope x≤1 := by
  unfold LongTails.Proofs.SeparableLogisticSecants.slope
  exact (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith only [Real.sigmoid_nonneg x])).trans (Real.sigmoid_le_one _)

lemma lip_slope (x y : ℝ) : |LongTails.Proofs.SeparableLogisticSecants.slope x-LongTails.Proofs.SeparableLogisticSecants.slope y|≤|x-y| := by
  obtain ⟨t,_,_,ht⟩ := secant x y
  have c : |1-Real.sigmoid x-Real.sigmoid y|≤1 := abs_le.mpr ⟨by linarith only [Real.sigmoid_le_one x,Real.sigmoid_le_one y],
    by linarith only [Real.sigmoid_nonneg x,Real.sigmoid_nonneg y]⟩
  have eq : LongTails.Proofs.SeparableLogisticSecants.slope x-LongTails.Proofs.SeparableLogisticSecants.slope y=(Real.sigmoid x-Real.sigmoid y)*(1-Real.sigmoid x-Real.sigmoid y) := by unfold LongTails.Proofs.SeparableLogisticSecants.slope;ring
  rw [eq,abs_mul,ht,abs_mul,abs_of_pos (positive t)]
  exact (mul_le_of_le_one_right (mul_nonneg (positive t).le (abs_nonneg _)) c).trans
    (mul_le_of_le_one_left (abs_nonneg _) (slope_unit t))

lemma mixed_bias (A B z : ℝ) :
    |(Real.sigmoid (A-z)-Real.sigmoid A)-(Real.sigmoid (B-z)-Real.sigmoid B)|≤|z| *|A-B| := by
  let f := fun t : ℝ => Real.sigmoid (t-z)-Real.sigmoid t
  let v := fun t : ℝ => LongTails.Proofs.SeparableLogisticSecants.slope (t-z)-LongTails.Proofs.SeparableLogisticSecants.slope t
  have d (t) : HasDerivAt f (v t) t := by
    dsimp only [f,v]
    convert ((Real.hasDerivAt_sigmoid _).comp t ((hasDerivAt_id t).sub_const z)).sub (Real.hasDerivAt_sigmoid t) using 1 <;>
      first | rfl | simp [LongTails.Proofs.SeparableLogisticSecants.slope]
  have b (t) : ‖v t‖≤|z| := by simpa only [v,Real.norm_eq_abs,sub_sub_cancel_left,abs_neg] using lip_slope (t-z) t
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=Set.univ) (f:=f) (f':=v)
    (fun t _ => (d t).hasDerivWithinAt) (fun t _ => b t) convex_univ (Set.mem_univ B) (Set.mem_univ A)
  simpa only [f,Real.norm_eq_abs] using H


lemma temperature {r X L : ℝ} (hX : X≤|r|) (hL : |r|≤L) :
    Real.exp (-L)/4≤LongTails.Proofs.SeparableLogisticSecants.slope r ∧ LongTails.Proofs.SeparableLogisticSecants.slope r≤Real.exp (-X) := by
  have h := (multiplicative (x:=r) (y:=0) (by simpa using hL)).1
  have s : LongTails.Proofs.SeparableLogisticSecants.slope 0=1/4 := by norm_num [LongTails.Proofs.SeparableLogisticSecants.slope,Real.sigmoid_def]
  rw [s] at h
  constructor
  · linarith only [h]
  · rcases le_or_gt 0 r with hpos|hneg
    · rw [abs_of_nonneg hpos] at hX
      rw [LongTails.Proofs.SeparableLogisticSecants.slope,←Real.sigmoid_neg]
      exact (mul_le_of_le_one_left (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)).trans (LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap (neg_le_neg hX))
    · rw [abs_of_neg hneg] at hX
      rw [LongTails.Proofs.SeparableLogisticSecants.slope]
      exact (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith only [Real.sigmoid_nonneg r])).trans
        (LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap (by linarith only [hX]))

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
lemma field_bias (y : ι → E) (p : ι → ℝ) (w : E) (A B : ℝ)
    (hy : ∀ i,‖y i‖ ≤ 1) (hp : ∀ i,0 ≤ p i) (hs : ∑ i,p i=1) (hz : ∑ i,p i • y i=0) :
    ‖∑ i,(p i*(Real.sigmoid (A-⟪w,y i⟫)-Real.sigmoid (B-⟪w,y i⟫))) • y i‖ ≤
      ‖w‖*|A-B| := by
  let v (i : ι) := ⟪w,y i⟫
  let Δ := Real.sigmoid A-Real.sigmoid B
  let T (i : ι) := (Real.sigmoid (A-v i)-Real.sigmoid A)-(Real.sigmoid (B-v i)-Real.sigmoid B)
  let C := ‖w‖*|A-B|
  have hn (i : ι) : |v i| ≤ ‖w‖ := (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hy i))
  have ht (i : ι) : |T i| ≤ C := by
    exact (mixed_bias A B (v i)).trans (mul_le_mul_of_nonneg_right (hn i) (abs_nonneg _))
  have heq (i : ι) : (p i*(Real.sigmoid (A-⟪w,y i⟫)-Real.sigmoid (B-⟪w,y i⟫))) • y i =
      (p i*T i) • y i+Δ • (p i • y i) := by
    rw [smul_smul,←add_smul]
    congr 1
    dsimp only [T,Δ,v]; ring
  simp_rw [heq]
  rw [Finset.sum_add_distrib,←Finset.smul_sum,hz,smul_zero,add_zero]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ i,p i*C := Finset.sum_le_sum fun i _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i)]
        exact (mul_le_of_le_one_right (mul_nonneg (hp i) (abs_nonneg _)) (hy i)).trans (mul_le_mul_of_nonneg_left (ht i) (hp i))
       _ = C := by rw [←Finset.sum_mul,hs,one_mul]




lemma cloud_bias (p : ι→ℝ) (y : ι→E) (A B : ℝ) (w : E)
    (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) (hz : ∑ i,p i • y i=0) (hy : ∀ i,‖y i‖≤1) :
    ‖field p y A w-field p y B w‖≤‖w‖*|A-B| := by
  have eq : field p y A w-field p y B w=∑ i,(p i*(Real.sigmoid (A-⟪w,y i⟫)-Real.sigmoid (B-⟪w,y i⟫))) • y i := by
    unfold field
    rw [←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [←sub_smul,←mul_sub]
  rw [eq]
  exact field_bias y p w A B hy hp hn hz

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open LongTails.Proofs.SeparableLogisticSecants

noncomputable def flip (b : Bool) : ℝ := if b then 1 else -1
noncomputable def ideal (b : Bool) : ℝ := if b then 0 else 1
noncomputable def biasTemp (A S d : ℝ) (b : Bool) := -A-flip b*S/d

lemma core_range {P A S : ℝ} (hp : 0≤P) (hA : |A|≤P/256) (hS : |S-P|≤P/32) (b : Bool) :
    P/128≤|biasTemp A S 64 b| ∧ |biasTemp A S 64 b|≤P/32 := by
  obtain ⟨s₁,s₂⟩ := abs_le.mp hS
  obtain ⟨a₁,a₂⟩ := abs_le.mp hA
  cases b
  · simp only [biasTemp,flip,Bool.false_eq_true,ite_false,neg_one_mul]
    rw [abs_of_nonneg (by linarith only [hp,s₁,a₂])]
    constructor <;> linarith only [hp,s₁,s₂,a₁,a₂]
  · simp only [biasTemp,flip,ite_true,one_mul]
    rw [abs_of_nonpos (by linarith only [hp,s₁,a₁])]
    constructor <;> linarith only [hp,s₁,s₂,a₁,a₂]

lemma norm_gate {P A S : ℝ} (hp : 0≤P) (hA : |A|≤P/16) (hS : |S-P|≤P/32) (b : Bool) :
    |Real.sigmoid (biasTemp A S 4 b)-ideal b|≤Real.exp (-(P/8)) := by
  obtain ⟨s₁,s₂⟩ := abs_le.mp hS
  obtain ⟨a₁,a₂⟩ := abs_le.mp hA
  cases b
  · let q := biasTemp A S 4 false
    have hq : P/8≤q := by simp only [q,biasTemp,flip,Bool.false_eq_true,ite_false,neg_one_mul];linarith only [hp,s₁,a₂]
    change |Real.sigmoid q-1|≤_
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sigmoid_le_one _)),neg_sub,←Real.sigmoid_neg]
    exact LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap (neg_le_neg hq)
  · change |Real.sigmoid _-0|≤_
    rw [sub_zero,abs_of_nonneg (Real.sigmoid_nonneg _)]
    apply LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap
    simp only [biasTemp,flip,ite_true,one_mul]
    linarith only [hp,s₁,a₁]

lemma norm_core {P A S : ℝ} (hp : 0≤P) (hA : |A|≤P/256) (hS : |S-P|≤P/32) (b : Bool) :
    |Real.sigmoid (biasTemp A S 64 b)-ideal b|≤Real.exp (-(P/128)) := by
  obtain ⟨s₁,s₂⟩ := abs_le.mp hS
  obtain ⟨a₁,a₂⟩ := abs_le.mp hA
  cases b
  · let q := biasTemp A S 64 false
    have hq : P/128≤q := by simp only [q,biasTemp,flip,Bool.false_eq_true,ite_false,neg_one_mul];linarith only [hp,s₁,a₂]
    change |Real.sigmoid q-1|≤_
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sigmoid_le_one _)),neg_sub,←Real.sigmoid_neg]
    exact LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap (neg_le_neg hq)
  · change |Real.sigmoid _-0|≤_
    rw [sub_zero,abs_of_nonneg (Real.sigmoid_nonneg _)]
    apply LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap
    simp only [biasTemp,flip,ite_true,one_mul]
    linarith only [hp,s₁,a₁]

lemma gap {P A B S T : ℝ} (hp : 0≤P) (hA : |A|≤P/16) (hB : |B|≤P/16)
    (hS : |S-P|≤P/32) (hT : |T-P|≤P/32) :
    |(∑ b,Real.sigmoid (biasTemp A S 4 b))-(∑ b,Real.sigmoid (biasTemp B T 4 b))|≤4*Real.exp (-(P/8)) := by
  have pair (b) := abs_sub (Real.sigmoid (biasTemp A S 4 b)-ideal b) (Real.sigmoid (biasTemp B T 4 b)-ideal b)
  simp only [sub_sub_sub_cancel_right] at pair
  have E (b) := (pair b).trans (add_le_add (norm_gate hp hA hS b) (norm_gate hp hB hT b))
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun b _ => E b)).trans_eq (by simp [];ring))

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

lemma exp_cut {h P : ℝ} (hp : 0<h) (hL : 262144*Real.log h≤P) :
    Real.exp (-(P/128))≤1/h^2048 ∧ Real.exp (-(P/32))≤1/h^8192 := by
  have one (n : ℕ) (d : ℝ) (hn : (n:ℝ)*Real.log h≤P/d) : Real.exp (-(P/d))≤1/h^n := by
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (pow_pos hp _)
    have q := Real.exp_le_exp.mpr hn
    rw [Real.exp_nat_mul,Real.exp_log hp] at q
    exact q
  exact ⟨one _ _ (by norm_num;linarith only [hL]),one _ _ (by norm_num;linarith only [hL])⟩

lemma reserve {h P : ℝ} (hh : 1024≤h) (hL : 262144*Real.log h≤P) :
    12*h*Real.exp (-(P/128))≤1 ∧
      4*h*Real.exp (-(P/8))≤(Real.exp (-(P/32))/h^12)*Real.exp (-(P/16)) ∧
      (4*h*Real.exp (-(P/16)))/(Real.exp (-(P/32))/h^12)≤1/h^100 := by
  have hp : 0<h := by linarith only [hh]
  have h1 : 1≤h := by linarith only [hh]
  obtain ⟨E,F⟩ := exp_cut hp hL
  have C {m : ℕ} (hm : 1≤m) : 12≤h^m := by
    have H := pow_le_pow_right₀ h1 hm
    rw [pow_one] at H;linarith only [hh,H]
  constructor
  · apply (mul_le_mul_of_nonneg_left E (by positivity : 0≤12*h)).trans
    rw [show h^2048=h*h^2047 by ring]
    field_simp
    exact C (by norm_num)
  have G : Real.exp (-(P/32))*h^13≤1/4 := by
    apply (mul_le_mul_of_nonneg_right F (pow_nonneg hp.le _)).trans
    rw [show h^8192=h^13*h^8179 by ring]
    field_simp
    linarith only [C (by norm_num : 1≤8179)]
  constructor
  · rw [show Real.exp (-(P/8))=Real.exp (-(P/32))*Real.exp (-(P/32))*Real.exp (-(P/16)) by
      rw [←Real.exp_add,←Real.exp_add];congr 1;ring]
    apply (mul_le_mul_iff_left₀ (Real.exp_pos (-(P/16)))).mp
    field_simp
    have e := (mul_le_mul_of_nonneg_right G (Real.exp_pos (-(P/32))).le)
    nlinarith only [G]
  · rw [show Real.exp (-(P/16))=Real.exp (-(P/32))*Real.exp (-(P/32)) by rw [←Real.exp_add];congr 1;ring]
    have H : 4*h^113*Real.exp (-(P/32))≤1 := by
      apply (mul_le_mul_of_nonneg_left F (by positivity : 0≤4*h^113)).trans
      rw [show h^8192=h^113*h^8079 by ring]
      field_simp
      linarith only [C (by norm_num : 1≤8079)]
    field_simp
    nlinarith only [H]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

noncomputable def cloudBias (A : ℝ) (S : Bool→ℝ) (j : Bool×Bool) := biasTemp A (S j.1) 64 j.2

lemma bulk_weight {h P A : ℝ} (q : Bool×Bool→ℝ) (S : Bool→ℝ)
    (hh : 1024≤h) (hL : 262144*Real.log h≤P) (ha : |A|≤P/256)
    (hS : ∀ j,|S j-P|≤P/32) (hq : ∀ j,0≤q j) (hc : (∑ j,q j)∈Set.Icc (1:ℝ) (4*h)) :
    Real.exp (-(P/32))/4≤(∑ j,q j*LongTails.Proofs.SeparableLogisticSecants.slope (cloudBias A S j)) ∧
      Real.exp 1*(∑ j,q j*LongTails.Proofs.SeparableLogisticSecants.slope (cloudBias A S j))≤1 := by
  have hp : 0≤P := (mul_nonneg (by norm_num : 0≤(262144:ℝ)) (Real.log_nonneg (by linarith only [hh] : 1≤h))).trans hL
  have ts (j : Bool×Bool) := core_range hp ha (hS j.1) j.2
  have bds (j : Bool×Bool) := temperature (ts j).1 (ts j).2
  have low := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (bds j).1 (hq j))
  have high := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (bds j).2 (hq j))
  rw [←Finset.sum_mul] at low high
  constructor
  · exact (le_mul_of_one_le_left (by positivity) hc.1).trans low
  · have H := high.trans (mul_le_mul_of_nonneg_right hc.2 (Real.exp_pos _).le)
    have H' := mul_le_mul (le_of_lt Real.exp_one_lt_three) H
      (Finset.sum_nonneg (fun j _ => mul_nonneg (hq j) (positive _).le)) (by norm_num)
    have r := (reserve hh hL).1
    dsimp only [cloudBias]
    linarith only [H',r]

lemma cloud_regular (p : I→ℝ) (y : I→E) (q : Bool×Bool→ℝ) (A : ℝ) (S : Bool→ℝ)
    (u v : E) {h P R : ℝ} (hh : 1024≤h) (hL : 262144*Real.log h≤P) (ha : |A|≤P/256)
    (hS : ∀ j,|S j-P|≤P/32) (hq : ∀ j,0≤q j) (hc : (∑ j,q j)∈Set.Icc (1:ℝ) (4*h))
    (pmin : ∀ i,1/h≤p i) (pn : ∑ i,p i=1) (yn : ∀ i,‖y i‖≤1)
    (Rbox : R∈Set.Icc (1:ℝ) (h^8)) (frame : ∀ w : E,∃ i,‖w‖^2≤R*⟪w,y i⟫^2)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) :
    ‖mixedCloud p y q (cloudBias A S) u-mixedCloud p y q (cloudBias A S) v‖≤
      (1-Real.exp (-(P/32))/h^12)*‖u-v‖ := by
  have hpos : 0<h := by linarith only [hh]
  have Rpos : 0<R := by linarith only [Rbox.1]
  let V := ∑ j,q j*LongTails.Proofs.SeparableLogisticSecants.slope (cloudBias A S j)
  obtain ⟨lo,hi⟩ := bulk_weight q S hh hL ha hS hq hc
  have vpos : 0≤V := (by positivity : 0≤Real.exp (-(P/32))/4).trans lo
  have Rp : 1/h≤1 := (div_le_one hpos).mpr (by linarith only [hh])
  have Eneg := Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ)≤0)
  have Epos := Real.one_le_exp (by norm_num : (0:ℝ)≤1)
  have bound : 1/h*(Real.exp (-1)*V)/R≤1 := by
    apply (div_le_iff₀ Rpos).mpr
    have V1 : V≤1 := (le_mul_of_one_le_left vpos Epos).trans hi
    have H := mul_le_mul Rp (mul_le_mul Eneg V1 vpos (by norm_num)) (mul_nonneg (Real.exp_pos _).le vpos) (by norm_num)
    linarith only [H,Rbox.1]
  have H := contraction p y q (cloudBias A S) u v Rpos (one_div_nonneg.mpr hpos.le)
    (fun i => (one_div_nonneg.mpr hpos.le).trans (pmin i)) pmin pn yn frame hq hu hv hi bound
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply sub_le_sub_left
  change Real.exp (-(P/32))/h^12≤(1/h*(Real.exp (-1)*V)/R)/2
  rw [Real.exp_neg (1:ℝ)]
  have D : 8*h*Real.exp 1*R ≤ h^12 := by
    have B := mul_le_mul (le_of_lt Real.exp_one_lt_three) Rbox.2 Rpos.le (by norm_num)
    have N : 24≤h^3 := by nlinarith only [hh,mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith only [hh] : 1≤h) (n:=2)) hpos.le]
    nlinarith only [mul_le_mul_of_nonneg_left B (show 0≤8*h by positivity),mul_le_mul_of_nonneg_right N (pow_nonneg hpos.le 9)]
  have D' : 8*Real.exp 1*R≤h^11 := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    convert D using 1 <;> ring
  have L : Real.exp (-(P/32))/4≤V := lo
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right D' (Real.exp_pos (-(P/32))).le,
    mul_le_mul_of_nonneg_left L (pow_nonneg hpos.le 11)]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

noncomputable def gateDiff (A : Bool→ℝ) (S : Bool→ℝ) :=
  (∑ b,Real.sigmoid (biasTemp (A true) (S true) 4 b))-(∑ b,Real.sigmoid (biasTemp (A false) (S false) 4 b))

noncomputable def regular (p : I→ℝ) (y : I→E) (q : Bool×Bool→ℝ) (A : ℝ) (S B : Bool→ℝ)
    (a : ℝ) (v z : E) := mixedCloud p y q (cloudBias A S) z+(a*gateDiff B S) • v

lemma field_zero (p : I→ℝ) (y : I→E) (hz : ∑ i,p i • y i=0) (r : ℝ) : field p y r 0=0 := by
  unfold field
  simp only [inner_zero_left,sub_zero,mul_comm (p _),←smul_smul,←Finset.smul_sum,hz,smul_zero]

lemma bulk_radius (p : I→ℝ) (y : I→E) (q : Bool×Bool→ℝ) (A : ℝ) (S B : Bool→ℝ) (a : ℝ) (v z : E)
    {h P R : ℝ} (hh : 1024≤h) (hL : 262144*Real.log h≤P) (ha : |A|≤P/256)
    (hS : ∀ j,|S j-P|≤P/32) (hq : ∀ j,0≤q j) (hc : (∑ j,q j)∈Set.Icc (1:ℝ) (4*h))
    (pmin : ∀ i,1/h≤p i) (pn : ∑ i,p i=1) (yz : ∑ i,p i • y i=0) (yn : ∀ i,‖y i‖≤1)
    (Rbox : R∈Set.Icc (1:ℝ) (h^8)) (frame : ∀ w : E,∃ i,‖w‖^2≤R*⟪w,y i⟫^2)
    (hB : ∀ j,|B j|≤P/16) (hα : |a|≤h) (hv : ‖v‖≤1) (hz : ‖z‖≤Real.exp (-(P/16))) :
    ‖regular p y q A S B a v z‖≤Real.exp (-(P/16)) := by
  have hp : 0≤P := (mul_nonneg (by norm_num : 0≤(262144:ℝ)) (Real.log_nonneg (by linarith only [hh] : 1≤h))).trans hL
  have h₀ : 0<h := by linarith only [hh]
  have zr := hz.trans (Real.exp_le_one_iff.mpr (by linarith only [hp]))
  have Z : mixedCloud p y q (cloudBias A S) 0=0 := by simp [mixedCloud,field_zero p y yz]
  have H := cloud_regular p y q A S z 0 hh hL ha hS hq hc pmin pn yn Rbox frame zr (by simp)
  rw [Z,sub_zero,sub_zero] at H
  have G := gap hp (hB true) (hB false) (hS true) (hS false)
  have D : ‖(a*gateDiff B S) • v‖≤4*h*Real.exp (-(P/8)) := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    have H := mul_le_mul (mul_le_mul hα G (abs_nonneg _) h₀.le) hv (norm_nonneg v) (by positivity)
    change _≤_ at H
    unfold gateDiff
    exact H.trans_eq (by ring)
  have r1 : Real.exp (-(P/32))/h^12≤1 := by
    apply (div_le_one (pow_pos h₀ _)).mpr
    exact (Real.exp_le_one_iff.mpr (by linarith only [hp])).trans (one_le_pow₀ (by linarith only [hh]))
  have t := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr r1)
  unfold regular
  have R := (reserve hh hL).2.1
  exact (norm_add_le ..).trans ((add_le_add (H.trans t) D).trans (by linarith only [R]))

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

lemma bias_lip {A B S T K d : ℝ} (hd : 1≤d) (hA : |A-B|≤K) (hS : |S-T|≤K) (b : Bool) :
    |biasTemp A S d b - biasTemp B T d b|≤2*K := by
  have he : |flip b|=1 := by cases b <;> norm_num [flip]
  have H : |flip b*(S-T)/d|≤K := by
    rw [abs_div,abs_mul,he,one_mul,abs_of_pos (by linarith only [hd] : 0<d)]
    exact (div_le_self (abs_nonneg _) hd).trans hS
  rw [show biasTemp A S d b-biasTemp B T d b= -(A-B)-(flip b*(S-T)/d) by unfold biasTemp;ring]
  exact (abs_sub ..).trans (by rw [abs_neg];linarith only [H,hA])

lemma gate_lip {P K A B S T : ℝ} (_hp : 0≤P) (hA : |A|≤P/16) (hB : |B|≤P/16)
    (hS : |S-P|≤P/32) (hT : |T-P|≤P/32) (hab : |A-B|≤K) (hst : |S-T|≤K) (b : Bool) :
    |Real.sigmoid (biasTemp A S 4 b)-Real.sigmoid (biasTemp B T 4 b)|≤2*Real.exp (-(P/8))*K := by
  have L := bias_lip (by norm_num : (1:ℝ)≤4) hab hst b
  have sign (R M : ℝ) (hR : |R|≤P/16) (hM : |M-P|≤P/32) :
      (if b then biasTemp R M 4 b else -(biasTemp R M 4 b))≤ -(P/8) := by
    obtain ⟨b₀,b₁⟩ := abs_le.mp hR
    obtain ⟨m₀,m₁⟩ := abs_le.mp hM
    cases b <;> simp only [biasTemp,flip,Bool.false_eq_true,ite_false,neg_one_mul,ite_true,one_mul] <;> linarith only [b₀,b₁,m₀,m₁]
  have h := LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.cold_secant (sign A S hA hS) (sign B T hB hT)
  cases b
  · simp only [Bool.false_eq_true,ite_false,Real.sigmoid_neg,sub_sub_sub_cancel_left,neg_sub_neg,abs_sub_comm (biasTemp B T 4 false) (biasTemp A S 4 false)] at h
    calc _ = |(1-Real.sigmoid (biasTemp A S 4 false))-(1-Real.sigmoid (biasTemp B T 4 false))| := by rw [sub_sub_sub_cancel_left,abs_sub_comm]
         _ ≤ _ := by simpa only [sub_sub_sub_cancel_left,abs_sub_comm (biasTemp B T 4 false) (biasTemp A S 4 false)] using (h.trans (mul_le_mul_of_nonneg_left L (Real.exp_pos _).le)).trans_eq (show Real.exp (-(P/8))*(2*K)=2*Real.exp (-(P/8))*K by ring)
  · simp only [ite_true] at h
    exact (h.trans (mul_le_mul_of_nonneg_left L (Real.exp_pos _).le)).trans_eq (by ring)

lemma mixed_lip (p : I→ℝ) (y : I→E) (q : Bool×Bool→ℝ) (A B : ℝ) (S T : Bool→ℝ)
    (z : E) {K h : ℝ} (hA : |A-B|≤K) (hS : ∀ j,|S j-T j|≤K)
    (hQ : ∀ j,0≤q j) (hW : (∑ j,q j)≤4*h) (hp : ∀ i,0≤p i) (pn : ∑ i,p i=1)
    (yz : ∑ i,p i • y i=0) (yn : ∀ i,‖y i‖≤1) :
    ‖mixedCloud p y q (cloudBias A S) z-mixedCloud p y q (cloudBias B T) z‖≤8*h*‖z‖*K := by
  have pos := (abs_nonneg _).trans hA
  have loc (j : Bool×Bool) := (cloud_bias p y (cloudBias A S j) (cloudBias B T j) z hp pn yz yn).trans
    (mul_le_mul_of_nonneg_left (bias_lip (by norm_num : (1:ℝ)≤64) hA (hS j.1) j.2) (norm_nonneg z))
  unfold mixedCloud
  rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  simp_rw [←smul_sub]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ j,q j*(‖z‖*(2*K)) := Finset.sum_le_sum fun j _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hQ j)]
        exact mul_le_mul_of_nonneg_left (loc j) (hQ j)
       _ ≤ _ := by rw [←Finset.sum_mul];exact (mul_le_mul_of_nonneg_right hW (by positivity)).trans_eq (by ring)

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

lemma gates_vary {P K : ℝ} (B C S T : Bool→ℝ) (hp : 0≤P) (hB : ∀ j,|B j|≤P/16) (hC : ∀ j,|C j|≤P/16)
    (hS : ∀ j,|S j-P|≤P/32) (hT : ∀ j,|T j-P|≤P/32) (hb : ∀ j,|B j-C j|≤K) (hs : ∀ j,|S j-T j|≤K) :
    |gateDiff B S-gateDiff C T|≤8*Real.exp (-(P/8))*K := by
  let x j b := Real.sigmoid (biasTemp (B j) (S j) 4 b)
  let y j b := Real.sigmoid (biasTemp (C j) (T j) 4 b)
  have loc j : |(∑ b,x j b)-(∑ b,y j b)|≤4*Real.exp (-(P/8))*K := by
    rw [←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum (s:=Finset.univ) fun b _ => gate_lip hp (hB j) (hC j) (hS j) (hT j) (hb j) (hs j) b).trans_eq
    simp [];ring
  unfold gateDiff
  change |((∑ b,x true b)-∑ b,x false b)-((∑ b,y true b)-∑ b,y false b)|≤_
  rw [show ((∑ b,x true b)-∑ b,x false b)-((∑ b,y true b)-∑ b,y false b)=
    ((∑ b,x true b)-∑ b,y true b)-((∑ b,x false b)-∑ b,y false b) by ring]
  exact (abs_sub ..).trans (by linarith only [loc true,loc false])

lemma gate_vec (B C S T : Bool→ℝ) (a : ℝ) (v w : E) {P h K : ℝ} (hp : 0≤P)
    (hB : ∀ j,|B j|≤P/16) (hC : ∀ j,|C j|≤P/16)
    (hS : ∀ j,|S j-P|≤P/32) (hT : ∀ j,|T j-P|≤P/32) (hb : ∀ j,|B j-C j|≤K) (hs : ∀ j,|S j-T j|≤K)
    (ha : |a|≤h) (hv : ‖v‖≤1) (hw : ‖v-w‖≤K) :
    ‖(a*gateDiff B S) • v - (a*gateDiff C T) • w‖≤12*h*Real.exp (-(P/16))*K := by
  have k₀ := (norm_nonneg _).trans hw
  have h₀ := (abs_nonneg _).trans ha
  have H := gates_vary B C S T hp hB hC hS hT hb hs
  have G : |gateDiff C T|≤4*Real.exp (-(P/8)) := gap hp (hC _) (hC _) (hT _) (hT _)
  have H₁ := mul_le_mul (mul_le_mul ha H (abs_nonneg _) h₀) hv (norm_nonneg _) (by positivity)
  have H₂ := mul_le_mul (mul_le_mul ha G (abs_nonneg _) h₀) hw (norm_nonneg _) (by positivity)
  have eq : (a*gateDiff B S) • v-(a*gateDiff C T) • w=
      (a*(gateDiff B S-gateDiff C T)) • v+(a*gateDiff C T) • (v-w) := by rw [mul_sub,sub_smul,smul_sub]; abel
  rw [eq]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_mul]
  have small := Real.exp_le_exp.mpr (show -(P/8)≤ -(P/16) by linarith)
  nlinarith only [H₁,H₂,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small h₀) k₀]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
