import LongTails.Proofs.SeparableLogisticExtremeMargin.BulkDrive
import LongTails.Proofs.SeparableLogisticExtremeMargin.BurnAxes

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

noncomputable def orient (b : Bool) (x : ℝ) := if b then x else -x

lemma orient_risk {Q x : ℝ} (b : Bool) (h : orient b x≤ -Q) :
    |Real.sigmoid x-ideal b|≤Real.exp (-Q) := by
  cases b
  · change |Real.sigmoid x-1|≤_
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sigmoid_le_one _)),neg_sub,←Real.sigmoid_neg]
    exact LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap h
  · change |Real.sigmoid x-0|≤_
    rw [sub_zero,abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap h

lemma orient_secant {Q x y : ℝ} (b : Bool) (hx : orient b x≤ -Q) (hy : orient b y≤ -Q) :
    |Real.sigmoid x-Real.sigmoid y|≤Real.exp (-Q)*|x-y| := by
  have d := LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.cold_secant hx hy
  cases b
  · simp only [orient,Bool.false_eq_true,ite_false,Real.sigmoid_neg,sub_sub_sub_cancel_left,neg_sub_neg,abs_sub_comm y x,
      abs_sub_comm (Real.sigmoid y) (Real.sigmoid x)] at d
    exact d
  · exact d

lemma bulk_orient {P A S t : ℝ} (hP : 256≤P) (hA : |A|≤P/256) (hS : |S-P|≤P/32) (ht : |t|≤1) (b : Bool) :
    orient b (biasTemp A S 64 b-t)≤ -(P/256) := by
  obtain ⟨a₀,a₁⟩ := abs_le.mp hA
  obtain ⟨s₀,s₁⟩ := abs_le.mp hS
  obtain ⟨t₀,t₁⟩ := abs_le.mp ht
  cases b <;> simp only [orient,biasTemp,flip,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] <;>
    linarith only [hP,a₀,a₁,s₀,s₁,t₀,t₁]

noncomputable def occ (p : I→ℝ) (y : I→E) (A S : ℝ) (z : E) (b : Bool) :=
  ∑ i,p i*Real.sigmoid (biasTemp A S 64 b-⟪z,y i⟫)

lemma occ_cap (p : I→ℝ) (y : I→E) (A S : ℝ) (z : E) (b : Bool) {P : ℝ}
    (hP : 256≤P) (hA : |A|≤P/256) (hS : |S-P|≤P/32) (hz : ‖z‖≤1)
    (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) (hy : ∀ i,‖y i‖≤1) :
    |occ p y A S z b-ideal b|≤Real.exp (-(P/256)) := by
  have core (i : I) := orient_risk b (bulk_orient hP hA hS (show |⟪z,y i⟫|≤1 from
    (abs_real_inner_le_norm ..).trans ((mul_le_mul hz (hy i) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))) b)
  have eq : occ p y A S z b-ideal b=∑ i,p i*(Real.sigmoid (biasTemp A S 64 b-⟪z,y i⟫)-ideal b) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hn,one_mul];rfl
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ i,p i*Real.exp (-(P/256)) := Finset.sum_le_sum fun i _ => by
         rw [abs_mul,abs_of_nonneg (hp i)];exact mul_le_mul_of_nonneg_left (core i) (hp i)
       _ = _ := by rw [←Finset.sum_mul,hn,one_mul]

lemma occ_lip (p : I→ℝ) (y : I→E) (A B S T : ℝ) (z w : E) (b : Bool) {P K : ℝ}
    (hP : 256≤P) (hA : |A|≤P/256) (hB : |B|≤P/256) (hS : |S-P|≤P/32) (hT : |T-P|≤P/32) (hz : ‖z‖≤1) (hw : ‖w‖≤1)
    (ab : |A-B|≤K) (st : |S-T|≤K) (zw : ‖z-w‖≤K) (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) (hy : ∀ i,‖y i‖≤1) :
    |occ p y A S z b-occ p y B T w b|≤3*Real.exp (-(P/256))*K := by
  have innen (v : E) (i : I) : |⟪v,y i⟫|≤‖v‖ := (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (hy i))
  have raw (i) : |(biasTemp A S 64 b-⟪z,y i⟫)-(biasTemp B T 64 b-⟪w,y i⟫)|≤3*K := by
    rw [show (biasTemp A S 64 b-⟪z,y i⟫)-(biasTemp B T 64 b-⟪w,y i⟫)=(biasTemp A S 64 b-biasTemp B T 64 b)-⟪z-w,y i⟫ by rw [inner_sub_left];ring]
    exact (abs_sub ..).trans (by linarith only [bias_lip (show (1:ℝ)≤64 by norm_num) ab st b,(innen (z-w) i).trans zw])
  have cc (i) := (orient_secant b (bulk_orient hP hA hS ((innen z i).trans hz) b)
    (bulk_orient hP hB hT ((innen w i).trans hw) b)).trans (mul_le_mul_of_nonneg_left (raw i) (Real.exp_pos _).le)
  unfold occ
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ i,p i*(Real.exp (-(P/256))*(3*K)) := Finset.sum_le_sum fun i _ => by
         rw [abs_mul,abs_of_nonneg (hp i)];exact mul_le_mul_of_nonneg_left (cc i) (hp i)
       _ = _ := by rw [←Finset.sum_mul,hn,one_mul];ring

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

lemma handoff_gate {P Q C S D T : ℝ} (hP : 0≤P) (_hQ : 0≤Q) (hC : Q+1≤C) (hS : |S|≤2)
    (hD : |D|≤P/16) (hT : |T-P|≤P/32) (hg : Real.exp (-Q)≤1/16) (ht : Real.exp (-(P/8))≤1/16) :
    let coarse := ∑ b,Real.sigmoid (biasTemp D T 4 b)
    let cold := ∑ b,Real.sigmoid (biasTemp C S 4 b)
    |coarse-1|≤2*Real.exp (-(P/8)) ∧ 0≤cold ∧ cold≤2*Real.exp (-Q) ∧ 1/2≤coarse-cold := by
  have reg (b) := norm_gate hP hD hT b
  have Cb (b : Bool) : biasTemp C S 4 b≤ -Q := by
    cases b <;> simp only [biasTemp,flip,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul] <;>
      linarith only [hC,(abs_le.mp hS).1,(abs_le.mp hS).2]
  have trace (b : Bool) := LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap (Cb b)
  have coarse : |(∑ b,Real.sigmoid (biasTemp D T 4 b))-1|≤2*Real.exp (-(P/8)) := by
    have e : ∑ b,ideal b=1 := by norm_num [Fintype.sum_bool,ideal]
    rw [←e,←Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun b _ => reg b)).trans_eq (by simp ))
  have cold : (∑ b,Real.sigmoid (biasTemp C S 4 b))≤2*Real.exp (-Q) :=
    (Finset.sum_le_sum (s:=Finset.univ) (fun b _ => trace b)).trans_eq (by simp )
  exact ⟨coarse,Finset.sum_nonneg (fun b _ => Real.sigmoid_nonneg _),cold,
    by linarith only [(abs_le.mp coarse).1,cold,hg,ht]⟩

lemma field_state (p : I→ℝ) (y : I→E) (r : ℝ) (z w : E)
    (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) (yn : ∀ i,‖y i‖≤1) :
    ‖field p y r z-field p y r w‖≤‖z-w‖ := by
  have loc (i) : |Real.sigmoid (r-⟪z,y i⟫)-Real.sigmoid (r-⟪w,y i⟫)|≤‖z-w‖ := by
    obtain ⟨s,_,_,eq⟩ := LongTails.Proofs.SeparableLogisticSecants.secant (r-⟪z,y i⟫) (r-⟪w,y i⟫)
    rw [eq,abs_mul,abs_of_pos (LongTails.Proofs.SeparableLogisticSecants.positive _),sub_sub_sub_cancel_left,←inner_sub_left]
    exact (mul_le_of_le_one_left (abs_nonneg _) (slope_unit s)).trans ((abs_real_inner_le_norm ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (yn i)).trans_eq (norm_sub_rev ..)))
  unfold field
  rw [←Finset.sum_sub_distrib]
  simp_rw [←sub_smul,←mul_sub]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ i,p i*‖z-w‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp i)]
        exact (mul_le_of_le_one_right (mul_nonneg (hp i) (abs_nonneg _)) (yn i)).trans (mul_le_mul_of_nonneg_left (loc i) (hp i))
       _ = _ := by rw [←Finset.sum_mul,hn,one_mul]

lemma impulse (p : I→ℝ) (y : I→E) (r q : Bool×Bool→ℝ) (z : E) {h : ℝ}
    (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) (hz : ∑ i,p i • y i=0) (yn : ∀ i,‖y i‖≤1)
    (hq : ∀ j,0≤q j) (hs : (∑ j,q j)≤4*h) :
    ‖∑ j,q j • field p y (r j) z‖≤4*h*‖z‖ := by
  have f (j) := field_state p y (r j) z 0 hp hn yn
  simp only [field_zero p y hz,sub_zero] at f
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ j,q j*‖z‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hq j)];exact mul_le_mul_of_nonneg_left (f j) (hq j)
       _ ≤ _ := by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

noncomputable def population (p : I→ℝ) (y : I→E) (μ A : ℝ) (S : Bool→ℝ) (z : E) :=
  (μ/2)*(∑ j : Bool,∑ b : Bool,occ p y A (S j) z b)

lemma occ_cold (p : I→ℝ) (y : I→E) (A S : ℝ) (z : E) (b : Bool) {Q : ℝ}
    (hA : Q+2≤A) (hS : |S|≤2) (hz : ‖z‖≤1) (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) (hy : ∀ i,‖y i‖≤1) :
    occ p y A S z b∈Set.Icc (0:ℝ) (Real.exp (-Q)) := by
  have hb (i) : biasTemp A S 64 b-⟪z,y i⟫≤ -Q := by
    have hi := (abs_real_inner_le_norm z (y i)).trans ((mul_le_mul hz (hy i) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _))
    cases b <;> simp only [biasTemp,flip,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul] <;>
      linarith only [hA,(abs_le.mp hS).1,(abs_le.mp hS).2,(abs_le.mp hi).1]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Real.sigmoid_nonneg _)),?_⟩
  calc _ ≤ ∑ i,p i*Real.exp (-Q) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (LongTails.Proofs.SeparableLogisticExtremeMargin.ColdReplay.risk_cap (hb i)) (hp i)
       _ = _ := by rw [←Finset.sum_mul,hn,one_mul]

lemma sum_pair {u v : Bool→ℝ} {K : ℝ} (h : ∀ j,|u j-v j|≤K) :
    |(∑ i,u i)-(∑ i,v i)|≤2*K := by
  rw [←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (s:=Finset.univ) (fun b _ => h b)).trans_eq (by simp))

lemma population_reg (p : I→ℝ) (y : I→E) (μ A : ℝ) (S : Bool→ℝ) (z : E) {P : ℝ} (hμ : μ∈Set.Icc (0:ℝ) 1)
    (hP : 256≤P) (hA : |A|≤P/256) (hS : ∀ j,|S j-P|≤P/32) (hz : ‖z‖≤1)
    (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) (hy : ∀ i,‖y i‖≤1) :
    |population p y μ A S z-μ|≤2*Real.exp (-(P/256)) := by
  have pair j := sum_pair (fun b => occ_cap p y A (S j) z b hP hA (hS j) hz hp hn hy)
  have H := sum_pair pair
  have e : (∑ _ : Bool,∑ b:Bool,ideal b)=2 := by norm_num [Fintype.sum_bool,ideal]
  rw [e] at H
  rw [population,show (μ/2)*(∑ j,∑ b,occ p y A (S j) z b)-μ=(μ/2)*((∑ j,∑ b,occ p y A (S j) z b)-2) by ring,abs_mul,abs_of_nonneg (by linarith only [hμ.1])]
  exact (mul_le_mul (show μ/2≤1/2 by linarith only [hμ.2]) H (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma population_last (p : I→ℝ) (y : I→E) (μ A : ℝ) (S : Bool→ℝ) (z : E) {P Q : ℝ}
    (hμ : μ∈Set.Icc (0:ℝ) 1) (hP : 256≤P) (hA : |A|≤P/256) (hQ : Q+2≤A)
    (hS : |S true-P|≤P/32) (hT : |S false|≤2) (hz : ‖z‖≤1)
    (hp : ∀ i,0≤p i) (hn : ∑ i,p i=1) (hy : ∀ i,‖y i‖≤1) :
    |population p y μ A S z-μ/2|≤Real.exp (-(P/256))+Real.exp (-Q) := by
  have reg := sum_pair (fun b => occ_cap p y A (S true) z b hP hA hS hz hp hn hy)
  have rr : (∑ b,ideal b)=1 := by norm_num [Fintype.sum_bool,ideal]
  rw [rr] at reg
  have cc := sum_pair (v:=fun _ => 0) (fun b => show |occ p y A (S false) z b-0|≤Real.exp (-Q) by
    have h := occ_cold p y A (S false) z b hQ hT hz hp hn hy
    simpa only [sub_zero,abs_of_nonneg h.1] using h.2)
  simp only [Finset.sum_const_zero,sub_zero] at cc
  rw [population,Fintype.sum_bool]
  let r := ∑ b,occ p y A (S true) z b
  let c := ∑ b,occ p y A (S false) z b
  change |μ/2*(r+c)-μ/2|≤_
  rw [show μ/2*(r+c)-μ/2=μ/2*((r-1)+c) by ring,abs_mul,abs_of_nonneg (by linarith only [hμ.1])]
  have H := (abs_add_le (r-1) c).trans (add_le_add reg cc)
  exact (mul_le_mul (show μ/2≤1/2 by linarith only [hμ.2]) H (abs_nonneg _) (by norm_num)).trans_eq (by ring)

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
