import LongTails.Proofs.SeparableLogisticClockConstruction

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBridge
open LongTails.Proofs.SeparableLogisticSecants

lemma cold {X z : ℝ} (hz : X≤z) : Real.sigmoid (-z)≤Real.exp (-X) := by
  rw [Real.sigmoid_def,neg_neg,Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_le_exp.mpr hz])

lemma lip {X a b : ℝ} (ha : X≤a) (hb : X≤b) :
    |Real.sigmoid (-a)-Real.sigmoid (-b)|≤Real.exp (-X)*|a-b| := by
  obtain ⟨z,_,hm,he⟩ := secant (-a) (-b)
  have h := Real.sigmoid_strictMono.monotone (hm.trans (max_le (show -a≤ -X by linarith) (show -b≤ -X by linarith)))
  have s : slope z ≤ Real.exp (-X) :=
    (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith only [Real.sigmoid_nonneg z])).trans (h.trans (cold (le_refl X)))
  rw [he,abs_mul,abs_of_pos (positive z),show -a- -b= -(a-b) by ring,abs_neg]
  exact mul_le_mul_of_nonneg_right s (abs_nonneg _)

abbrev Positions := Bool → ℝ
noncomputable def raw (U s : ℝ) (x : Positions) (b : Bool) := U+4*s*(x true+x false)+x b

lemma raw_dist {U V s : ℝ} (hs : 0≤s) (x y : Positions) (b : Bool) :
    |raw U s x b-raw V s y b| ≤ |U-V|+(1+8*s)*dist x y := by
  have H (j : Bool) : |x j-y j| ≤ dist x y := by simpa only [Real.dist_eq] using dist_le_pi_dist x y j
  have h₁ := abs_add_le (x true-y true) (x false-y false)
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add (H true) (H false))) (by linarith : 0≤4*s)
  have h₃ := abs_add_le (U-V) (4*s*((x true-y true)+(x false-y false)))
  rw [abs_mul,abs_of_nonneg (by linarith : 0≤4*s)] at h₃
  have h₄ := abs_add_le ((U-V)+4*s*((x true-y true)+(x false-y false))) (x b-y b)
  rw [show raw U s x b-raw V s y b=(U-V)+4*s*((x true-y true)+(x false-y false))+(x b-y b) by unfold raw; ring]
  linarith only [H b,h₂,h₃,h₄]

lemma solve {U s X a : ℝ} (hs : 0≤s) (ha : 0≤a) (hU : X+1+8*s ≤ U)
    (hc : a*Real.exp (-X)*(1+8*s) ≤ 1/4) (t : Positions) (ht : ∀ j,|t j|≤1/2) :
    ∃ x : Positions,(∀ j,|x j|≤1) ∧ ∀ j,x j+a*Real.sigmoid (-raw U s x j)=t j := by
  let S := Metric.closedBall (0:Positions) 1
  have radius (x : S) (b : Bool) : |x.val b|≤1 := by
    have H : dist x.val 0 ≤ 1 := x.property
    simpa only [Real.dist_eq,Pi.zero_apply,sub_zero] using (dist_le_pi_dist x.val 0 b).trans H
  have lower (x : S) (b : Bool) : X≤raw U s x.val b := by
    unfold raw
    have H := add_le_add (abs_le.mp (radius x true)).1 (abs_le.mp (radius x false)).1
    linarith only [hU,(abs_le.mp (radius x b)).1,mul_le_mul_of_nonneg_left H (show 0≤4*s by linarith)]
  have coeff : a*Real.exp (-X) ≤ 1/4 := by
    have H := mul_nonneg (mul_nonneg ha (Real.exp_pos (-X)).le) (mul_nonneg (by norm_num : (0:ℝ)≤8) hs)
    linarith only [H,hc]
  let f : S → Positions := fun x b => t b-a*Real.sigmoid (-raw U s x.val b)
  have mapS (x : S) : f x ∈ S := by
    apply (dist_pi_le_iff (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro b
    change |t b-a*Real.sigmoid (-raw U s x.val b)-0|≤1
    rw [sub_zero]
    have L := abs_sub (t b) (a*Real.sigmoid (-raw U s x.val b))
    rw [abs_of_nonneg (mul_nonneg ha (Real.sigmoid_nonneg _))] at L
    linarith only [L,ht b,mul_le_mul_of_nonneg_left (cold (lower x b)) ha,coeff]
  let F : S → S := fun x => ⟨f x,mapS x⟩
  have hF : ContractingWith (1/4) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (f x) (f y) ≤ _*dist x.val y.val
    apply (dist_pi_le_iff (by positivity)).mpr
    intro b
    rw [Real.dist_eq]
    change |t b-a*Real.sigmoid (-raw U s x.val b)-(t b-a*Real.sigmoid (-raw U s y.val b))|≤ _
    rw [show t b-a*Real.sigmoid (-raw U s x.val b)-(t b-a*Real.sigmoid (-raw U s y.val b)) = -a*(Real.sigmoid (-raw U s x.val b)-Real.sigmoid (-raw U s y.val b)) by ring,abs_mul,abs_neg,abs_of_nonneg ha]
    have L := raw_dist (U:=U) (V:=U) hs x.val y.val b
    rw [sub_self,abs_zero,zero_add] at L
    have H := mul_le_mul_of_nonneg_left (lip (lower x b) (lower y b)) ha
    have h := mul_le_mul_of_nonneg_left L (mul_nonneg ha (Real.exp_pos (-X)).le)
    norm_num
    linarith only [H,h,mul_le_mul_of_nonneg_right hc (dist_nonneg (x:=x.val) (y:=y.val))]
  let : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  let : Nonempty S := ⟨⟨0,Metric.mem_closedBall_self (by norm_num)⟩⟩
  let x := hF.fixedPoint F
  refine ⟨x.val,radius x,fun b => ?_⟩
  have H := congrFun (congrArg Subtype.val hF.fixedPoint_isFixedPt) b
  change t b-a*Real.sigmoid (-raw U s x.val b)=x.val b at H
  linarith only [H]


lemma response {U V s X a : ℝ} (hs : 0≤s) (ha : 0≤a) (hc : a*Real.exp (-X)*(1+8*s) ≤ 1/4)
    (x y t u : Positions) (hx : ∀ b,X≤raw U s x b) (hy : ∀ b,X≤raw V s y b)
    (h₁ : ∀ b,x b+a*Real.sigmoid (-raw U s x b)=t b)
    (h₂ : ∀ b,y b+a*Real.sigmoid (-raw V s y b)=u b) :
    dist x y ≤ 2*(dist t u+a*Real.exp (-X)*|U-V|) := by
  let D := dist t u+a*Real.exp (-X)*|U-V|
  have hD : 0≤D := by dsimp [D]; positivity
  have H : dist x y ≤ D+dist x y/4 := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro b
    have T : |t b-u b|≤dist t u := by simpa only [Real.dist_eq] using dist_le_pi_dist t u b
    have G := mul_le_mul_of_nonneg_left (lip (hx b) (hy b)) ha
    have M := mul_le_mul_of_nonneg_left (raw_dist (U:=U) (V:=V) hs x y b) (mul_nonneg ha (Real.exp_pos (-X)).le)
    have eq : x b-y b=t b-u b-a*(Real.sigmoid (-raw U s x b)-Real.sigmoid (-raw V s y b)) := by linarith only [h₁ b,h₂ b]
    have A := abs_sub (t b-u b) (a*(Real.sigmoid (-raw U s x b)-Real.sigmoid (-raw V s y b)))
    rw [←eq,abs_mul,abs_of_nonneg ha] at A
    rw [Real.dist_eq]
    dsimp only [D]
    linarith only [A,T,G,M,mul_le_mul_of_nonneg_right hc (dist_nonneg (x:=x) (y:=y))]
  change dist x y≤2*D
  linarith only [H,hD]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ColdBridge
