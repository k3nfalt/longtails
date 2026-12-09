import LongTails.Proofs.SeparableLogisticLiftedInverse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.BurnOffsets
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace

lemma local_slope {x w : ℝ} (hw : |w| ≤ 1) :
    |slope (x+w)-slope x| ≤ Real.exp 1*slope x*|w| := by
  obtain ⟨z,h₁,h₂,he⟩ := secant (x+w) x
  have hz : |z-x| ≤ 1 := by
    have hl := le_min (show x-1 ≤ x+w by linarith only [(abs_le.mp hw).1]) (by linarith : x-1≤x)
    have hu := max_le (show x+w ≤ x+1 by linarith only [(abs_le.mp hw).2]) (by linarith : x≤x+1)
    exact abs_le.mpr ⟨by linarith only [hl,h₁],by linarith only [h₂,hu]⟩
  have hm := (multiplicative hz).2
  have hs : |1-Real.sigmoid (x+w)-Real.sigmoid x| ≤ 1 := abs_le.mpr ⟨by linarith only [Real.sigmoid_le_one (x+w),Real.sigmoid_le_one x],by linarith only [Real.sigmoid_nonneg (x+w),Real.sigmoid_nonneg x]⟩
  rw [show slope (x+w)-slope x=(Real.sigmoid (x+w)-Real.sigmoid x)*(1-Real.sigmoid (x+w)-Real.sigmoid x) by unfold LongTails.Proofs.SeparableLogisticSecants.slope; ring,abs_mul,
    he,show x+w-x=w by ring,abs_mul,abs_of_pos (positive _)]
  exact (mul_le_of_le_one_right (mul_nonneg (positive _).le (abs_nonneg _)) hs).trans (mul_le_mul_of_nonneg_right hm (abs_nonneg _))

lemma offset {x y w : ℝ} (hxy : |x-y| ≤ 1) (hw : |w| ≤ 1) :
    |(Real.sigmoid (x+w)-Real.sigmoid x)-(Real.sigmoid (y+w)-Real.sigmoid y)| ≤
      (Real.exp 1)^2*slope x*|w| *|x-y| := by
  let F := fun t : ℝ => Real.sigmoid (t+w)-Real.sigmoid t
  let V := fun t : ℝ => slope (t+w)-slope t
  have hder (t : ℝ) : HasDerivAt F (V t) t := by
    dsimp only [F,V]
    convert ((Real.hasDerivAt_sigmoid (t+w)).comp t ((hasDerivAt_id t).add_const w)).sub (Real.hasDerivAt_sigmoid t) using 1 <;> first | rfl | simp [LongTails.Proofs.SeparableLogisticSecants.slope]
  let I := Set.Icc (min x y) (max x y)
  have bound (t : ℝ) (ht : t ∈ I) : ‖V t‖ ≤ (Real.exp 1)^2*slope x*|w| := by
    have h₁ := le_min (show x-1 ≤ x by linarith) (show x-1 ≤ y by linarith only [(abs_le.mp hxy).2])
    have h₂ := max_le (show x ≤ x+1 by linarith) (show y ≤ x+1 by linarith only [(abs_le.mp hxy).1])
    have htx : |t-x| ≤ 1 := abs_le.mpr ⟨by linarith only [h₁,ht.1],by linarith only [h₂,ht.2]⟩
    rw [Real.norm_eq_abs]
    apply (local_slope hw).trans
    have M := mul_le_mul_of_nonneg_left (multiplicative htx).2 (Real.exp_pos 1).le
    have H := mul_le_mul_of_nonneg_right M (abs_nonneg w)
    linarith only [H]
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=I) (f:=F) (f':=V)
    (fun t _ => (hder t).hasDerivWithinAt) bound (convex_Icc ..)
    (show y∈I from ⟨min_le_right ..,le_max_right ..⟩) (show x∈I from ⟨min_le_left ..,le_max_left ..⟩)
  simpa only [F,Real.norm_eq_abs] using H

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

lemma cloud (y : ι → E) (p : ι → ℝ) (w : E) {A B : ℝ} (hAB : |A-B| ≤ 1)
    (hy : ∀ i,‖y i‖ ≤ 1) (hp : ∀ i,0 ≤ p i) (hs : ∑ i,p i=1) (hz : ∑ i,p i • y i=0) (hw : ‖w‖ ≤ 1) :
    ‖∑ i,(p i*(Real.sigmoid (A+⟪w,y i⟫)-Real.sigmoid (B+⟪w,y i⟫))) • y i‖ ≤
      (Real.exp 1)^2*slope A*‖w‖*|A-B| := by
  let v (i : ι) := ⟪w,y i⟫
  let Δ := Real.sigmoid A-Real.sigmoid B
  let T (i : ι) := (Real.sigmoid (A+v i)-Real.sigmoid A)-(Real.sigmoid (B+v i)-Real.sigmoid B)
  let C := (Real.exp 1)^2*slope A*‖w‖*|A-B|
  have hn (i : ι) : |v i| ≤ ‖w‖ := (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hy i))
  have ht (i : ι) : |T i| ≤ C := by
    apply (offset hAB ((hn i).trans hw)).trans
    dsimp only [C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn i) (mul_nonneg (sq_nonneg _) (positive _).le)) (abs_nonneg _)
  have heq (i : ι) : (p i*(Real.sigmoid (A+⟪w,y i⟫)-Real.sigmoid (B+⟪w,y i⟫))) • y i =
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


noncomputable def remainder (x a : ℝ) := Real.sigmoid (x+a)-Real.sigmoid x-slope x*a

lemma remainder_lip {x a b r : ℝ} (ha : |a|≤r) (hb : |b|≤r) (hr : r≤1) :
    |remainder x a-remainder x b| ≤ Real.exp 1*slope x*r*|a-b| := by
  obtain ⟨z,hl,hu,he⟩ := secant (x+a) (x+b)
  have h₁ := le_min (show x-r≤x+a by linarith only [(abs_le.mp ha).1]) (show x-r≤x+b by linarith only [(abs_le.mp hb).1])
  have h₂ := max_le (show x+a≤x+r by linarith only [(abs_le.mp ha).2]) (show x+b≤x+r by linarith only [(abs_le.mp hb).2])
  have hz : |z-x| ≤ r := abs_le.mpr ⟨by linarith only [h₁,hl],by linarith only [h₂,hu]⟩
  have S := local_slope (x:=x) (hz.trans hr)
  rw [show x+(z-x)=z by ring] at S
  have eq : remainder x a-remainder x b=(slope z-slope x)*(a-b) := by
    unfold remainder
    linarith only [he]
  rw [eq,abs_mul]
  exact mul_le_mul_of_nonneg_right (S.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg (Real.exp_pos _).le (positive x).le))) (abs_nonneg _)

lemma mirror_lip {x a a' b b' r : ℝ} (ha : |a| ≤ r) (ha' : |a'| ≤ r)
    (hb : |b| ≤ r) (hb' : |b'| ≤ r) (hr : 2*r≤1) (sgn : ℝ) (hsgn : |sgn|≤1) :
    |((remainder x (a+b)+sgn*remainder x (a-b))/2)-((remainder x (a'+b')+sgn*remainder x (a'-b'))/2)| ≤
      Real.exp 1*slope x*(2*r)*(|a-a'|+|b-b'|) := by
  have hpos : 0 ≤ Real.exp 1*slope x*(2*r) := by positivity [le_trans (abs_nonneg a) ha,positive x]
  have p := remainder_lip (x:=x) (show |a+b| ≤ 2*r by linarith only [ha,hb,abs_add_le a b]) (show |a'+b'| ≤ 2*r by linarith only [ha',hb',abs_add_le a' b']) hr
  have m := remainder_lip (x:=x) (show |a-b| ≤ 2*r by linarith only [ha,hb,abs_sub a b]) (show |a'-b'| ≤ 2*r by linarith only [ha',hb',abs_sub a' b']) hr
  rw [show a+b-(a'+b')=(a-a')+(b-b') by ring] at p
  rw [show a-b-(a'-b')=(a-a')-(b-b') by ring] at m
  have p' := p.trans (mul_le_mul_of_nonneg_left (abs_add_le (a-a') (b-b')) hpos)
  have m' := m.trans (mul_le_mul_of_nonneg_left (abs_sub (a-a') (b-b')) hpos)
  let u := remainder x (a+b)-remainder x (a'+b')
  let v := remainder x (a-b)-remainder x (a'-b')
  have hsum := abs_add_le u (sgn*v)
  rw [abs_mul] at hsum
  have H := mul_le_of_le_one_left (abs_nonneg v) hsgn
  rw [show (remainder x (a+b)+sgn*remainder x (a-b))/2-(remainder x (a'+b')+sgn*remainder x (a'-b'))/2=(u+sgn*v)/2 by dsimp only [u,v]; ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change |u| ≤ _ at p'; change |v| ≤ _ at m'
  linarith only [p',m',hsum,H]

lemma mirror_exact (x a b : ℝ) (s : Bool) :
    let r := if s then (1:ℝ) else -1
    (Real.sigmoid (x+a+b)+r*Real.sigmoid (x+a-b))/2 =
      (if s then Real.sigmoid x+slope x*a else slope x*b) +
        (remainder x (a+b)+r*remainder x (a-b))/2 := by
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,remainder] <;>
    rw [show x+(a+b)=x+a+b by ring,show x+(a-b)=x+a-b by ring] <;> ring

end LongTails.Proofs.SeparableLogisticExtremeMargin.BurnOffsets

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.BurnOffsets
open LongTails.Proofs.SeparableLogisticSecants

noncomputable def diffStep (a B D : ℝ) := D+a*(Real.sigmoid (B-D/2)-Real.sigmoid (B+D/2))

lemma diff_nonexpansive {X B a D E : ℝ} (hB : B+1≤ -X) (ha : 0≤a) (hc : a*Real.exp (-X)≤1)
    (hD : |D| ≤ 1) (hE : |E| ≤ 1) : |diffStep a B D-diffStep a B E|≤|D-E| := by
  obtain ⟨u,_,hu,heu⟩ := secant (B-D/2) (B-E/2)
  obtain ⟨v,_,hv,hev⟩ := secant (B+D/2) (B+E/2)
  have c (z : ℝ) (hz : z≤ -X) : slope z ≤ Real.exp (-X) := by
    have H := Real.sigmoid_strictMono.monotone hz
    have Q : Real.sigmoid (-X)≤Real.exp (-X) := by
      rw [Real.sigmoid_def,neg_neg,Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (by linarith)
    exact (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith only [Real.sigmoid_nonneg z])).trans (H.trans Q)
  have c₁ := c u (hu.trans (max_le (by linarith only [hB,(abs_le.mp hD).1]) (by linarith only [hB,(abs_le.mp hE).1])))
  have c₂ := c v (hv.trans (max_le (by linarith only [hB,(abs_le.mp hD).2]) (by linarith only [hB,(abs_le.mp hE).2])))
  have eq : diffStep a B D-diffStep a B E=(1-a*(slope u+slope v)/2)*(D-E) := by
    unfold diffStep
    linarith only [congrArg (fun q : ℝ => a*q) heu,congrArg (fun q : ℝ => a*q) hev]
  rw [eq,abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left c₁ ha,mul_le_mul_of_nonneg_left c₂ ha,hc]
  · linarith only [mul_nonneg ha (positive u).le,mul_nonneg ha (positive v).le]

lemma diff_base {a D B B' X : ℝ} (ha : 0≤a) (hD : |D|≤1) (hB : B≤ -X) (hB' : B'≤ -X) :
    |diffStep a B D-diffStep a B' D| ≤ 2*a*Real.exp (1-X) * |D| * |B-B'| := by
  let F := fun u : ℝ => Real.sigmoid (u-D/2)-Real.sigmoid (u+D/2)
  let V : ℝ → ℝ := fun u => LongTails.Proofs.SeparableLogisticSecants.slope (u-D/2)-LongTails.Proofs.SeparableLogisticSecants.slope (u+D/2)
  have hder (u : ℝ) : HasDerivAt F (V u) u := by
    dsimp only [F,V]
    convert ((Real.hasDerivAt_sigmoid (u-D/2)).comp u ((hasDerivAt_id u).sub_const (D/2))).sub
      ((Real.hasDerivAt_sigmoid (u+D/2)).comp u ((hasDerivAt_id u).add_const (D/2))) using 1 <;> first | rfl | simp [LongTails.Proofs.SeparableLogisticSecants.slope]
  let I := Set.Icc (min B B') (max B B')
  have bound (u : ℝ) (hu : u∈I) : ‖V u‖ ≤ 2*Real.exp (1-X)*|D| := by
    have hb := hu.2.trans (max_le hB hB')
    have hsl : LongTails.Proofs.SeparableLogisticSecants.slope u≤Real.exp (-X) := by
      have H := Real.sigmoid_strictMono.monotone hb
      have Q : Real.sigmoid (-X)≤Real.exp (-X) := by rw [Real.sigmoid_def,neg_neg,Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (by linarith)
      exact (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith only [Real.sigmoid_nonneg u])).trans (H.trans Q)
    have hp : |D/2|≤1 := by rw [abs_div]; norm_num; linarith only [hD]
    have H₁ := local_slope (x:=u) (w:=D/2) hp
    have H₂ := local_slope (x:=u) (w:= -(D/2)) (by simpa only [abs_neg] using hp)
    have e : Real.exp (1-X)=Real.exp 1*Real.exp (-X) := by rw [sub_eq_add_neg,Real.exp_add]
    change |LongTails.Proofs.SeparableLogisticSecants.slope (u-D/2)-LongTails.Proofs.SeparableLogisticSecants.slope (u+D/2)|≤_
    have L := abs_sub (LongTails.Proofs.SeparableLogisticSecants.slope (u-D/2)-LongTails.Proofs.SeparableLogisticSecants.slope u) (LongTails.Proofs.SeparableLogisticSecants.slope (u+D/2)-LongTails.Proofs.SeparableLogisticSecants.slope u)
    rw [show LongTails.Proofs.SeparableLogisticSecants.slope (u-D/2)-LongTails.Proofs.SeparableLogisticSecants.slope u-(LongTails.Proofs.SeparableLogisticSecants.slope (u+D/2)-LongTails.Proofs.SeparableLogisticSecants.slope u)=LongTails.Proofs.SeparableLogisticSecants.slope (u-D/2)-LongTails.Proofs.SeparableLogisticSecants.slope (u+D/2) by ring] at L
    rw [abs_neg,←sub_eq_add_neg] at H₂
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at H₁ H₂
    rw [e]
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsl (Real.exp_pos 1).le) (abs_nonneg D)
    linarith only [H₁,H₂,L,H,mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.exp_pos (-X)).le) (abs_nonneg D)]
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s:=I) (f:=F) (f':=V)
    (fun t _ => (hder t).hasDerivWithinAt) bound (convex_Icc ..)
    (show B'∈I from ⟨min_le_right ..,le_max_right ..⟩) (show B∈I from ⟨min_le_left ..,le_max_left ..⟩)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at H
  rw [show diffStep a B D-diffStep a B' D=a*(F B-F B') by unfold diffStep F; ring,abs_mul,abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_left H ha]

end LongTails.Proofs.SeparableLogisticExtremeMargin.BurnOffsets
