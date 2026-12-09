import LongTails.Proofs.SeparableLogisticClockConstruction

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.HighClock
open LongTails.Proofs.SeparableLogisticSecants

noncomputable def high (h P B A x : ℝ) := x+h*(P*Real.sigmoid (-A-x)-B)

lemma cold {X z : ℝ} (hz : X ≤ z) : Real.sigmoid (-z) ≤ Real.exp (-X) := by
  rw [Real.sigmoid_def,neg_neg,Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith [Real.exp_le_exp.mpr hz])

lemma existence {h P B A y : ℝ} (hh : 2^50 ≤ h) (hA : 0 ≤ A)
    (hP : 0 ≤ P) (hB : 1/2048 ≤ B) (hy : -h/2^19 ≤ y)
    (hsmall : h*P*Real.exp (-h/4096) ≤ 1) :
    ∃ x ∈ Set.Icc (y+h*B-1) (y+h*B), high h P B A x=y := by
  have hpos : 0 ≤ h := by linarith
  have hbeg : h/4096 ≤ y+h*B-1 := by nlinarith only [hh,hB,hy,mul_le_mul_of_nonneg_left hB hpos]
  have he := cold (X := h/4096) (z := A+(y+h*B-1)) (by linarith)
  rw [show -(A+(y+h*B-1))= -A-(y+h*B-1) by ring] at he
  have hmul := mul_le_mul_of_nonneg_left he (mul_nonneg hpos hP)
  rw [neg_div] at hsmall
  have hleft : high h P B A (y+h*B-1) ≤ y := by unfold high; nlinarith only [hmul,hsmall]
  have hright : y ≤ high h P B A (y+h*B) := by
    unfold high; nlinarith only [mul_nonneg (mul_nonneg hpos hP) (Real.sigmoid_nonneg (-A-(y+h*B)))]
  apply intermediate_value_Icc (by linarith : y+h*B-1 ≤ y+h*B) _ ⟨hleft,hright⟩
  unfold high; fun_prop

lemma lipschitz {h P B A A' x x' X : ℝ} (hx : X ≤ A+x) (hx' : X ≤ A'+x')
    (hP : 0 ≤ h*P) (hs : h*P*Real.exp (-X) ≤ 1/2) :
    |x-x'| ≤ 2*(|high h P B A x-high h P B A' x'|+h*P*Real.exp (-X)*|A-A'|) := by
  obtain ⟨z,hz₁,hz₂,he⟩ := secant (-A-x) (-A'-x')
  have hz : z ≤ -X := hz₂.trans (max_le (by linarith) (by linarith))
  have hsg := Real.sigmoid_strictMono.monotone hz
  have hsl : slope z ≤ Real.exp (-X) :=
    (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith [Real.sigmoid_nonneg z])).trans (hsg.trans (cold (le_refl X)))
  have m := mul_le_mul_of_nonneg_left hsl hP
  have hp := (positive z).le
  have es : x-x'=high h P B A x-high h P B A' x'+h*P*slope z*((A-A')+(x-x')) := by
    unfold high
    nlinarith only [congrArg (fun k : ℝ => h*P*k) he]
  have hb := (congrArg abs es).le.trans (abs_add_le ..)
  rw [abs_mul,abs_of_nonneg (mul_nonneg hP hp)] at hb
  have le := mul_le_mul m (abs_add_le (A-A') (x-x')) (abs_nonneg _) (mul_nonneg hP (Real.exp_pos _).le)
  nlinarith only [hb,le,mul_le_mul_of_nonneg_right hs (abs_nonneg (x-x'))]

end LongTails.Proofs.SeparableLogisticExtremeMargin.HighClock

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.PairedClock
open LongTails.Proofs.SeparableLogisticExtremeMargin.HighClock
open LongTails.Proofs.SeparableLogisticClockLow
open LongTails.Proofs.SeparableLogisticClockSensitivity

lemma pair {h P B U s y v : ℝ} (hh : 2^52 ≤ h)
    (hP : P ∈ Set.Icc (1/64:ℝ) (1/16)) (hB : B ∈ Set.Icc (1/2048:ℝ) (1/512))
    (hs : s ∈ Set.Icc (0:ℝ) (1/2^24)) (hU : U ∈ Set.Icc (h*s) (h/2^22))
    (hy : y ∈ Set.Icc (-h/2^18) (h/128)) (hv : v ∈ Set.Icc (-h/2^19) 32)
    (hc : h*P*Real.exp (-h/4096) ≤ 1/2) :
    ∃ A Z H : ℝ,A ∈ Set.Icc (U-h*s) (U+h*s) ∧ Z ∈ Set.Icc (-16:ℝ) 8 ∧
      H ∈ Set.Icc (v+h*B-1) (v+h*B) ∧ high h P B A H=v ∧ low h P 0 B A Z=y ∧
      A=U+4*s*(H+(-A-Z)) := by
  let J := Set.Icc (U-h*s) (U+h*s)
  have hpos : 0 ≤ h := by linarith
  have hp : 0 ≤ P := by linarith [hP.1]
  have hs' : 0 ≤ h*s := mul_nonneg hpos hs.1
  have hsmall : h*s ≤ h/2^24 := by nlinarith only [mul_le_mul_of_nonneg_left hs.2 hpos]
  have hw (A : J) : A.val ∈ Set.Icc 0 (h/2^20) := by
    obtain ⟨h₁,h₂⟩ := A.property
    constructor <;> linarith only [h₁,h₂,hU.1,hU.2,hsmall,hpos]
  have hhi (A : J) := existence (by linarith : 2^50 ≤ h) (hw A).1 hp hB.1 hv.1 (by linarith : h*P*Real.exp (-h/4096) ≤ 1)
  have hlo (A : J) := exists_low (by linarith : 2^50 ≤ h) hP (show (0:ℝ)∈Set.Icc 0 (1/256) by norm_num) hB (hw A) hy
  let H (A : J) := Classical.choose (hhi A)
  let Z (A : J) := Classical.choose (hlo A)
  have highspec (A : J) := Classical.choose_spec (hhi A)
  have lowspec (A : J) := Classical.choose_spec (hlo A)
  have hcap (A : J) : H A ∈ Set.Icc (h/4096) (h/128) := by
    obtain ⟨h₁,h₂⟩ := (highspec A).1
    change h/4096 ≤ H A ∧ H A ≤ h/128
    change v+h*B-1 ≤ H A at h₁; change H A ≤ v+h*B at h₂
    constructor <;> linarith only [hh,h₁,h₂,hv.1,hv.2,mul_le_mul_of_nonneg_left hB.1 hpos,mul_le_mul_of_nonneg_left hB.2 hpos]
  have mapJ (A : J) : U+4*s*(H A+(-A.val-Z A)) ∈ J := by
    have h₁ := (hcap A).1; have h₂ := (hcap A).2
    have h₃ : -16 ≤ Z A := (lowspec A).1.1
    have h₄ : Z A ≤ 8 := (lowspec A).1.2
    have ext : H A+(-A.val-Z A) ∈ Set.Icc (-h/4) (h/4) := by
      constructor <;> linarith only [hh,h₁,h₂,h₃,h₄,(hw A).1,(hw A).2]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right ext.1 hs.1,mul_le_mul_of_nonneg_right ext.2 hs.1]
  let F : J → J := fun A => ⟨_,mapJ A⟩
  have cF : ContractingWith (1/2) F := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun A D => ?_⟩
    have pA : h/4096 ≤ A.val+H A := by linarith only [(hcap A).1,(hw A).1]
    have pD : h/4096 ≤ D.val+H D := by linarith only [(hcap D).1,(hw D).1]
    have hcc : h*P*Real.exp (-(h/4096)) ≤ 1/2 := by simpa only [neg_div] using hc
    have hi := lipschitz (B := B) pA pD (mul_nonneg hpos hp) hcc
    change |H A-H D| ≤ 2*(|high h P B A.val (H A)-high h P B D.val (H D)|+h*P*Real.exp (-(h/4096))*|A.val-D.val|) at hi
    have h₁ : high h P B A.val (H A)=v := (highspec A).2
    have h₂ : high h P B D.val (H D)=v := (highspec D).2
    rw [h₁,h₂,sub_self,abs_zero,zero_add] at hi
    have hl := tame (by linarith : 2^50 ≤ h) hP.1 (show 0 ≤ (0:ℝ) by norm_num)
      (lowspec A).1 (lowspec D).1 (lowspec A).2 (lowspec D).2
    change |Z A-Z D| ≤ 2^48/h*|y-y|+(2^48/h+2^49*0)*|A.val-D.val| at hl
    simp only [sub_self,abs_zero,mul_zero,zero_add,add_zero] at hl
    have sm : 2^48/h ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have him : |H A-H D| ≤ |A.val-D.val| := by
      linarith only [hi,mul_le_mul_of_nonneg_right hcc (abs_nonneg (A.val-D.val))]
    have hlm := hl.trans ((mul_le_mul_of_nonneg_right sm (abs_nonneg (A.val-D.val))).trans (le_of_eq (one_mul _)))
    have hd : |H A+(-A.val-Z A)-(H D+(-D.val-Z D))| ≤ 3*|A.val-D.val| := by
      rw [show H A+(-A.val-Z A)-(H D+(-D.val-Z D))=(H A-H D)-(A.val-D.val)-(Z A-Z D) by ring]
      linarith only [him,hlm,abs_sub (H A-H D) (A.val-D.val),abs_sub (H A-H D-(A.val-D.val)) (Z A-Z D)]
    change |U+4*s*(H A+(-A.val-Z A))-(U+4*s*(H D+(-D.val-Z D)))| ≤ _*|A.val-D.val|
    rw [show U+4*s*(H A+(-A.val-Z A))-(U+4*s*(H D+(-D.val-Z D)))=4*s*(H A+(-A.val-Z A)-(H D+(-D.val-Z D))) by ring,
      abs_mul,abs_of_nonneg (show 0 ≤ 4*s by linarith [hs.1])]
    norm_num
    have coeff : 12*s ≤ 1/2 := by linarith only [hs.2]
    calc _ ≤ (4*s)*(3*|A.val-D.val|) := mul_le_mul_of_nonneg_left hd (by linarith only [hs.1])
         _ = (12*s)*|A.val-D.val| := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right coeff (abs_nonneg _)
  let : Nonempty J := ⟨⟨U,by constructor <;> linarith⟩⟩
  let : CompleteSpace J := isClosed_Icc.completeSpace_coe
  let A := cF.fixedPoint F
  refine ⟨A.val,Z A,H A,A.property,(lowspec A).1,(highspec A).1,(highspec A).2,(lowspec A).2,?_⟩
  exact (congrArg Subtype.val cF.fixedPoint_isFixedPt).symm

lemma alternating_slice {A H L U y v : ℝ} (hA : A ≤ U+(H+L)/2048)
    (hH : H ≤ 2*v+A) (hL : L ≤ y/16+(17/16)*A) (hy : 0 ≤ y)
    (hU : 0 ≤ U) : max H (4*L) ≤ (3/4)*max y (4*v)+8*U := by
  have h₁ := le_max_left y (4*v)
  have h₂ := le_max_right y (4*v)
  apply max_le <;> linarith only [hA,hH,hL,h₁,h₂,hy,hU]

lemma path_response {U : ℝ} (hn : 0 ≤ U) (W : ℕ → ℝ) (T : ℕ)
    (hW : 0 ≤ W 0) (hstep : ∀ i<T,W (i+1) ≤ 3/4*W i+8*U) :
    ∀ i≤T,W i ≤ W 0+32*U := by
  intro i
  induction i with
  | zero => intro _; linarith
  | succ i ih =>
    intro hi
    linarith only [ih (by omega), hstep i (by omega), hW]


structure States (h : ℝ) where
  H : ℝ
  L : ℝ
  highBounds : H ∈ Set.Icc (-1:ℝ) (h/256)
  lowBounds : L ∈ Set.Icc (-h/2^20) 17

structure Edge (h P B s U eH eL : ℝ) (y x : States h) : Prop where
  highEq : high h P B (U+4*s*(x.H+x.L)) x.H+eH=y.L
  lowEq : high h P B (U+4*s*(x.H+x.L)) x.L+eL=y.H
  stripH : h/4096 ≤ x.H
  sumBand : x.H+x.L ∈ Set.Icc (h*B-h/2^18) (h*B+35)
  zBand : -(U+4*s*(x.H+x.L))-x.L ∈ Set.Icc (-16:ℝ) 8

lemma edge {h P B s U eH eL : ℝ} (hh : 2^52 ≤ h)
    (hP : P ∈ Set.Icc (1/64:ℝ) (1/16)) (hB : B ∈ Set.Icc (1/2048:ℝ) (1/512))
    (hs : s ∈ Set.Icc (0:ℝ) (1/2^24)) (hU : U ∈ Set.Icc (h*s) (h/2^22))
    (hc : h*P*Real.exp (-h/4096) ≤ 1/2) (hE : |eH| ≤ 1) (he : |eL| ≤ 1) (y : States h) :
    ∃ x,Edge h P B s U eH eL y x := by
  obtain ⟨A,Z,H,hA,hZ,hH,hhi,hlo,hu⟩ := pair hh hP hB hs hU
    (show y.H-eL ∈ Set.Icc (-h/2^18) (h/128) by constructor <;> linarith only [y.highBounds.1,y.highBounds.2,(abs_le.mp he).1,(abs_le.mp he).2,hh])
    (show y.L-eH ∈ Set.Icc (-h/2^19) 32 by constructor <;> linarith only [y.lowBounds.1,y.lowBounds.2,(abs_le.mp hE).1,(abs_le.mp hE).2,hh]) hc
  have hpos : 0 ≤ h := by linarith
  have hapos : 0 ≤ A := by linarith only [hA.1,hU.1]
  have hau : A ≤ h/2^22+h/2^24 := by nlinarith only [hA.2,hU.2,mul_le_mul_of_nonneg_left hs.2 hpos]
  have hHB : H ∈ Set.Icc (h/4096) (h/256) := by
    constructor <;> linarith only [hh,hH.1,hH.2,y.lowBounds.1,y.lowBounds.2,(abs_le.mp hE).1,(abs_le.mp hE).2,mul_le_mul_of_nonneg_left hB.1 hpos,mul_le_mul_of_nonneg_left hB.2 hpos]
  have hLB : -A-Z ∈ Set.Icc (-h/2^20) 17 := by constructor <;> linarith only [hh,hapos,hau,hZ.1,hZ.2]
  let x : States h := ⟨H,-A-Z,⟨by linarith only [hHB.1,hh],hHB.2⟩,hLB⟩
  refine ⟨x,?_⟩
  have hup : U+4*s*(x.H+x.L)=A := hu.symm
  constructor
  · rw [hup]
    change high h P B A H+eH=y.L
    linarith only [hhi]
  · rw [hup]
    change high h P B A (-A-Z)+eL=y.H
    unfold high
    rw [show -A-(-A-Z)=Z by ring]
    unfold low at hlo
    linarith only [hlo]
  · exact hHB.1
  · change H+(-A-Z) ∈ _
    constructor <;> linarith only [hh,hH.1,hH.2,hLB.1,hLB.2,y.lowBounds.1,y.lowBounds.2,(abs_le.mp hE).1,(abs_le.mp hE).2]
  · rw [hup]
    change -A-(-A-Z) ∈ _
    simpa only [show -A-(-A-Z)=Z by ring] using hZ

lemma path {h P B s : ℝ} (hh : 2^52 ≤ h)
    (hP : P ∈ Set.Icc (1/64:ℝ) (1/16)) (hB : B ∈ Set.Icc (1/2048:ℝ) (1/512))
    (hs : s ∈ Set.Icc (0:ℝ) (1/2^24)) (hc : h*P*Real.exp (-h/4096) ≤ 1/2)
    (U eH eL : ℕ → ℝ) (hu : ∀ t,U t ∈ Set.Icc (h*s) (h/2^22))
    (he : ∀ t,|eH t| ≤ 1) (he' : ∀ t,|eL t| ≤ 1) (start : States h) :
    ∃ z : ℕ → States h,z 0=start ∧ ∀ t,Edge h P B s (U t) (eH t) (eL t) (z t) (z (t+1)) := by
  choose step hstep using fun (t : ℕ) (y : States h) => edge hh hP hB hs (hu t) hc (he t) (he' t) y
  let z : ℕ → States h := Nat.rec (motive := fun _ => States h) start step
  exact ⟨z,rfl,fun t => hstep t (z t)⟩

lemma edge_response {h P B s U V eH eL fH fL : ℝ} {y x z w : States h}
    (hh : 2^52 ≤ h) (hP : P ∈ Set.Icc (1/64:ℝ) (1/16))
    (hs : s ∈ Set.Icc (0:ℝ) (1/2^24)) (hc : h*P*Real.exp (-h/4096) ≤ 1/2)
    (hA : 0 ≤ U+4*s*(x.H+x.L)) (hD : 0 ≤ V+4*s*(w.H+w.L))
    (ha : Edge h P B s U eH eL y x) (hb : Edge h P B s V fH fL z w) :
    max |x.H-w.H| (4*|x.L-w.L|) ≤ (3/4)*max |y.H-z.H| (4*|y.L-z.L|)+
      16*(|U-V|+|eH-fH|+|eL-fL|) := by
  let A := U+4*s*(x.H+x.L)
  let D := V+4*s*(w.H+w.L)
  let Z := -A-x.L
  let Q := -D-w.L
  have hpos : 0 ≤ h := by linarith
  have hp : 0 ≤ P := by linarith only [hP.1]
  have cc : h*P*Real.exp (-(h/4096)) ≤ 1/2 := by simpa only [neg_div] using hc
  have hhi := lipschitz (B:=B) (show h/4096 ≤ A+x.H by linarith only [ha.stripH,hA]) (show h/4096 ≤ D+w.H by linarith only [hb.stripH,hD]) (mul_nonneg hpos hp) cc
  have hha : high h P B A x.H=y.L-eH := by linarith only [ha.highEq]
  have hhb : high h P B D w.H=z.L-fH := by linarith only [hb.highEq]
  rw [hha,hhb] at hhi
  have sub (r t u v : ℝ) : |r-u-(t-v)| ≤ |r-t|+|u-v| := by
    rw [show r-u-(t-v)=(r-t)-(u-v) by ring]
    exact abs_sub ..
  have ih : |x.H-w.H| ≤ 2*(|y.L-z.L|+|eH-fH|)+|A-D| := by
    linarith only [hhi,sub y.L z.L eH fH,mul_le_mul_of_nonneg_right cc (abs_nonneg (A-D))]
  have lowid (A u : ℝ) : low h P 0 B A (-A-u)=high h P B A u := by unfold low high; ring
  have hla : low h P 0 B A Z=y.H-eL := by rw [show Z=-A-x.L from rfl,lowid]; linarith only [ha.lowEq]
  have hlb : low h P 0 B D Q=z.H-fL := by rw [show Q=-D-w.L from rfl,lowid]; linarith only [hb.lowEq]
  have H := tame (by linarith : 2^50 ≤ h) hP.1 (show 0 ≤ (0:ℝ) by norm_num) ha.zBand hb.zBand hla hlb
  simp only [mul_zero,add_zero] at H
  have sm : (2:ℝ)^48/h ≤ 1/16 := (div_le_iff₀ (by linarith : 0<h)).mpr (by linarith only [hh])
  have ll : |Z-Q| ≤ (|y.H-z.H|+|eL-fL|)/16+|A-D|/16 := by
    linarith only [H,sub y.H z.H eL fL,mul_le_mul_of_nonneg_right sm (abs_nonneg (y.H-eL-(z.H-fL))),mul_le_mul_of_nonneg_right sm (abs_nonneg (A-D))]
  have il : |x.L-w.L| ≤ (|y.H-z.H|+|eL-fL|)/16+(17/16)*|A-D| := by
    have heq : x.L-w.L= -(A-D)-(Z-Q) := by dsimp only [Z,Q]; ring
    have T := abs_sub (-(A-D)) (Z-Q)
    rw [abs_neg,←heq] at T
    linarith only [T,ll]
  have ia : |A-D| ≤ |U-V|+(|x.H-w.H|+|x.L-w.L|)/2048 := by
    rw [show A-D=U-V+4*s*((x.H-w.H)+(x.L-w.L)) by dsimp only [A,D]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (by linarith only [hs.1] : 0 ≤ 4*s)]
    have W := mul_le_mul (show 4*s ≤ 1/2048 by linarith only [hs.2]) (abs_add_le (x.H-w.H) (x.L-w.L)) (abs_nonneg _) (by norm_num)
    linarith only [W]
  have m₁ := le_max_left |y.H-z.H| (4*|y.L-z.L|)
  have m₂ := le_max_right |y.H-z.H| (4*|y.L-z.L|)
  apply max_le <;> linarith only [ia,ih,il,m₁,m₂,abs_nonneg (y.H-z.H),abs_nonneg (U-V),abs_nonneg (eH-fH),abs_nonneg (eL-fL)]

end LongTails.Proofs.SeparableLogisticExtremeMargin.PairedClock
