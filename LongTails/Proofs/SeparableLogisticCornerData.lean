import LongTails.Proofs.SeparableLogisticCornerSlack
import LongTails.Proofs.SeparableLogisticCornerBounds
import LongTails.Proofs.SeparableLogisticCornerGeometry

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCornerData

open SeparableLogisticCornerGeometry SeparableLogisticCornerBoxes SeparableLogisticCornerBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def data (x y z : E) (a b : ℝ) : Values :=
  ⟨‖x‖^2,‖y‖^2,max 0 (-⟪x,y⟫),a,b,‖z‖^2⟩

lemma geometry (x y z : E) {a b c q f : ℝ} (hq : 1/2≤q) (hqx : 1/2≤q*a) (hqy : 1/2≤q*b)
    (hc : 0<c) (hc' : c≤17/2) (hf : 0≤f) (hle : f≤(tol:ℝ))
    (hslack : c-33/4≤(tol:ℝ)-f) (hC : Cone x y z c) (hx : ‖x‖≤1) (hy : ‖y‖≤1) (hz : ‖z‖≤1)
    (hxyf : ⟪x,y⟫≤f) (hif : 0≤⟪z+a • x+b • y,x⟫ ∧ ⟪z+a • x+b • y,x⟫≤4*f)
    (hjf : 0≤⟪z+a • x+b • y,y⟫ ∧ ⟪z+a • x+b • y,y⟫≤4*f)
    (hstop : q*⟪z+a • x+b • y,z⟫≤‖z‖^2+2*tol+
      q*a*max 0 ⟪z,x⟫+q*b*max 0 ⟪z,y⟫) (badZ : Bool)
    (hfirst : if badZ then ⟪x+y+z,z⟫≤2*tol else ⟪x+y+z,x⟫≤2*tol) :
    Fits (data x y z a b) root ∧ Facts (data x y z a b) badZ := by
  let e := (tol:ℝ)
  have he : 0<e := by norm_num [e,tol]
  have hxy := hxyf.trans hle
  have hi := And.intro hif.1 (hif.2.trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hj := And.intro hjf.1 (hjf.2.trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hcap : e≤1/1000 := by norm_num [e,tol]
  have hq' : 0<q := by linarith
  have ha : 0≤a := nonneg_of_mul_nonneg_right (by linarith only [hqx] : 0≤q*a) hq'
  have hb : 0≤b := nonneg_of_mul_nonneg_right (by linarith only [hqy] : 0≤q*b) hq'
  have hS := mass x y z ha hb he.le hcap hc.le hc' hC hz hi.2 hj.2
  let X := ‖x‖^2
  let Y := ‖y‖^2
  let Z := ‖z‖^2
  let T := max 0 (-⟪x,y⟫)
  have hX : X≤1 := by simpa [X] using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hY : Y≤1 := by simpa [Y] using pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hZ : Z≤1 := by simpa [Z] using pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hX' : 1/9≤X := by
    have hh := hC 1 0 0 zero_le_one le_rfl le_rfl
    simp only [one_smul,zero_smul,add_zero,one_pow] at hh
    change 1≤c*X at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖x‖),sq_nonneg ‖x‖]
  have hY' : 1/9≤Y := by
    have hh := hC 0 1 0 le_rfl zero_le_one le_rfl
    simp only [one_smul,zero_smul,zero_add,add_zero,one_pow] at hh
    change 1≤c*Y at hh
    nlinarith only [hh,mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖y‖),sq_nonneg ‖y‖]
  have ht : 0≤T := le_max_left _ _
  have ht' : T≤1 := by
    apply max_le zero_le_one
    have hh := (abs_le.mp (abs_real_inner_le_norm x y)).1
    have hh' := mul_le_mul hx hy (norm_nonneg _) zero_le_one
    linarith
  have hpos : -T≤⟪x,y⟫ := by linarith only [le_max_right 0 (-⟪x,y⟫)]
  have hneg : ⟪x,y⟫≤ -T+e := by
    dsimp only [T]; rcases le_total 0 (-⟪x,y⟫) with h|h
    · rw [max_eq_right h]; linarith only [he]
    · rw [max_eq_left h]; linarith only [hxy]
  have hxz : -(a*X-b*T)-b*e≤⟪z,x⟫ ∧ ⟪z,x⟫≤ -(a*X-b*T)+4*e := by
    have h₁ := hi.1
    have h₂ := hi.2
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      show ⟪y,x⟫=⟪x,y⟫ from real_inner_comm _ _] at h₁ h₂
    change 0≤⟪z,x⟫+a*X+b*⟪x,y⟫ at h₁
    change ⟪z,x⟫+a*X+b*⟪x,y⟫≤4*e at h₂
    constructor <;> nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hpos hb,mul_le_mul_of_nonneg_left hneg hb]
  have hyz : -(b*Y-a*T)-a*e≤⟪z,y⟫ ∧ ⟪z,y⟫≤ -(b*Y-a*T)+4*e := by
    have h₁ := hj.1
    have h₂ := hj.2
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h₁ h₂
    change 0≤⟪z,y⟫+a*⟪x,y⟫+b*Y at h₁
    change ⟪z,y⟫+a*⟪x,y⟫+b*Y≤4*e at h₂
    constructor <;> nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_left hpos ha,mul_le_mul_of_nonneg_left hneg ha]
  have hcone := adjusted x y z ha hb hS hc.le hC hf hxyf hif.2 hjf.2
  have hvar : 0≤a^2*X+b^2*Y-2*a*b*T := by
    dsimp only [T]
    rcases le_total 0 (-⟪x,y⟫) with h|h
    · rw [max_eq_right h]
      have hp := sq_nonneg ‖a • x+b • y‖
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,mul_pow,mul_pow] at hp
      dsimp only [X,Y]; nlinarith only [hp]
    · rw [max_eq_left h,mul_zero,sub_zero]; dsimp only [X,Y]; positivity
  constructor
  · change fits X _ ∧ fits Y _ ∧ fits T _ ∧ fits a _ ∧ fits b _
    norm_num [fits,root]
    exact ⟨⟨hX',hX⟩,⟨hY',hY⟩,⟨ht,ht'⟩,⟨ha,by linarith⟩,hb,by linarith⟩
  refine ⟨by change 0<X; linarith,by change 0<Y; linarith,ht,ha,hb,sq_nonneg _,hZ,hS,?_,?_,?_⟩
  · cases badZ with
    | false =>
      change X-a*X-T+b*T≤100*e
      change ⟪x+y+z,x⟫≤2*e at hfirst
      rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,show ⟪y,x⟫=⟪x,y⟫ from real_inner_comm _ _] at hfirst
      change X+⟪x,y⟫+⟪z,x⟫≤2*e at hfirst
      nlinarith only [hfirst,hxz.1,hpos,mul_le_mul_of_nonneg_right hS he.le,mul_nonneg ha he.le,he]
    | true =>
      change Z≤a*X+b*Y-(a+b)*T+100*e
      change ⟪x+y+z,z⟫≤2*e at hfirst
      rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,show ⟪x,z⟫=⟪z,x⟫ from real_inner_comm _ _,
        show ⟪y,z⟫=⟪z,y⟫ from real_inner_comm _ _] at hfirst
      change ⟪z,x⟫+⟪z,y⟫+Z≤2*e at hfirst
      nlinarith only [hfirst,hxz.1,hyz.1,mul_le_mul_of_nonneg_right hS he.le,he]
  · change (1-2*min a b)*Z≤a*max 0 (a*X-b*T)+b*max 0 (b*Y-a*T)+100*e
    have hinv : 1/q≤2*min a b := by
      rw [div_le_iff₀ hq']
      rcases le_total a b with h|h
      · rw [min_eq_left h]; linarith only [hqx]
      · rw [min_eq_right h]; linarith only [hqy]
    have hdiv : 1/q≤2 := (div_le_iff₀ hq').mpr (by linarith)
    have hstop' : Z≤(1/q)*Z+2*(1/q)*e+a*max 0 (-⟪z,x⟫)+b*max 0 (-⟪z,y⟫) := by
      rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left,real_inner_smul_left,
        show ⟪x,z⟫=⟪z,x⟫ from real_inner_comm _ _,show ⟪y,z⟫=⟪z,y⟫ from real_inner_comm _ _] at hstop
      have emax (r : ℝ) : max 0 r-r=max 0 (-r) := by rcases le_total r 0 with h|h <;> simp [h]
      have h := (div_le_div_iff_of_pos_right hq').mpr hstop
      change q*(Z+a*⟪z,x⟫+b*⟪z,y⟫)/q≤(Z+2*e+q*a*max 0 ⟪z,x⟫+q*b*max 0 ⟪z,y⟫)/q at h
      rw [← emax ⟪z,x⟫,← emax ⟪z,y⟫]
      field_simp at h ⊢
      nlinarith only [h]
    have hmx : max 0 (-⟪z,x⟫)≤max 0 (a*X-b*T)+b*e :=
      max_le (by positivity [le_max_left 0 (a*X-b*T)]) (by linarith only [hxz.1,le_max_right 0 (a*X-b*T)])
    have hmy : max 0 (-⟪z,y⟫)≤max 0 (b*Y-a*T)+a*e :=
      max_le (by positivity [le_max_left 0 (b*Y-a*T)]) (by linarith only [hyz.1,le_max_right 0 (b*Y-a*T)])
    have hab : a*b≤4 := by nlinarith only [mul_le_mul (show a≤2 by linarith) (show b≤2 by linarith) hb (by norm_num : (0:ℝ)≤2)]
    nlinarith only [hstop',mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖z‖),mul_le_mul_of_nonneg_right hdiv he.le,
      mul_le_mul_of_nonneg_left hmx ha,mul_le_mul_of_nonneg_left hmy hb,mul_le_mul_of_nonneg_right hab he.le,he]
  · let C := max c (33/4)
    have hraw : SeparableLogisticCornerTest.test C (X+5*f) (Y+5*f) T
        (Z-max 0 (a^2*X+b^2*Y-2*a*b*T)+32*f) (1+a+b) := by
      rw [max_eq_right hvar]
      intro u v w hu hv hw
      have H := hcone u v w hu hv hw
      change _≤c*((X+5*f)*u^2+(Y+5*f)*v^2-2*T*u*v+(Z-a^2*X-b^2*Y+2*a*b*T+32*f)*w^2) at H
      rw [show Z-a^2*X-b^2*Y+2*a*b*T=Z-(a^2*X+b^2*Y-2*a*b*T) by ring] at H
      exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans H) hc))
    have hsl : C-33/4≤e-f := by
      dsimp only [C]; rcases le_total c (33/4) with h|h
      · rw [max_eq_right h]; linarith only [hle]
      · rw [max_eq_left h]; exact hslack
    apply SeparableLogisticCornerSlack.inflate he.le hle (hle.trans (by norm_num [tol])) hX hY ht hZ (le_max_left _ _)
      (sub_nonneg.mpr (le_max_right _ _)) hsl hraw

end LongTails.Proofs.SeparableLogisticCornerData
