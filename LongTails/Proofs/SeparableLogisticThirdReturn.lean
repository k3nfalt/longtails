import LongTails.Proofs.SeparableLogisticTriplePair

namespace LongTails.Proofs.SeparableLogisticThirdReturn

lemma adjusted {δ b d w₁ w₂ w₃ : ℝ} (hp : 0<δ) (hδ : δ≤1/2) (hb : 0≤b) (hb' : b≤1) (hd : -1≤d)
    (h₁ : 1≤w₁-(1-δ)*w₂-b*w₃) (h₂ : 1≤w₂-(1-δ)*w₁-d*w₃)
    (hw₁ : 0≤w₁) (hw₂ : 0≤w₂) (hw₃ : 0≤w₃) :
    let lambdaVal := b/(1-δ)
    let W := w₁+w₂+w₃
    0≤lambdaVal ∧ lambdaVal≤2 ∧ -b+lambdaVal*(1-δ)=0 ∧
      w₃*(d+lambdaVal)≤2*δ*W ∧ -w₃*(1+lambdaVal*d)≤2*δ*W := by
  intro lambdaVal W
  have hpos : 0<1-δ := by linarith
  have eq : lambdaVal*(1-δ)=b := (div_mul_cancel₀ _ hpos.ne')
  have hlambdaVal : 0≤lambdaVal := div_nonneg hb hpos.le
  have hl : lambdaVal≤2 := (div_le_iff₀ hpos).mpr (by linarith)
  have rem : lambdaVal-b≤2*δ := by nlinarith only [eq,mul_le_mul_of_nonneg_right hl hp.le]
  have hW : w₃≤W := by dsimp only [W]; linarith only [hw₁,hw₂]
  have hcharge : w₃*(δ+b+d)≤δ*W := by dsimp only [W];nlinarith only [h₁,h₂]
  refine ⟨hlambdaVal,hl,by linarith only [eq],?_,?_⟩
  · nlinarith only [hcharge,mul_le_mul_of_nonneg_left rem hw₃,mul_le_mul_of_nonneg_left hW hp.le]
  · have hs : -(1+lambdaVal*d)≤2*δ := by nlinarith only [hb',rem,mul_le_mul_of_nonneg_left hd hlambdaVal]
    nlinarith only [mul_le_mul_of_nonneg_left hs hw₃,mul_le_mul_of_nonneg_left hW hp.le]

lemma excursion {δ V W w₁ w₂ w₃ lambdaVal s₁ s₂ s₃ f' τ U : ℝ}
    (_hV : 0≤V) (hW : W=w₁+w₂+w₃) (h₁ : 0≤w₁) (h₂ : 0≤w₂) (h₃ : 0≤w₃)
    (hf₁ : 0≤s₁) (hf₂ : 0≤s₂) (hl : lambdaVal≤2)
    (hscore : V=w₁*s₁+w₂*s₂+w₃*s₃) (hsmall : 8*W*(s₁+s₂)≤V)
    (hcut : f'≤τ) (ht : 8*W*τ≤V) (hτ : 0≤τ)
    (hdrop : w₃*((s₃-lambdaVal*s₂)-f')≤2*δ*W*U) :
    V≤4*δ*W*U := by
  have wp : 0≤W := by linarith only [hW,h₁,h₂,h₃]
  have sA : w₁*s₁+w₂*s₂≤W*(s₁+s₂) := by
    nlinarith only [mul_le_mul_of_nonneg_right (show w₁≤W by linarith only [hW,h₂,h₃]) hf₁,
      mul_le_mul_of_nonneg_right (show w₂≤W by linarith only [hW,h₁,h₃]) hf₂]
  have w3 : w₃≤W := by linarith only [hW,h₁,h₂]
  have lux : w₃*(lambdaVal*s₂)≤2*W*(s₁+s₂) := by
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hf₂) h₃,
      mul_le_mul_of_nonneg_right w3 hf₂,mul_nonneg wp hf₁]
  have cut := (mul_le_mul_of_nonneg_left hcut h₃).trans (mul_le_mul_of_nonneg_right w3 hτ)
  nlinarith only [hdrop,cut,lux,sA,hsmall,ht,hscore]

lemma coefficients {δ b d w₁ w₂ w₃ : ℝ} (hp : 0<δ) (hδ : δ≤1/2)
    (bd : d≤b) (hb : b≤1) (hd : -1≤d)
    (first : 1≤w₁-(1-δ)*w₂-b*w₃) (second : 1≤w₂-(1-δ)*w₁-d*w₃)
    (p₁ : 0≤w₁) (p₂ : 0≤w₂) (p₃ : 0≤w₃) :
    let W := w₁+w₂+w₃
    ∃ mult ∈ Set.Icc (0:ℝ) 2, w₃*(b-mult*(1-δ))≤2*δ*W ∧
      w₃*(d+mult)≤2*δ*W ∧ -w₃*(1+mult*d)≤2*δ*W := by
  intro W
  have wp : 0≤W := by dsimp only [W];linarith only [p₁,p₂,p₃]
  have pos : 0≤2*δ*W := by positivity
  by_cases bp : 0≤b
  · obtain ⟨lo,up,eq,r₁,r₂⟩ := adjusted hp hδ bp hb hd first second p₁ p₂ p₃
    exact ⟨_,⟨lo,up⟩,by rw [show b-b/(1-δ)*(1-δ)=0 by linarith only [eq],mul_zero];exact pos,r₁,r₂⟩
  · refine ⟨0,⟨le_rfl,by norm_num⟩,?_,?_,?_⟩ <;> simp only [zero_mul,sub_zero,add_zero,mul_one,add_zero] <;>
      nlinarith only [pos,mul_nonpos_of_nonneg_of_nonpos p₃ (le_of_not_ge bp),
        mul_le_mul_of_nonneg_left bd p₃,p₃]

open scoped RealInnerProductSpace BigOperators
open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι → E} {g : ℝ}

lemma return_mass (z : Rows x g) (hg : 0≤g) (e : Fin 3 ≃ ι) (B τ : ℝ) {s t : ℕ} (st : s≤t)
    (hδ : 0<angle z e) (slow : angle z e≤1/2)
    (order : ⟪z.e (e 2),z.e (e 0)⟫ ≤ ⟪z.e (e 2),z.e (e 1)⟫)
    (feas : ∀ i,0≤z.score B s i) (endFeas : 0≤z.score B t (e 1))
    (touch : z.score B t (e 2)≤τ) (pt : 0≤τ)
    (cut : 8*(∑ i,z.w i)*τ ≤ z.potential B s)
    (level : 8*(∑ i,z.w i)*pairScore z e B s ≤ z.potential B s) :
    z.potential B s ≤ 4*angle z e*(∑ i,z.w i)*(z.used B t-z.used B s) := by
  let b := -⟪z.e (e 2),z.e (e 0)⟫
  let d := -⟪z.e (e 2),z.e (e 1)⟫
  let W := ∑ i,z.w i
  let δ := angle z e
  have E : ⟪z.e (e 0),z.e (e 1)⟫=δ-1 := by dsimp only [δ,angle];ring
  have F : ⟪z.e (e 1),z.e (e 0)⟫=δ-1 := (real_inner_comm ..).trans E
  have G (a b : Fin 3) : ⟪z.e (e a),z.e (e b)⟫=⟪z.e (e b),z.e (e a)⟫ := real_inner_comm ..
  have w0 := z.support (e 0)
  have w1 := z.support (e 1)
  rw [sum_three e] at w0 w1
  simp only [real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one,F,E] at w0 w1
  have rb := abs_le.mp (corr z (e 2) (e 0))
  have rd := abs_le.mp (corr z (e 2) (e 1))
  have wx : W=z.w (e 0)+z.w (e 1)+z.w (e 2) := sum_three e _
  obtain ⟨l,⟨lp,lu⟩,c₀,c₁,c₂⟩ := coefficients (δ:=δ) (b:=b) (d:=d) hδ slow (neg_le_neg order) (by dsimp only [b];linarith only [rb.1] : b≤1)
    (by dsimp only [d];linarith only [rd.2] : -1≤d)
    (by dsimp only [b];linarith only [w0]) (by dsimp only [d];linarith only [w1])
    (z.wn (e 0)) (z.wn (e 1)) (z.wn (e 2))
  let H := fun i => mass z B s t (e i)
  have hp (i) : 0≤H i := mul_nonneg (sub_nonneg.mpr (coeff_mono x B (e i) st)) (hg.trans (z.len _).1)
  have sum := total_mass z B s t
  have s₂ := score_change z B s t (e 1)
  have s₃ := score_change z B s t (e 2)
  rw [sum_three e] at sum s₂ s₃
  change H 0+H 1+H 2=_ at sum
  rw [E,real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at s₂
  rw [G 0 2,G 1 2,real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at s₃
  have db : ⟪z.e (e 2),z.e (e 0)⟫= -b := (neg_neg _).symm
  have dd : ⟪z.e (e 2),z.e (e 1)⟫= -d := (neg_neg _).symm
  rw [dd] at s₂
  rw [db,dd] at s₃
  change _=H 0*(δ-1)+H 1+H 2*(-d) at s₂
  change _=H 0*(-b)+H 1*(-d)+H 2 at s₃
  have wv : z.potential B s=z.w (e 0)*z.score B s (e 0)+z.w (e 1)*z.score B s (e 1)+z.w (e 2)*z.score B s (e 2) :=
    sum_three e _
  have vp : 0≤z.potential B s := Finset.sum_nonneg fun i _ => mul_nonneg (z.wn i) (feas i)
  apply excursion vp wx (z.wn _) (z.wn _) (z.wn _) (feas _) (feas _) lu wv level
    (f':=z.score B t (e 2)-l*z.score B t (e 1))
    (by linarith only [touch,mul_nonneg lp endFeas]) cut pt
  change _≤2*δ*W*(z.used B t-z.used B s)
  rw [←sum,wx]
  nlinarith only [mul_le_mul_of_nonneg_right c₀ (hp 0),mul_le_mul_of_nonneg_right c₁ (hp 1),
    mul_le_mul_of_nonneg_right c₂ (hp 2),congrArg (fun t : ℝ => z.w (e 2)*t) s₃,
    congrArg (fun t : ℝ => z.w (e 2)*l*t) s₂]

end LongTails.Proofs.SeparableLogisticThirdReturn
