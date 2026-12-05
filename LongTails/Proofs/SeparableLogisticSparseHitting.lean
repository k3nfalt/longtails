import LongTails.Algorithms.SeparableLogisticPrecisionRates
import LongTails.Proofs.SeparableLogisticSparseChronology
import LongTails.Proofs.SeparableLogisticBinomialHitting

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

namespace LogisticUniformSparseHitting

export LongTails.Algorithms.SeparableLogisticPrecisionRates.Sparse (count rate)

lemma hit {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε)
    (hc : 3≤(p.R/p.γ)^2) (hcu : (p.R/p.γ)^2≤16/5) :
    0<rate p ∧ loss D.val ((stoppedStep D.val (rate p))^[count p] 0)≤p.ε := by
  let n := (p.n:ℝ)
  let c := (p.R/p.γ)^2
  let Z:=16*c*max n (1/p.ε)
  let d:=c-3+1/Z
  let e:=min (1/128) d
  let U:=8*n*c
  let K:=⌊Real.log Z/Real.log (1+1/(128*d))⌋₊+1
  let T:=count p
  let m:=min (1/2) (n*p.ε/2)
  let θ:=e*m/(n*T)
  let B:=max (2/m) (1/(θ*e*m))
  have hn : 1≤n := by dsimp only [n]; exact_mod_cast p.n.pos
  have hnp : 0<n := by linarith
  have hcp : 0<c := by dsimp [c]; positivity
  have zp : 0<Z := by dsimp [Z]; positivity
  have dp : 0<d := by dsimp only [d]; linarith only [hc,one_div_pos.mpr zp]
  have he₀ : 0<e := lt_min (by norm_num) dp
  have eu : e≤1/128 := min_le_left _ _
  have ed : e≤d := min_le_right _ _
  have hehalf : 2*e≤1 := by linarith
  have hU : 0<U := by dsimp [U]; positivity
  have hm : 0<m := lt_min (by norm_num) (by positivity)
  have hT : T=⌈16*n*c⌉₊+6*(K+6)+2 := rfl
  have hT₀ : 0<T := by rw [hT]; omega
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hBp : 0<B := (div_pos (by norm_num) hm).trans_le (le_max_left _ _)
  change 0<B*n/p.R^2 ∧ _
  refine ⟨by positivity,?_⟩
  have hB₀ : 2≤B*m := (div_le_iff₀ hm).mp (le_max_left _ _)
  have hτ : 1/(B*θ) ≤ e*m := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ (show 0 < θ*e*m by positivity)).mp (le_max_right (2/m) (1/(θ*e*m)))]
  have hghost : n*T*θ=e*m := by dsimp only [θ]; field_simp
  have hsize : n*θ≤e*m := by
    have h := mul_le_mul_of_nonneg_right (show 1≤(T:ℝ) by exact_mod_cast hT₀) (show 0≤n*θ by positivity)
    linarith only [h,hghost]
  have hratio : U/m=16*c*max n (1/p.ε) := by
    by_cases h : 1≤n*p.ε
    · have hmax : 1/p.ε≤n := (div_le_iff₀ hε).mpr h
      rw [max_eq_left hmax]; dsimp only [m,U]
      rw [min_eq_left (by linarith : (1/2:ℝ)≤n*p.ε/2)]; ring
    · have hmax : n≤1/p.ε := (le_div_iff₀ hε).mpr (le_of_not_ge h)
      rw [max_eq_right hmax]; dsimp only [m,U]
      rw [min_eq_right (by linarith : n*p.ε/2≤1/2)]; field_simp; ring
  have hK := LongTails.Proofs.SeparableLogisticBinomialHitting.grow (δ:=1/(128*d)) hU hm (by positivity)
  change U/m=Z at hratio
  rw [hratio] at hK
  have hJ : U<2^6*(n/2) := by
    dsimp only [U]; norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hcu hnp.le,hnp]
  have cg : c*(p.γ/p.R)^2=1 := by dsimp [c];field_simp
  have geo : 3-9*(p.γ/p.R)^2≤d := by
    apply (mul_le_mul_iff_right₀ hcp).mp
    dsimp only [d]
    nlinarith only [sq_nonneg (c-3),mul_nonneg (one_div_pos.mpr zp).le hcp.le,cg]
  have geo2 : 5≤16*(p.γ/p.R)^2 := by
    apply (mul_le_mul_iff_right₀ hcp).mp
    nlinarith only [cg,hcu]
  have hwork : 2*n*T/B≤e*m^2 := by
    rw [div_le_iff₀ hBp]
    have hcal := (div_le_iff₀ (show 0<θ*e*m by positivity)).mp (le_max_right (2/m) (1/(θ*e*m)))
    have hscale : B*(θ*e*m)*(n*T)=B*(e*m)^2 := by rw [show B*(θ*e*m)*(n*T)=B*(e*m)*(n*T*θ) by ring,hghost]; ring
    have hw := mul_le_mul_of_nonneg_right hcal (show 0≤n*T by positivity)
    rw [hscale] at hw
    have hsum := mul_le_mul_of_nonneg_right hehalf (show 0≤B*(e*m^2) by positivity)
    nlinarith only [hsum,hw]
  let x := row D.val
  have hr (i) : signed D.val i=p.R • x i := by simp [x,row,smul_smul,hR.ne']
  by_contra! miss
  have hf (j : ℕ) (hj : j<T) : m ≤ ∑ i,weight x B j i := by
    have hbad : p.ε<loss D.val ((step D.val (B*n/p.R^2))^[j] 0) := by
      by_contra! hh
      exact (not_lt_of_ge (stopped_reaches D.val _ hj.le hh)) miss
    rw [path_scaled D.val x hR.ne' hr] at hbad
    unfold loss at hbad
    simp_rw [score_scaled D.val x hR.ne' hr] at hbad
    rw [lt_div_iff₀ hnp] at hbad
    simpa [m,n] using mass_of_failure x B p.ε j (by simpa [mul_comm] using hbad)
  obtain ⟨u,hu,hsep⟩ := LongTails.Proofs.SeparableLogisticComparator.exists_separator D hγ
  have hg : 0<p.γ/(2*p.R) := by positivity
  have hs (i) : p.γ/(2*p.R) ≤ ⟪u,x i⟫ := by
    dsimp only [x,row]; rw [real_inner_smul_right]
    convert mul_le_mul_of_nonneg_left (hsep i) (inv_pos.mpr hR).le using 1; ring
  have hlim := total_bound x u B hg hu hs (row_norm D hR) hm hB₀ T hf
  have hlim' : total x B T≤U := hlim.trans_eq (by rw [Fintype.card_fin]; dsimp only [U,c,n]; field_simp; ring)
  apply LogisticUniformSparseChronology.exhaustive D hR hγ.le T K 6 hBp hθ hm he₀ eu ed
    ((min_le_left _ _).trans (by linarith)) _ hτ hsize hwork hJ hK geo geo2 hf hlim'
  rw [hT]
  push_cast
  dsimp only [U]
  linarith only [Nat.le_ceil (16*n*c)]

end LogisticUniformSparseHitting
