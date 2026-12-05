import LongTails.Proofs.SeparableLogisticChainWindow
import LongTails.Algorithms.SeparableLogisticBinomialRate
import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticBinomialRate
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticExecution
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticBinomialHitting

lemma grow {u m δ : ℝ} (hu : 0<u) (hm : 0<m) (hδ : 0<δ) :
    u < (1+δ)^(⌊Real.log (u/m)/Real.log (1+δ)⌋₊+1)*m := by
  let k := ⌊Real.log (u/m)/Real.log (1+δ)⌋₊+1
  have hlt : Real.log (u/m)/Real.log (1+δ)<(k:ℝ) := by simpa [k] using Nat.lt_floor_add_one (Real.log (u/m)/Real.log (1+δ))
  rw [div_lt_iff₀ (Real.log_pos (by linarith))] at hlt
  change u < (1+δ)^k*m
  rw [← div_lt_iff₀ hm,← Real.log_lt_log_iff (div_pos hu hm) (by positivity),Real.log_pow]
  exact hlt

lemma hit {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε)
    (hc : 3≤(p.R/p.γ)^2) :
    0<rate p ∧ loss D.val ((stoppedStep D.val (rate p))^[count p] 0)≤p.ε := by
  let n := (p.n:ℝ)
  let c := (p.R/p.γ)^2
  let α := 1/(512*n*c)
  let l := ⌊c-α⌋₊
  let d := l-2
  let e := 1/(4096*n*c*(c+8))
  let κ := α
  let U := 8*n*c
  let K := ⌊Real.log (16*c*max n (1/p.ε))/Real.log 2⌋₊+1
  let J := ⌊Real.log (16*c)/Real.log 2⌋₊+1
  let T := count p
  let m := min (1/2) (n*p.ε/2)
  let θ := e*m/(n*T)
  let B := max (2/m) (1/(θ*e*m))
  have hn : 1≤n := by dsimp only [n]; exact_mod_cast p.n.pos
  have hnp : 0<n := by linarith
  have hcp : 0<c := by dsimp [c]; positivity
  have hα : 0<α := by dsimp only [α]; positivity
  have hk : 0<κ := hα
  have hk' : κ≤1 := by
    dsimp only [κ,α]; rw [div_le_one (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hn hcp.le,hc]
  have hl : 2≤l := (Nat.le_floor_iff (show 0≤c-α by linarith only [hc,show α≤1 from hk'])).mpr
    (by norm_num; linarith only [hc,show α≤1 from hk'])
  have he₀ : 0<e := by dsimp only [e]; positivity
  have heq : e*(8*(c+8))=α := by dsimp only [α,e]; field_simp; ring
  have heκ : 8*e≤κ := by
    change 8*e≤α
    nlinarith only [heq,mul_nonneg he₀.le hcp.le,he₀.le]
  have hehalf : 2*e≤1 := by linarith only [heκ,hk',he₀.le]
  have hU : 0<U := by dsimp [U]; positivity
  have hm : 0<m := lt_min (by norm_num) (by positivity)
  have hT : T=⌈16*n*c⌉₊+2*J*SeparableLogisticBinomialCount.volume K d+2 := rfl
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
  have hK := grow (δ:=1) hU hm (by norm_num)
  rw [hratio] at hK
  norm_num only [one_add_one_eq_two] at hK
  have hJ := grow (δ:=1) hU (show 0<n/2 by positivity) (by norm_num)
  rw [show U/(n/2)=16*c by dsimp only [U]; field_simp; ring] at hJ
  norm_num only [one_add_one_eq_two] at hJ
  have hterm : ((d:ℝ)+1)+2-1/(4*U)+((d:ℝ)+1+6)*e+2*κ≤(((d:ℝ)+1)+2)^2*(p.γ/p.R)^2 := by
    let z := (d:ℝ)+1+2
    have hz : z=(l:ℝ)+1 := by
      have hh : (d:ℝ)+2=l := by exact_mod_cast (show d+2=l by dsimp only [d]; omega)
      dsimp only [z]; linarith
    have hfl := Nat.floor_le (show 0≤c-α by linarith only [hc,show α≤1 from hk'])
    change (l:ℝ)≤c-α at hfl
    have hzlo : c-α<z := hz ▸ Nat.lt_floor_add_one _
    have hzhi : z≤2*c := by linarith only [hz,hfl,hα,hc]
    have hpos : 0≤z := by dsimp only [z]; positivity
    have hr : z*c-z^2≤α*(2*c) := by
      nlinarith only [mul_le_mul_of_nonneg_left (show c-z≤α by linarith only [hzlo]) hpos,
        mul_le_mul_of_nonneg_right hzhi hα.le]
    have hbudget : ((d:ℝ)+1+6)*e≤α := by
      dsimp only [z] at hzhi
      nlinarith only [mul_le_mul_of_nonneg_right hzhi he₀.le,heq,mul_nonneg he₀.le hcp.le,he₀.le]
    have hδ : 1/(4*U)=16*α := by dsimp only [U,α]; ring
    have hrel : (p.γ/p.R)^2=1/c := by dsimp only [c]; field_simp
    rw [hδ,hrel,show (((d:ℝ)+1)+2)^2*(1/c)=z^2/c by dsimp only [z]; ring,le_div_iff₀ hcp]
    change (z-16*α+((d:ℝ)+1+6)*e+2*α)*c≤z^2
    nlinarith only [hr,mul_le_mul_of_nonneg_right hbudget hcp.le,mul_nonneg hα.le hcp.le]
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
  obtain ⟨u,hu,hsep⟩ := SeparableLogisticComparator.exists_separator D hγ
  have hg : 0<p.γ/(2*p.R) := by positivity
  have hs (i) : p.γ/(2*p.R) ≤ ⟪u,x i⟫ := by
    dsimp only [x,row]; rw [real_inner_smul_right]
    convert mul_le_mul_of_nonneg_left (hsep i) (inv_pos.mpr hR).le using 1; ring
  have hlim := total_bound x u B hg hu hs (row_norm D hR) hm hB₀ T hf
  have hlim' : total x B T≤U := hlim.trans_eq (by rw [Fintype.card_fin]; dsimp only [U,c,n]; field_simp; ring)
  apply SeparableLogisticChainWindow.bound D hR hγ.le T K J d hBp hθ hm he₀.le hk hk'
    ((min_le_left _ _).trans (by linarith)) _ hτ _ _ hsize hwork hJ hK hterm hf hlim'
  · rw [hT]
    push_cast
    dsimp only [U]
    linarith only [Nat.le_ceil (16*n*c)]
  · nlinarith only [hτ,mul_le_mul_of_nonneg_right heκ hm.le,mul_nonneg he₀.le hm.le]
  · nlinarith only [hsize,mul_le_mul_of_nonneg_right heκ hm.le]

end LongTails.Proofs.SeparableLogisticBinomialHitting
