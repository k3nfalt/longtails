import LongTails.Proofs.SeparableLogisticGroupPower
import LongTails.Proofs.SeparableLogisticGrowingLower
import LongTails.Proofs.SeparableLogisticGroupThreshold
import LongTails.Proofs.SeparableLogisticPracticalLower

namespace LongTails.Proofs.SeparableLogisticGroupHard

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

lemma samples {p : Params} (P : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (wide : 512≤(p.n:ℝ)) (acc : (p.n:ℝ)*p.ε≤1) (cl : 4≤(p.R/p.γ)^2) (η : ℝ) (hη : 0<η) (t : ℕ)
    (ht : t≤⌊(p.R/p.γ)^2*(p.n:ℝ)/2^42⌋₊) : ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0) := by
  let c:=(p.R/p.γ)^2
  let n:ℝ:=p.n
  change 4≤c at cl
  change 512≤n at wide
  change n*p.ε≤1 at acc
  have np : 0<n := by linarith only [wide]
  have sample : SeparableLogisticPracticalScale.samples n c p.ε=n := min_eq_left ((le_div_iff₀ hε).mpr (acc.trans (le_max_left _ _)))
  have half : 1/2≤Real.log 2-p.ε := by nlinarith only [Real.log_two_gt_d9,mul_le_mul_of_nonneg_right wide hε.le,acc]
  have positive : c/2≤max 0 (c-2) := by linarith only [cl,le_max_right 0 (c-2)]
  have n2 : 2≤(p.n:ℕ) := by apply (Nat.cast_le (α:=ℝ)).mp;change (2:ℝ)≤n;linarith only [wide]
  apply SeparableLogisticPracticalLower.hard P hR hγ hε he n2 hη t (ht.trans (Nat.floor_le_floor ?_))
  change c*n/2^42≤max 0 (c-2)*(Real.log 2-p.ε)*SeparableLogisticPracticalScale.samples n c p.ε/2^40
  rw [sample]
  have pay:=mul_le_mul positive half (by norm_num : (0:ℝ)≤1/2) (le_max_left _ _)
  nlinarith only [mul_le_mul_of_nonneg_right pay np.le,mul_nonneg (by linarith only [cl] : 0≤c) np.le]

lemma stage {p : Params} (P : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (acc : (p.n:ℝ)*p.ε≤1) (j : ℕ) (jp : 3≤j) {k a z : ℝ} (jk : (j:ℝ)+1≤k)
    (large : 2^30*k^4≤p.n) (cu : (p.R/p.γ)^2≤2*((j:ℝ)+1)) (cl : 4≤(p.R/p.γ)^2)
    (z1 : 1≤z) (ap : 0<a) (au : 2*((j:ℝ)+1)*a≤1) (ab : Real.log (1/a)≤4*(1+Real.log (4*k))*z)
    (enough : ((j:ℝ)+1)+(p.n:ℝ)^2/(((p.n:ℝ)-((j:ℝ)+1))^2-((j:ℝ)+1))+2*((j:ℝ)+1)^2*a≤(p.R/p.γ)^2)
    (η : ℝ) (hη : 0<η) (t : ℕ) :
    let L:=Real.log (2/p.ε)
    let v:=2^17*k*(1+Real.log (4*k))
    t≤⌊(L/z/v)^j⌋₊ → ∃ D : Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0) := by
  intro L v ht
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  have jj : (3:ℝ)≤j := by exact_mod_cast jp
  have kp : 2≤k := by linarith only [jj,jk]
  have kw : (j:ℝ)+1≤k^4 := by nlinarith only [jk,sq_nonneg (k^2-1),mul_le_mul_of_nonneg_right kp (by linarith only [kp] : 0≤k),kp]
  change 2^30*k^4≤n at large
  have wide : 512≤n := by nlinarith only [large,kw,jj]
  have np : 0<n := by linarith only [wide]
  have n1 : 1≤n := by linarith only [wide]
  change n*p.ε≤1 at acc
  change 4≤c at cl
  have eu : p.ε≤1 := by nlinarith only [acc,mul_le_mul_of_nonneg_right n1 hε.le]
  have al : a<1 := by nlinarith only [mul_le_mul_of_nonneg_right jj ap.le,au,ap]
  have logpos : 0<Real.log (1/a) := Real.log_pos ((lt_div_iff₀ ap).mpr (by linarith only [al]))
  have h:=SeparableLogisticGroupPower.choose n1 (by linarith only [cl] : 1≤c) kp hε eu z1 logpos ab j jp jk
  obtain base|deep:=le_max_iff.mp (ht.trans h)
  · exact samples P hR hγ hε he wide acc cl η hη t base
  let s:=(p.n:ℕ)-(j+1)
  have spare : 2*((j:ℝ)+1)+1≤n := by nlinarith only [large,kw,jj]
  have jn : j+1<(p.n:ℕ) := by apply (Nat.cast_lt (α:=ℝ)).mp;push_cast;change (j:ℝ)+1<n;linarith only [spare,jj]
  have tot : (j+1)+s=(p.n:ℕ) := by dsimp only [s];omega
  have eq : (s:ℝ)+((j:ℝ)+1)=n := by dsimp only [n];exact_mod_cast (show s+(j+1)=(p.n:ℕ) by omega)
  have sp : 0<s := by omega
  have den : 0<(s:ℝ)^2-((j:ℝ)+1) := by nlinarith only [sq_nonneg ((s:ℝ)-1),spare,eq,jj]
  have cg : c*g^2=1 := by dsimp only [c,g];field_simp
  have neg : 1≤(n-1)*(1-2*g^2) := by
    apply (mul_le_mul_iff_right₀ (by linarith only [cl] : 0<c)).mp
    nlinarith only [mul_le_mul_of_nonneg_right cl (by linarith only [wide] : 0≤n-2),congrArg (fun z:ℝ=>(n-1)*z) cg,wide]
  obtain ⟨D,fail⟩:=SeparableLogisticGrowingLower.hard P (r:=j+1) (k:=s) (by omega) sp tot (by push_cast;exact den)
    hR hγ hε he (c:=c) (a:=a) rfl (by push_cast;exact cu) ap (by push_cast;exact au)
    (by push_cast;rw [eq,show (s:ℝ)=n-((j:ℝ)+1) by linarith only [eq]];exact enough) η hη neg
  exact ⟨D,fail t (by simpa only [Nat.succ_sub_one,Nat.cast_succ] using deep)⟩

end LongTails.Proofs.SeparableLogisticGroupHard
