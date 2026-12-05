import LongTails.Proofs.SeparableLogisticModerateFaceJoint
import LongTails.Proofs.SeparableLogisticModerateFaceFormula
import LongTails.Proofs.SeparableLogisticSparseHitting

namespace LongTails.Proofs.SeparableLogisticModerateFaceCommon

open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticModerateFaceFormula

noncomputable def budget (p : Params) : ℕ :=
  let n:ℝ:=p.n
  let C:=2+n^2/((n-2)^2-2)
  let q:=max p.ε ((p.R/p.γ)^2-C)
  ⌈2^33*(n+Real.log (2/p.ε)/Real.log (4/q))⌉₊

lemma sizes {p : Params} (ep : 0<p.ε) (large : (14:ℝ)≤p.n)
    (hc : 3≤(p.R/p.γ)^2) (cu : (p.R/p.γ)^2≤16/5) (acc : (p.n:ℝ)*p.ε≤1) :
    let n:ℝ:=p.n
    let C:=2+n^2/((n-2)^2-2)
    if n*((p.R/p.γ)^2-C)≤1/10000 then SeparableLogisticModerateFaceJoint.count p≤budget p
    else LogisticUniformSparseHitting.count p≤budget p := by
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let C:=2+n^2/((n-2)^2-2)
  let q:=max p.ε (c-C)
  let F:=Real.log (2/p.ε)/Real.log (4/q)
  have n1 : 1≤n := by linarith only [large]
  have np : 0<n := by linarith only [n1]
  have ee : p.ε≤1 := by nlinarith only [mul_le_mul_of_nonneg_right n1 ep.le,acc]
  have cap : C≤3+6/n := by
    have n2 := mul_le_mul_of_nonneg_right large np.le
    have pp : 0<(n-2)^2-2 := by nlinarith only [large,n2]
    dsimp only [C]
    field_simp
    nlinarith only [large,n2]
  have floorC : 3≤C := by
    have n2:=mul_le_mul_of_nonneg_right large np.le
    have pp : 0<(n-2)^2-2 := by nlinarith only [large,n2]
    dsimp only [C]
    have := (le_div_iff₀ pp).mpr (show 1*((n-2)^2-2)≤n^2 by nlinarith only [large])
    linarith only [this]
  have eQ : p.ε≤q := le_max_left _ _
  have dQ : c-C≤q := le_max_right _ _
  have qp : 0<q := ep.trans_le eQ
  have qu : q≤1 := max_le ee (by linarith only [cu,floorC])
  have positive : 0≤F := (div_pos (Real.log_pos ((lt_div_iff₀ ep).mpr (by linarith only [ee])))
    (Real.log_pos ((lt_div_iff₀ qp).mpr (by linarith only [qu])))).le
  have finish : 2^33*(n+F)≤(budget p:ℝ) := Nat.le_ceil _
  have count (Z v : ℝ) (zz : 1≤Z) (zu : Z≤64/p.ε) (vp : 0<v) (vu : v≤8388608*q) :
      (⌊Real.log Z/Real.log (1+1/v)⌋₊:ℝ)≤201326592*F := by
    exact (Nat.floor_le (div_nonneg (Real.log_nonneg zz) (Real.log_nonneg (by linarith only [one_div_pos.mpr vp])))).trans
      (scale ep ee qp qu vp vu (by linarith only [zz]) zu)
  dsimp only
  split
  next =>
    let m:=min (1/2) (n*p.ε/2)
    let Z:=8*n/m
    let d:=max 0 (c-C)
    let e:=1000*d+1/(10^6*Z)
    have mm : m=n*p.ε/2 := min_eq_right (by linarith only [acc])
    have zp : Z=16/p.ε := by dsimp only [Z];rw [mm];field_simp;ring
    have zz : 1≤Z := by rw [zp];exact (le_div_iff₀ ep).mpr (by linarith only [ee])
    have zu : Z≤64/p.ε := by rw [zp];exact div_le_div_of_nonneg_right (by norm_num) ep.le
    have dn : 0≤d := le_max_left _ _
    have en : 0<e := by dsimp only [e];positivity
    have dCap : d≤q := max_le qp.le dQ
    have inv : 1/((10:ℝ)^6*Z)≤q := by
      rw [zp];field_simp
      linarith only [eQ,qp]
    have vcap : 64*e≤8388608*q := by dsimp only [e];linarith only [dCap,inv,qp]
    have old := count Z (64*e) zz zu (by positivity) vcap
    change 32784*(p.n:ℕ)+⌊Real.log Z/Real.log (1+1/(64*e))⌋₊+9≤budget p
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    change 32784*n+_+9≤_
    linarith only [old,finish,positive,n1]
  next outside =>
    change ¬n*(c-C)≤1/10000 at outside
    let Z:=16*c*max n (1/p.ε)
    let d:=c-3+1/Z
    have nmax : max n (1/p.ε)=1/p.ε := max_eq_right ((le_div_iff₀ ep).mpr acc)
    have z : Z=16*c/p.ε := by dsimp only [Z];rw [nmax];ring
    have zz : 1≤Z := by rw [z];exact (le_div_iff₀ ep).mpr (by linarith only [ee,hc])
    have zu : Z≤64/p.ε := by rw [z];exact div_le_div_of_nonneg_right (by linarith only [cu]) ep.le
    have cp : 0<c := by linarith only [hc]
    have inv : 1/Z≤q := by
      rw [z,div_div_eq_mul_div,one_mul]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [eQ,mul_le_mul_of_nonneg_right hc qp.le,qp]
    have zpos : 0<Z := by linarith only [zz]
    have dp : 0<d := by dsimp only [d];linarith only [one_div_pos.mpr zpos,hc]
    have dn : 6/n≤60000*q := (div_le_iff₀ np).mpr (by
      nlinarith only [lt_of_not_ge outside,mul_le_mul_of_nonneg_left dQ np.le])
    have vu : 128*d≤8388608*q := by dsimp only [d];linarith only [dn,cap,dQ,inv,qp]
    have old := count Z (128*d) zz zu (by positivity) vu
    have cb : (⌈16*n*c⌉₊:ℝ)<16*n*c+1 := Nat.ceil_lt_add_one (by positivity)
    change ⌈16*n*c⌉₊+6*(⌊Real.log Z/Real.log (1+1/(128*d))⌋₊+1+6)+2≤budget p
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    nlinarith only [old,cb,mul_le_mul_of_nonneg_left cu np.le,finish,positive,n1]

end LongTails.Proofs.SeparableLogisticModerateFaceCommon
