import LongTails.Algorithms.SeparableLogisticSingleHelperRate
import LongTails.Proofs.SeparableLogisticSingleHelperHorizon

namespace LongTails.Proofs.SeparableLogisticSingleHelperTuning

open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticSingleHelperRate

lemma amounts {m δ T : ℝ} (mp:0<m) (mu:m≤1/2) (dp:0<δ) (du:δ≤1/10^6) (tp:1≤T) :
    let θ:=δ*m^2/(2^18*T)
    let B:=2^20*T/(δ^2*m^3)
    0<θ ∧ 0<B ∧ 4*θ≤δ*m/8 ∧ 1/(B*θ)≤δ*m/4 ∧ 8*T/B≤δ*m^2 ∧
      80*(4*T*θ)≤m^2/36 ∧ T*θ≤δ ∧ 2≤B*m := by
  intro θ B
  have tpos:0<T:=by linarith only [tp]
  have pos:0<θ:=by dsimp only [θ];positivity
  have bz:0<B:=by dsimp only [B];positivity
  have mass : m^2≤1 := by nlinarith only [pow_le_pow_left₀ mp.le mu 2]
  have id : T*θ=δ*m^2/2^18 := by dsimp only [θ];field_simp
  have thin : θ≤T*θ := by nlinarith only [mul_le_mul_of_nonneg_right tp pos.le]
  have bt : B*θ*(δ*m)=4 := by dsimp only [θ,B];field_simp;ring
  have mm : m^2≤m := by nlinarith only [mul_le_mul_of_nonneg_right mu mp.le,mp.le]
  have tcap : T*θ≤δ := by nlinarith only [id,mul_le_mul_of_nonneg_left mass dp.le,dp.le]
  have tiny : θ*δ≤1 := by nlinarith only [thin,tcap,du,mul_le_mul_of_nonneg_left du pos.le]
  refine ⟨pos,bz,by nlinarith only [thin,id,mul_le_mul_of_nonneg_left mm dp.le,mul_pos dp mp],?_,?_,?_,tcap,?_⟩
  · apply (div_le_iff₀ (mul_pos bz pos)).mpr;nlinarith only [bt]
  · apply (div_le_iff₀ bz).mpr
    apply (mul_le_mul_iff_left₀ pos).mp
    nlinarith only [id,congrArg (fun x:ℝ=>x*m) bt,mul_le_mul_of_nonneg_right du (sq_nonneg m),mm,mp]
  · nlinarith only [id,mul_le_mul_of_nonneg_right du (sq_nonneg m),sq_nonneg m]
  · nlinarith only [bt,mul_le_mul_of_nonneg_right tiny (mul_nonneg bz.le mp.le)]

lemma loss_logs {p:Params} (hn:(p.n:ℕ)=4) (ep:0<p.ε) (eu:p.ε≤1) :
    let L:=Real.log (2/p.ε)
    let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
    1/2≤L ∧ Real.log (80/m)≤17*L := by
  intro L m
  have n4 : (p.n:ℝ)=4 := by exact_mod_cast hn
  have mp : 0<m := lt_min (by norm_num) (by rw [n4];positivity)
  have lp : 1/2≤L := by
    have l:=Real.log_le_log (by norm_num : (0:ℝ)<2) ((le_div_iff₀ ep).mpr (by linarith only [eu] : 2*p.ε≤2))
    have z:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at z
    change 1/2≤Real.log (2/p.ε);linarith only [l,z]
  have one : p.ε/2≤m := le_min (by linarith only [eu]) (by rw [n4];linarith only [ep])
  have lg : Real.log (80/m)≤17*L := by
    have b:=Real.log_le_log (div_pos (by norm_num) mp) (show 80/m≤80*(2/p.ε) by
      apply (div_le_iff₀ mp).mpr
      apply (mul_le_mul_iff_left₀ ep).mp
      field_simp
      linarith only [one])
    rw [Real.log_mul (by norm_num) (by positivity)] at b
    have z : Real.log 80≤8 := by
      have z':=Real.log_le_log (by norm_num : (0:ℝ)<80) (by norm_num : (80:ℝ)≤2^8)
      rw [Real.log_pow] at z';change Real.log 80≤8*Real.log 2 at z';linarith only [z',Real.log_le_sub_one_of_pos zero_lt_two]
    change _≤17*Real.log (2/p.ε);linarith only [lp,b,z]
  exact ⟨lp,lg⟩

lemma cost {p:Params} (hn:(p.n:ℕ)=4) (ep:0<p.ε) (eu:p.ε≤1) (cu:(p.R/p.γ)^2<9) :
    count p≤⌈2^44*Real.log (2/p.ε)/(9-(p.R/p.γ)^2)⌉₊ := by
  let c:=(p.R/p.γ)^2
  let δ:=(9-c)/2^26
  let L:=Real.log (2/p.ε)
  let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
  let J:=⌊80/δ⌋₊+1
  let K:=⌊Real.log (80/m)/Real.log (19/18)⌋₊+1
  have n4 : (p.n:ℝ)=4 := by exact_mod_cast hn
  have mp : 0<m := lt_min (by norm_num) (by rw [n4];positivity)
  have dp : 0<δ := div_pos (sub_pos.mpr cu) (by positivity)
  have du : δ≤1 := by dsimp only [δ,c];nlinarith only [sq_nonneg (p.R/p.γ)]
  have cp : 0<9-c := sub_pos.mpr cu
  obtain ⟨lp,lg⟩:=loss_logs hn ep eu
  change 1/2≤L at lp
  change Real.log (80/m)≤17*L at lg
  have logbase : 1/19≤Real.log (19/18:ℝ) := by
    have b:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(19/18)⁻¹)
    rw [Real.log_inv] at b;norm_num at b ⊢;linarith only [b]
  have bp:0<Real.log (19/18:ℝ) := by linarith only [logbase]
  have num : 0≤Real.log (80/m) := Real.log_nonneg ((le_div_iff₀ mp).mpr (by
    have h : m≤1/2:=min_le_left _ _;linarith only [h]))
  have kn:=Nat.floor_le (div_nonneg num bp.le)
  have kup : (K:ℝ)≤325*L := by
    dsimp only [K];push_cast
    nlinarith only [(le_div_iff₀ bp).mp kn,lg,mul_le_mul_of_nonneg_right logbase (Nat.cast_nonneg (α:=ℝ) ⌊Real.log (80/m)/Real.log (19/18)⌋₊),lp]
  have jup : (J:ℝ)*δ≤81 := by
    dsimp only [J];push_cast
    nlinarith only [(le_div_iff₀ dp).mp (Nat.floor_le (show 0≤80/δ by positivity)),du]
  apply (Nat.cast_le (α:=ℝ)).mp
  apply le_trans _ (Nat.le_ceil _)
  change ((1+J*(2*(K+2)):ℕ):ℝ)≤_
  push_cast
  apply (le_div_iff₀ cp).mpr
  have eq:9-c=2^26*δ := by dsimp only [δ];ring
  change (1+(J:ℝ)*(2*((K:ℝ)+2)))*(9-c)≤2^44*L
  rw [eq]
  have cost:=mul_le_mul jup kup (Nat.cast_nonneg (α:=ℝ) K) (by norm_num : (0:ℝ)≤81)
  nlinarith only [cost,jup,du,lp,mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*L by linarith only [lp]) (by norm_num : (0:ℝ)≤1)]

end LongTails.Proofs.SeparableLogisticSingleHelperTuning
