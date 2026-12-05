import LongTails.Proofs.SeparableLogisticBinomialGroupHitting
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticBinomialGroupFormula

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticBinomialGroupRate

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (acc : (p.n:ℝ)*p.ε≤1)
    (r : ℕ) (rn : 0<r) (large : 2^30*((r:ℝ)+2)^4≤p.n)
    (near : (p.R/p.γ)^2≤((r:ℝ)+2)+(p.n:ℝ)^2/(((p.n:ℝ)-((r:ℝ)+2))^2-((r:ℝ)+2))+1/(128*(p.n:ℝ)))
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let k:ℝ:=r+2
    let C:=k+n^2/((n-k)^2-k)
    let Y:=Real.log (4*(c+1)/p.ε)
    let q:=max p.ε (c-C)
    let X:=Y/Real.log (4/q)
    let a:=(⌊3*Y⌋₊+1+r).choose r
    let b:=(⌊15*X⌋₊+1+r+1).choose (r+1)
    let N:=⌈8*(c+1)*n+8*(1+Real.log (4*(c+1)))*((a:ℝ)+(b:ℝ))⌉₊
    0<rate p r ∧ ∀ (s : (gd p (rate p r)).Seed) (ξ : (j : ℕ) → O.Seed j),
      loss D.val (execute O (gd p (rate p r)) (fun _=>N) s ξ)≤p.ε := by
  intro n c k C Y q X a' b' N
  let m:=min (1/2) (n*p.ε/2)
  let d:=512*(max 0 (c-C)+m/(2^20*n))
  let U:=2*(c+1)*n
  let y:=Real.log (U/m)
  let b:=1/(4*d)
  let K:=⌊y/Real.log (3/2)⌋₊+1
  let J:=⌊y/Real.log b⌋₊+1
  let w:=Real.log (4*(c+1))
  let I:=⌊w/Real.log (3/2)⌋₊+1
  have kn : 2≤k := by dsimp only [k];linarith only [Nat.cast_nonneg (α:=ℝ) r]
  have wide : 10^6≤n := by change 2^30*k^4≤n at large;nlinarith only [large,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) kn 4]
  have n1 : 1≤n := by linarith only [wide]
  have np : 0<n := zero_lt_one.trans_le n1
  have cp : 0≤c := sq_nonneg _
  change n*p.ε≤1 at acc
  change c≤C+1/(128*n) at near
  have eu : p.ε≤1 := by nlinarith only [acc,mul_le_mul_of_nonneg_right n1 hε.le]
  have me : m=n*p.ε/2 := min_eq_right (by linarith only [acc])
  have mp : 0<m := by rw [me];positivity
  have dp : 0<d := by dsimp only [d];positivity
  have gap : max 0 (c-C)≤1/(128*n) := max_le (by positivity) (by linarith only [near])
  have spare : m/(2^20*n)=p.ε/2^21 := by rw [me];field_simp
  have nd : n*d≤5 := by
    dsimp only [d];rw [spare]
    have eq : n*(1/(128*n))=1/128 := by field_simp
    nlinarith only [acc,mul_le_mul_of_nonneg_left gap np.le,eq]
  have b2 : 2≤b := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [nd,mul_le_mul_of_nonneg_right wide dp.le])
  have bp : 0<b := by linarith only [b2]
  have bl:=Real.log_pos (by linarith only [b2] : 1<b)
  have qp : 0<q := hε.trans_le (le_max_left _ _)
  have ql : max 0 (c-C)≤q := max_le qp.le (le_max_right _ _)
  have cap : d≤1024*q := by dsimp only [d];rw [spare];linarith only [ql,le_max_left p.ε (c-C),hε]
  have compare : 4/q≤2^14*b := by
    dsimp only [b];rw [←div_eq_mul_one_div,div_le_div_iff₀ qp (by positivity)];linarith only [cap]
  have lcap : Real.log (4/q)≤15*Real.log b := by
    have z:=Real.log_le_log (by positivity : 0<4/q) compare
    rw [Real.log_mul (by norm_num) bp.ne',Real.log_pow] at z
    norm_num only [Nat.cast_ofNat] at z
    linarith only [z,Real.log_le_log zero_lt_two b2]
  have qu : q≤1 := max_le eu (by have h:1/(128*n)≤1 := (div_le_one (by positivity)).mpr (by linarith only [wide]);linarith only [near,h])
  have lp : 0<Real.log (4/q) := Real.log_pos ((lt_div_iff₀ qp).mpr (by linarith only [qu]))
  have yEq : y=Y := by dsimp only [y,Y,U];rw [me];congr 1;field_simp;ring
  have yp : 0≤Y := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [cp,eu]))
  have yn : 0≤y := yEq ▸ yp
  have u3:=Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<3/2)
  norm_num at u3
  have l3 : 0<Real.log (3/2) := Real.log_pos (by norm_num)
  have v : y/Real.log (3/2)≤3*Y := (div_le_iff₀ l3).mpr (by nlinarith only [mul_le_mul_of_nonneg_right u3 yp,yEq])
  have xp : 0≤X := div_nonneg yp lp.le
  have ratio : y/Real.log b≤15*X := (div_le_iff₀ bl).mpr (by
    have id : X*Real.log (4/q)=Y := div_mul_cancel₀ _ lp.ne'
    nlinarith only [id,mul_le_mul_of_nonneg_left lcap xp,yEq])
  have kle : K≤⌊3*Y⌋₊+1 := Nat.add_le_add_right (Nat.floor_le_floor v) 1
  have jle : J≤⌊15*X⌋₊+1 := Nat.add_le_add_right (Nat.floor_le_floor ratio) 1
  have ka : (K+r).choose r≤a' := Nat.choose_le_choose r (by omega)
  have jb : (J+r+1).choose (r+1)≤b' := Nat.choose_le_choose (r+1) (by omega)
  have size : ((2*max ((K+r).choose r) ((J+r+1).choose (r+1)):ℕ):ℝ)≤2*((a':ℝ)+(b':ℝ)) := by
    have h : 2*max ((K+r).choose r) ((J+r+1).choose (r+1))≤2*(a'+b') := by
      have := max_le (ka.trans (Nat.le_add_right a' b')) (jb.trans (Nat.le_add_left b' a'))
      omega
    exact_mod_cast h
  have wp : 0≤w := Real.log_nonneg (by linarith only [cp])
  have ip : (I:ℝ)≤3*w+1 := by
    dsimp only [I];push_cast
    have v : w/Real.log (3/2)≤3*w := (div_le_iff₀ l3).mpr (by nlinarith only [mul_le_mul_of_nonneg_right u3 wp])
    linarith only [v,Nat.floor_le (div_nonneg wp l3.le)]
  have sp : (0:ℝ)≤(a':ℝ)+(b':ℝ) := by positivity
  have endN : count p r≤N := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    change ((⌈2*U⌉₊+I*(2*max ((K+r).choose r) ((J+r+1).choose (r+1)))+4:ℕ):ℝ)≤8*(c+1)*n+8*(1+w)*((a':ℝ)+(b':ℝ))
    have mul:=mul_le_mul ip size (Nat.cast_nonneg _) (by linarith only [wp])
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,show ((4:ℕ):ℝ)=4 by norm_num]
    have cut:=Nat.ceil_lt_add_one (by dsimp only [U];positivity : 0≤2*U)
    dsimp only [U] at cut ⊢
    have base : 2*(2*(c+1)*n)+1+4≤8*(c+1)*n := by nlinarith only [mul_nonneg cp np.le,wide]
    have prod : (3*w+1)*(2*((a':ℝ)+(b':ℝ)))≤8*(1+w)*((a':ℝ)+(b':ℝ)) := by
      nlinarith only [sp,mul_nonneg wp sp]
    linarith only [cut,mul,base,prod]
  obtain ⟨pos,hit⟩:=SeparableLogisticBinomialGroupHitting.hit D hγ hε r rn large near
  refine ⟨pos,fun s ξ=>?_⟩
  rw [execute_stopped p D (rate p r) O hO]
  exact SeparableLogisticAccuracyRange.stopped_later _ _ endN hit

end LongTails.Proofs.SeparableLogisticBinomialGroupFormula
