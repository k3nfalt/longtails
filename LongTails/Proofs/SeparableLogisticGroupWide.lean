import LongTails.Proofs.SeparableLogisticGroupFormula
import LongTails.Proofs.SeparableLogisticGrowingFormula
import LongTails.Proofs.SeparableLogisticGroupLogs

namespace LongTails.Proofs.SeparableLogisticGroupWide

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticGroupRate

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (acc : (p.n:ℝ)*p.ε≤1)
    (r : ℕ) (rn : 0<r) (large : 2^30*((r:ℝ)+2)^4≤p.n) (near : (p.R/p.γ)^2≤((r:ℝ)+2)+2)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let k:ℝ:=r+2
    let C:=k+n^2/((n-k)^2-k)
    let Y:=Real.log (4*(c+1)/p.ε)
    let q:=max p.ε (c-C)
    let A:=32*(1+Y)
    let B:=2048*(1+Y/Real.log (4/q))
    let N:=⌈8*(c+1)*n+128*(1+Real.log (4*(c+1)))*(A^r+B^(r+1))⌉₊
    0<combined p r ∧ ∀ (s : (gd p (combined p r)).Seed) (ξ : (j : ℕ) → O.Seed j),
      loss D.val (execute O (gd p (combined p r)) (fun _=>N) s ξ)≤p.ε := by
  intro n c k C Y q A B N
  have kn : 2≤k := by dsimp only [k];linarith only [Nat.cast_nonneg (α:=ℝ) r]
  have cp : 0≤c := sq_nonneg _
  change c≤k+2 at near
  change 2^30*k^4≤n at large
  change n*p.ε≤1 at acc
  have nk : k≤k^4 := by nlinarith only [sq_nonneg (k^2-1),mul_le_mul_of_nonneg_right kn (by linarith only [kn] : 0≤k),kn]
  have n1 : 1≤n := by nlinarith only [large,nk,kn]
  have nup : c+1≤n := by nlinarith only [large,nk,kn,near]
  have eu : p.ε≤1 := by nlinarith only [acc,mul_le_mul_of_nonneg_right n1 hε.le]
  obtain ⟨qp,qu,mid,far⟩:=SeparableLogisticGroupLogs.shifts kn large hε eu near
  change 0<q at qp
  change q≤1 at qu
  have lp:=Real.log_pos ((lt_div_iff₀ qp).mpr (by linarith only [qu] : 1*q<4))
  have yp : 0≤Y := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [eu,cp]))
  let X:=Y/Real.log (4/q)
  have xp : 0≤X := div_nonneg yp lp.le
  have xY : X*Real.log (4/q)=Y := div_mul_cancel₀ _ lp.ne'
  have bpos : 2048≤B := by change 2048≤2048*(1+X);linarith only [xp]
  have apos : 0≤A := by dsimp only [A];positivity
  let w:=1+Real.log (4*(c+1))
  have wp : 0≤w := by dsimp only [w];linarith only [Real.log_nonneg (by linarith only [cp] : 1≤4*(c+1))]
  have lift (η : ℝ) (z : ℝ) (h : 0<η ∧ ∀ (s : (gd p η).Seed) (ξ : (j : ℕ) → O.Seed j),
      loss D.val (execute O (gd p η) (fun _=>⌈8*(c+1)*n+64*w*z⌉₊) s ξ)≤p.ε)
      (cost : z≤2*(A^r+B^(r+1))) :
      0<η ∧ ∀ (s : (gd p η).Seed) (ξ : (j : ℕ) → O.Seed j),
        loss D.val (execute O (gd p η) (fun _=>N) s ξ)≤p.ε := by
    have bigger : ⌈8*(c+1)*n+64*w*z⌉₊≤N := Nat.ceil_le_ceil (by
      change _≤8*(c+1)*n+128*w*(A^r+B^(r+1));nlinarith only [mul_le_mul_of_nonneg_left cost wp])
    refine ⟨h.1,fun s ξ=>?_⟩
    have m:=h.2 s ξ
    rw [execute_stopped p D η O hO] at m ⊢
    exact SeparableLogisticAccuracyRange.stopped_later D.val η bigger m
  by_cases inner : c≤C+1/(128*n)
  · rw [show combined p r=rate p r from ite_eq_left inner]
    let z:=32*(1+X)
    apply lift _ (A^r+z^(r+1)) (SeparableLogisticGroupFormula.upper D hγ hε acc r rn large inner O hO)
    have zn : 0≤z := by dsimp only [z];positivity
    have lim : z≤B := by change 32*(1+X)≤2048*(1+X);linarith only [xp]
    nlinarith only [pow_le_pow_left₀ zn lim (r+1),pow_nonneg apos r,pow_nonneg zn (r+1)]
  by_cases edge : c≤k+1+1/256
  · rw [show combined p r=LongTails.Algorithms.SeparableLogisticGrowingRate.rate p (r-1) from (ite_eq_right inner).trans (ite_eq_left edge)]
    let a:=max p.ε (c-(k+1))
    have rr : ((r-1:ℕ):ℝ)+4=k+1 := by dsimp only [k];rw [Nat.cast_sub rn,Nat.cast_one];ring
    have h:=SeparableLogisticGrowingFormula.upper D hγ hε acc (r-1) (by rw [rr];exact edge) O hO
    dsimp only at h
    rw [rr,show r-1+1=r by omega,show r-1+2=r+1 by omega] at h
    let z:=32*(1+Y/Real.log (4/a))
    apply lift _ (A^r+z^(r+1)) h
    have az : 0<a := hε.trans_le (le_max_left _ _)
    have au : a≤1 := max_le eu (by linarith only [near])
    have al:=Real.log_pos ((lt_div_iff₀ az).mpr (by linarith only [au] : 1*a<4))
    have lg : Real.log (4/q)≤2*Real.log (4/a) := mid (le_of_not_ge inner)
    have ratio : Y/Real.log (4/a)≤2*X := (div_le_iff₀ al).mpr (by nlinarith only [mul_le_mul_of_nonneg_left lg xp,xY])
    have lim : z≤B := by change 32*(1+Y/Real.log (4/a))≤2048*(1+X);linarith only [ratio,xp]
    have zn : 0≤z := by dsimp only [z];positivity
    nlinarith only [pow_le_pow_left₀ zn lim (r+1),pow_nonneg apos r,pow_nonneg zn (r+1)]
  rw [show combined p r=LongTails.Algorithms.SeparableLogisticGrowingRate.rate p r from (ite_eq_right inner).trans (ite_eq_right edge)]
  let t:=32*(1+Y/Real.log (4/p.ε))
  have raw:=SeparableLogisticGrowingFormula.upper D hγ hε acc r (by change c≤(r:ℝ)+4+1/256;dsimp only [k] at near;linarith only [near]) O hO
  dsimp only at raw
  have maxEq : max p.ε (c-((r:ℝ)+4))=p.ε := max_eq_left (by dsimp only [k] at near;linarith only [hε,near])
  change 0<_ ∧ ∀ _ _,_≤_ at raw
  rw [maxEq] at raw
  apply lift _ (A^(r+1)+t^(r+2)) raw
  have logmax : Real.log (4/q)≤11 := far (le_of_not_ge edge)
  have ab : A≤B := by change 32*(1+Y)≤2048*(1+X);nlinarith only [mul_le_mul_of_nonneg_left logmax xp,xY,xp]
  have lε : 0<Real.log (4/p.ε) := Real.log_pos ((lt_div_iff₀ hε).mpr (by linarith only [eu]))
  have ycap : Y≤2*Real.log (4/p.ε) := by
    have pre : 4*(c+1)/p.ε≤(4/p.ε)^2 := by
      rw [div_pow,div_le_div_iff₀ hε (sq_pos_of_pos hε)]
      have p:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right nup hε.le) hε.le
      nlinarith only [p,mul_le_mul_of_nonneg_right acc hε.le,hε]
    have h:=Real.log_le_log (by positivity : 0<4*(c+1)/p.ε) pre
    rwa [Real.log_pow,Nat.cast_ofNat] at h
  have tn : 0≤t := by dsimp only [t];positivity
  have tu : t≤96 := by dsimp only [t];linarith only [(div_le_iff₀ lε).mpr ycap]
  have pow : t^(r+2)≤B^(r+1) := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt rn)
    rw [show j+1+2=j+3 by omega,show j+1+1=j+2 by omega,pow_add,pow_add]
    apply mul_le_mul (pow_le_pow_left₀ tn (by linarith only [tu,bpos]) _) _ (pow_nonneg tn _) (by positivity)
    exact (pow_le_pow_left₀ tn tu 3).trans ((by norm_num : (96:ℝ)^3≤2048^2).trans (pow_le_pow_left₀ (by norm_num) bpos 2))
  nlinarith only [pow,pow_le_pow_left₀ apos ab (r+1),pow_nonneg apos r]

end LongTails.Proofs.SeparableLogisticGroupWide
