import LongTails.Proofs.SeparableLogisticRelay.AdjustableWord
import LongTails.Proofs.SeparableLogisticRelay.AdjustableTune
namespace LogisticUniformCollision.Adjustable
open Real Set
noncomputable def periods (c A:ℝ):ℕ:=⌊c/(40*A)⌋₊
noncomputable def width (c A x:ℝ):=min (max (A/(2*c)) x) (2*A/c)
lemma bounds {c A:ℝ} (a:10^8≤A) (cc:10^6*A≤c):
    let M:=total (periods c A)
    0≤M ∧ M≤c/100000 ∧ 19/100≤M*(2*A/c) ∧ M*(A/(2*c))≤51/1000 ∧
    A/(2*c)≤2*A/c ∧ 0<A/(2*c) ∧ 2*A/c≤1/1000 ∧ 100≤c*(A/(2*c)):=by
  intro M
  have ap:0<A:=by linarith only [a]
  have cp:0<c:=by linarith only [a,cc]
  have cap:(periods c A:ℝ)≤c/(40*A):=Nat.floor_le (by positivity)
  have lo:c/(40*A)<(periods c A:ℝ)+1:=Nat.lt_floor_add_one _
  have small:= (le_div_iff₀ (show 0<40*A by positivity)).mp cap
  have wide:= (div_lt_iff₀ (show 0<40*A by positivity)).mp lo
  have mp:0≤M:=by dsimp only [M,total];positivity
  have mn:M*A≤c/10+5*A/2:=by dsimp only [M,total];nlinarith only [small]
  have mx:c/10-2*A≤M*A:=by dsimp only [M,total];nlinarith only [wide,ap]
  have mass:M≤c/100000:=by
    apply (mul_le_mul_iff_left₀ ap).mp
    nlinarith only [mn,cc,mul_le_mul_of_nonneg_left a cp.le]
  refine ⟨mp,mass,?_,?_,?_,by positivity,(div_le_iff₀ cp).mpr (by linarith only [cc,a]),?_⟩
  · rw [←mul_div_assoc,le_div_iff₀ cp];nlinarith only [mx,cc,ap]
  · rw [←mul_div_assoc,div_le_iff₀ (show 0<2*c by positivity)];nlinarith only [mn,cc,ap]
  · field_simp;linarith only [ap]
  · field_simp;linarith only [a]
lemma interval {c A:ℝ} (a:10^8≤A) (cc:10^6*A≤c) (x:ℝ):
    0<width c A x ∧ width c A x≤1/1000 ∧ 100≤c*width c A x ∧
      A/(2*c)≤width c A x ∧ width c A x≤2*A/c:=by
  obtain ⟨_,_,_,_,lu,lp,up,fit⟩:=bounds a cc
  have cp:0<c:=by linarith only [a,cc]
  have lower:A/(2*c)≤width c A x:=le_min (le_max_left ..) lu
  have upper:width c A x≤2*A/c:=min_le_right ..
  exact ⟨lp.trans_le lower,upper.trans up,fit.trans (mul_le_mul_of_nonneg_left lower cp.le),lower,upper⟩
lemma functions {c A:ℝ} (a:10^8≤A) (cc:10^6*A≤c) (k:ℝ) :
    let f:=fun x=>axes c k (width c A x)
    Continuous (fun x=>(f x).δ) ∧ Continuous (fun x=>(f x).s) ∧
      Continuous (fun x=>pulse c k (total (periods c A)) (width c A x)):=by
  intro f
  have wc:Continuous (width c A):=by unfold width;fun_prop
  have dp (x):0<width c A x:=(interval a cc x).1
  have cp:0<c:=by linarith only [a,cc]
  have pos (x):0<c-2/width c A x:=by
    have le:2/width c A x≤c/2:=(div_le_iff₀ (dp x)).mpr (by nlinarith only [(interval a cc x).2.2.1])
    linarith only [cp,le]
  have sc:Continuous (fun x=>(f x).s):=by
    change Continuous (fun x=>(1+3/4+2*k)^2/(c-2/width c A x))
    exact continuous_const.div (continuous_const.sub (continuous_const.div wc (fun x=>(dp x).ne'))) (fun x=>(pos x).ne')
  refine ⟨wc,sc,?_⟩
  change Continuous (fun x=>total (periods c A)*(f x).s+((3/4+2*k)*(k-1))*(total (periods c A)*width c A x)-(3/4+k*width c A x)/8)
  fun_prop
end LogisticUniformCollision.Adjustable
