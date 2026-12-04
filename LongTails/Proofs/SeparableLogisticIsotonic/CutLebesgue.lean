import LongTails.Proofs.SeparableLogisticIsotonic.CutTypical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutLebesgue

open MeasureTheory Set CutSlide CutDyadic CutTypical
open LongTails.Algorithms.SeparableLogisticContactStep

lemma sliding {f:ℝ→ℝ} (mo:Antitone f) {a b D K:ℝ} (ab:a≤b) (dn:0≤D) :
    K*(volume.restrict (Ioc a b)).real {x | K≤f x-f (x+D)} ≤ D*(f a-f (b+D)) := by
  have md:Antitone (fun x=>f (x+D)):=mo.comp_monotone (monotone_id.add monotone_const)
  have i:IntervalIntegrable f volume a b:=mo.intervalIntegrable
  have j:IntervalIntegrable (fun x=>f (x+D)) volume a b:=md.intervalIntegrable
  have fij:IntegrableOn (fun x=>f x-f (x+D)) (Ioc a b) volume:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mp (i.sub j)
  have h:=mul_meas_ge_le_integral_of_nonneg (μ:=volume.restrict (Ioc a b))
    (ae_of_all _ (fun x=> sub_nonneg.mpr (mo (show x≤x+D by linarith)))) fij K
  rw [←intervalIntegral.integral_of_le ab,intervalIntegral.integral_sub i j,
    intervalIntegral.integral_comp_add_right] at h
  have eq1:=intervalIntegral.integral_add_adjacent_intervals (a:=a) (b:=b) (c:=b+D)
    (f:=f) (μ:=volume) mo.intervalIntegrable mo.intervalIntegrable
  have eq2:=intervalIntegral.integral_add_adjacent_intervals (a:=a) (b:=a+D) (c:=b+D)
    (f:=f) (μ:=volume) mo.intervalIntegrable mo.intervalIntegrable
  have head:=intervalIntegral.integral_mono_on (μ:=volume) (f:=f) (g:=fun _=>f a) (a:=a) (b:=a+D)
    (by linarith) mo.intervalIntegrable intervalIntegrable_const (fun x hx=> mo hx.1)
  have tail:=intervalIntegral.integral_mono_on (μ:=volume) (f:=fun _=>f (b+D)) (g:=f) (a:=b) (b:=b+D)
    (by linarith) intervalIntegrable_const mo.intervalIntegrable (fun x hx=> mo hx.2)
  simp only [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at head tail
  rw [mul_sub];linarith only [h,eq1,eq2,head,tail]

lemma exceptional {n ε C V D K:ℝ} (np:1≤n) (ep:0<ε) (base:100000≤Real.log n)
    (lower:2147483648*Real.log n≤C) (cv:C≤V) (dn:0≤D) (cap:V+D≤2*C)
    (lg:Real.log (V+D)≤Real.log n/100)
    (acc:5*Real.log n≤2*(-Real.log ε)) (acc':2*(-Real.log ε)≤7*Real.log n) (kp:0<K) :
    let f:=fun x:ℝ=>(cutoff n x ε:ℝ)
    K*(volume.restrict (Ioc C V)).real {x | K+1≤f x-f (x+D)} ≤
      D*(2*Real.log (4*(V+D))+32*Real.log n*Real.sqrt (8*Real.log n/C)+1) := by
  intro f
  have cp:1≤C:=by linarith only [base,lower]
  let g:=fun x:ℝ=>(idx n ε C (max C x):ℝ)
  have mg:Antitone g:=fun a b le=> (Nat.cast_le (α:=ℝ)).mpr
    (idx_mono np ep cp (cp.trans (le_max_left ..)) (max_le_max_left C le))
  have sm:=sliding (f:=g) mg (K:=K) cv dn
  let μ:=volume.restrict (Ioc C V)
  have shapes {x:ℝ} (lo:C≤x) (hi:x≤2*C):g x≤f x ∧ f x≤g x+1:=by
    dsimp only [g,f];rw [max_eq_right lo];exact_mod_cast (price_window np ep cp lo hi)
  have restricted:μ.real {x | K+1≤f x-f (x+D)} ≤ μ.real {x | K≤g x-g (x+D)}:=by
    dsimp only [μ];rw [measureReal_restrict_apply' measurableSet_Ioc,measureReal_restrict_apply' measurableSet_Ioc]
    apply measureReal_mono
    intro x hx
    have lo:C≤x:=hx.2.1.le
    have hi:x≤V:=hx.2.2
    have p1: f x≤g x+1:=(shapes lo (by linarith)).2
    have p2: g (x+D)≤f (x+D):=(shapes (by linarith) (by linarith)).1
    exact ⟨by change K≤g x-g (x+D); have s:K+1≤f x-f (x+D):=hx.1; linarith only [s,p1,p2],hx.2⟩
    exact ne_top_of_le_ne_top (show volume (Ioc C V)≠⊤ by simp) (measure_mono inter_subset_right)
  have id0:g C=idx n ε C C:=by simp [g]
  have id1:g (V+D)=idx n ε C (V+D):=by simp [g,max_eq_right (show C≤V+D by linarith)]
  rw [id0,id1] at sm
  exact ((mul_le_mul_of_nonneg_left restricted kp.le).trans sm).trans (mul_le_mul_of_nonneg_left
    (total_width np ep base lower (by linarith only [cv,dn]) cap lg acc acc') dn)

end LongTails.Proofs.SeparableLogisticIsotonic.CutLebesgue
