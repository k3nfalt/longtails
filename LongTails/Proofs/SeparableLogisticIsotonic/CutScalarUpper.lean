import LongTails.Proofs.SeparableLogisticIsotonic.CutWordGrid
import LongTails.Proofs.SeparableLogisticGridCalibration

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutScalarUpper

open SeparableLogisticEnergyBlocks SeparableLogisticEnergyGrid SeparableLogisticCellPrefix
open SeparableLogisticGridPacking SeparableLogisticScalarReceipt SeparableLogisticScalarReserve
open LogisticRenewal.Isotonic CutWordGrid

lemma support {a:ℕ→ℝ} {A C:ℝ} {N:ℕ} (word:ValidWord a N A C) (t:ℕ) (ht:t≤N)
    {b:ℝ} (bp:0<b) (k:ℕ) (kp:0<k) (cp:0<C) :
    let E:=accum (fun i=>3*(a i)^2)
    load a E b k t≤Real.sqrt (C*(k:ℝ)) := by
  intro E
  let e:=fun i=>3*(a i)^2
  let s:=fun j=>left (cell E (b/2^j)) t
  have start j:s j≤t:=left_le _ _
  have band j:E t-E (s j)≤(b/2^j)^2:=(short (div_pos bp (by positivity)) (fun i=>Finset.sum_nonneg (fun j _=>show 0≤e j by dsimp [e];positivity)) t).le
  let w:=weight b s k
  have hw:=bounds bp s k
  have X:(∑i∈Finset.range t,w i*a i)=load a E b k t:=by
    rw [show w=weight b s k from rfl,lin a b s k t start]
    apply Finset.sum_congr rfl
    intro j _;dsimp [load,before,s];field_simp
  have Q:=quadratic bp s e (fun i=>by dsimp [e];positivity) t start band k
  let r:=Real.sqrt (C/(k:ℝ))
  have kk:0<(k:ℝ):=by exact_mod_cast kp
  have rp:0<r:=Real.sqrt_pos.mpr (div_pos cp kk)
  have rs:r^2*(k:ℝ)=C:=by dsimp only [r];rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ kk.ne']
  have got:=word.2 t ht (fun i=>r*w i) (fun i=>mul_nonneg rp.le (hw.2 i).1)
    (fun i j ij=>mul_le_mul_of_nonneg_left (hw.1 ij) rp.le)
  have value (i:ℕ):contact (r*w i*a i)=2*r*(w i*a i)-(r^2/3)*((w i)^2*e i):=by
    dsimp only [contact,e];ring
  simp only [fee,value,Finset.sum_sub_distrib,←Finset.mul_sum,X] at got
  have hquad: (∑i∈Finset.range t,(w i)^2*e i) ≤3*k:=Q
  have pp:load a E b k t≤r*k:=by
    apply (le_of_mul_le_mul_left (a:=2*r) ?_ (by positivity))
    nlinarith only [mul_le_mul_of_nonneg_left hquad (show 0≤r^2/3 by positivity),rs,got]
  apply pp.trans_eq
  apply (sq_eq_sq₀ (mul_nonneg rp.le kk.le) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg cp.le kk.le)];nlinarith only [congrArg (fun x=>x*(k:ℝ)) rs]

lemma deficit {A C:ℝ} (a1:1≤A) (cp:0<C) :
    let g:=1/Real.sqrt C
    let V:=A^(min 1 (g*Real.sqrt (Real.log A))/2^30)
    (LogisticRenewal.Thermal.envelope A C:ℝ)*V^2≤2*A*(1+C) := by
  intro g V
  let N:=LogisticRenewal.Thermal.envelope A C
  obtain ⟨a,old⟩:=(Balance.actual (zero_lt_one.trans_le a1)).mp (Balance.extremum (A:=A) cp.le)
  let b (i:ℕ):=max 1 (a i)
  have eq(i:ℕ)(it:i<N):b i=a i:=max_eq_right (old.1 i it).1
  have word:ValidWord b N A C:=by
    refine ⟨fun i it=>eq i it ▸ old.1 i it,?_⟩
    intro t ht v vn vm
    apply le_trans _ (old.2 t ht v vn vm)
    apply le_of_eq;apply Finset.sum_congr rfl
    intro i hi;rw [eq i ((Finset.mem_range.mp hi).trans_le ht)]
  have bp(i:ℕ):0≤b i:=zero_le_one.trans (le_max_left ..)
  have gp:0<g:=one_div_pos.mpr (Real.sqrt_pos.mpr cp)
  obtain ⟨_,_,d,j,hd,hj,hval⟩:=SeparableLogisticGridCalibration.calibration a1 gp
  let k:=2*d*j
  have kc:(2:ℝ)^k≤A:=by
    apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le a1)).mp
    rw [Real.log_pow]
    have two:0<Real.log 2:=Real.log_pos (by norm_num)
    have al:=Nat.floor_le (div_nonneg (Real.log_nonneg a1) two.le)
    apply (le_div_iff₀ two).mp
    exact (Nat.cast_le (α:=ℝ)).mpr hj |>.trans al
  have len:=SeparableLogisticGridDuration.length b (K:=0) (g:=g) (m:=1) bp le_rfl gp
    (zero_lt_one.trans_le a1) hd j N zero_le_one (fun i _=>le_max_left ..) (by rw [mul_zero];linarith only [a1]) (by simpa only [mul_one] using kc)
  have hbound:∀t<N,g*load b (accum (fun i=>3*(b i)^2)) A k t≤Real.sqrt (32*(k:ℝ)):=by
    intro t ht
    by_cases kp:0<k
    · have sg:=support word t ht.le (zero_lt_one.trans_le a1) k kp cp
      apply (mul_le_mul_of_nonneg_left sg gp.le).trans
      rw [Real.sqrt_mul cp.le,show g*(Real.sqrt C*Real.sqrt (k:ℝ))=Real.sqrt (k:ℝ) by dsimp only [g];field_simp]
      apply Real.sqrt_le_sqrt;nlinarith only [Nat.cast_nonneg (α:=ℝ) k]
    · have h:k=0:=by omega
      simp [load,h]
  have L:=len (by simpa only [k,zero_mul,add_zero,Nat.cast_mul,Nat.cast_ofNat] using hbound)
  have paid:=mass_budget (zero_lt_one.trans_le a1) word
  change accum b N≤A*C at paid
  have V0:0≤V^2:=sq_nonneg _
  change (N:ℝ)*V^2≤_
  let P:=Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))
  have P0:0<P:=Real.exp_pos _
  change P*V^2≤2*(2:ℝ)^j at hval
  have L':(N:ℝ)*2^j≤P*(A+accum b N):=by simpa only [mul_one] using L
  have U:=mul_le_mul_of_nonneg_right L' V0
  have H:=mul_le_mul_of_nonneg_left hval (add_nonneg (zero_le_one.trans a1) (show 0≤accum b N from Finset.sum_nonneg (fun i _=>bp i)))
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<2^j by positivity)).mp
  nlinarith only [U,H,mul_le_mul_of_nonneg_right paid (show (0:ℝ)≤2*(2:ℝ)^j by positivity)]

end LongTails.Proofs.SeparableLogisticIsotonic.CutScalarUpper
