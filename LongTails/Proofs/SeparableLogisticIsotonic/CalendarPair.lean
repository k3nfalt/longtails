import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPairRows
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPayment
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
noncomputable section
open CalendarProduct LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {I J E F:Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma pairExactRadius (A:Trace I E) (B:Trace J F) {V w K l u r:ℝ} (a:Shape A V w K l u) (b:Shape B V w K l u)
    (k64:64≤K) (r1:1≤r) (rk:r≤K) (v1:1≤V) (vw:V≤w) (u1:u≤1) :
    ∃D:Trace (I⊕J) (WithLp 2 (E×F)),Shape D V (w^2) (K^10) l (u+1/r) ∧
      D.length=(A.length+1)*B.length ∧ ‖D.axis‖^2=‖A.axis‖^2+‖B.axis‖^2:=by
  let S:=progress A A.length
  let L:=64*r*S
  let G:=1/K^6
  have w1:=v1.trans vw
  obtain ⟨v,h⟩:=roomOfShape A B a b k64 r1 rk w1
  let B':=scale B v
  let D:=compose A B' h
  have ax:‖D.axis‖^2=‖A.axis‖^2+‖B.axis‖^2:=by
    change ‖combine A.axis B.axis‖^2=_
    rw [←real_inner_self_eq_norm_sq,dot,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  refine ⟨D,?_,rfl,ax⟩
  have kp:0<K:=by linarith only [k64]
  have k1:1≤K:=by linarith only [k64]
  have rpos:=zero_lt_one.trans_le r1
  have sp:0<S:=zero_lt_one.trans_le (w1.trans a.lower)
  have vp:=zero_lt_one.trans_le v1
  have wp:=zero_lt_one.trans_le w1
  have sn:0≤Real.sqrt V:=Real.sqrt_nonneg V
  have pwr:4*K≤K^10:=by
    have t:=CalendarPayment.power (i:=2) (j:=10) k64 (by decide)
    nlinarith only [t,mul_le_mul_of_nonneg_right (show 4≤K by linarith only [k64]) kp.le]
  have high:=CalendarPayment.bounds k64 v1 vw r1 rk a.lower b.lower a.upper b.upper
    (sq_nonneg ‖A.axis‖) a.price b.slack
  have prog:progress D D.length=G*‖A.axis‖^2+L*progress B B.length:=by
    change progress (compose A B' h) ((compose A B' h).length)=_
    rw [combinedProgress];change _+progress (scale B v) B.length=_
    rw [scaleProgress]
  have bs(j:J):=macroBounds A B a b k64 r1 w1 u1 j
  let q(j:J):=mass A.axis (A.pos A.length) (L*B.dose j) (pitch B G j)
  have twice (j:J):q j≤2*(L*B.dose j):=(bs j).2.1.trans (by linarith only [mul_pos v (B.positive j)])
  have big(j:J):S≤L*B.dose j:=by
    have dose:=b.minDose j
    have one:=mul_le_mul r1 dose zero_le_one rpos.le
    dsimp only [L];nlinarith only [mul_le_mul_of_nonneg_right one sp.le,sp]
  have sep:0≤⟪A.pos A.length,A.axis⟫:=sp.le
  constructor
  · rw [prog];exact high.1
  · rw [prog];exact high.2.1
  · intro i;cases i with
    | inl i=>exact a.minDose i
    | inr j=>
      change 1≤q j
      have cmp:= (bs j).1
      change L*B.dose j≤2*q j at cmp
      have t:=mul_le_mul r1 (w1.trans a.lower) zero_le_one rpos.le
      have f:=mul_le_mul_of_nonneg_right t (B.positive j).le
      dsimp only [L] at cmp;nlinarith only [cmp,f,b.minDose j]
  · intro i;cases i with
    | inl i=>
      have ww:w≤w^2:=by nlinarith only [mul_nonneg wp.le (sub_nonneg.mpr w1)]
      exact (a.maxDose i).trans (mul_le_mul (by linarith only [pwr,kp]:K≤K^10) ww wp.le (pow_nonneg kp.le 10))
    | inr j=>
      change q j≤_
      exact ((twice j).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.maxDose j) v.le) (by norm_num : (0:ℝ)≤2))).trans high.2.2.2.1
  · exact uses A B a b
  · rw [Fintype.card_sum,Nat.cast_add]
    nlinarith only [a.rows,b.rows,mul_le_mul_of_nonneg_right pwr vp.le,mul_nonneg kp.le vp.le]
  · intro i;cases i with
    | inl i=>
      have eq:‖D.row (.inl i)‖=‖A.row i‖:=by
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖combine (A.row i) (0:F)‖^2=_
        rw [←real_inner_self_eq_norm_sq,dot,inner_zero_left,add_zero,real_inner_self_eq_norm_sq]
      rw [eq];exact ⟨(a.norm i).1,by linarith only [(a.norm i).2,one_div_pos.mpr rpos]⟩
    | inr j=>
      have H:=bs j
      have pp:=mul_pos v (B.positive j)
      have qp:0<q j:=h.positive j _ (pitch_mem B G j)
      have d:=CalendarProduct.distances A.axis (A.pos A.length) (B.row j) pp qp
      have lo:=mul_le_mul_of_nonneg_left (b.norm j).1 pp.le
      have top:=mul_le_mul_of_nonneg_right H.2.1 (norm_nonneg (D.row (.inr j)))
      refine ⟨le_of_mul_le_mul_left (lo.trans (d.1.trans top)) pp,?_⟩
      exact (CalendarProduct.radius _ _ _ pp qp r1 (b.norm j).1 (b.norm j).2 u1
        H.1 (by linarith only [H.2.1,pp]) H.2.2.1 H.2.2.2).2
  · rw [ax];linarith only [a.price,b.price,pwr,kp]
  · exact one_div_le_one_div_of_le (pow_pos kp _) (CalendarPayment.power (i:=6) (j:=10) k64 (by decide))
  · rw [prog];exact high.2.2.1
  · have neg:=thresholdSign A B' h (fun i=>(a.bias i).2) (fun j=>mul_nonpos_of_nonneg_of_nonpos v.le (b.bias j).2)
    intro i;refine ⟨?_,neg i⟩
    cases i with
    | inl i=>
      have z:w/V≤w^2/V:=by apply div_le_div_of_nonneg_right _ vp.le;nlinarith only [mul_nonneg wp.le (sub_nonneg.mpr w1)]
      exact (neg_le_neg (mul_le_mul (by linarith only [pwr,kp] : K≤K^10) z (div_nonneg wp.le vp.le) (pow_nonneg kp.le 10))).trans (a.bias i).1
    | inr j=>
      have s:0≤pitch B G j:=by
        rcases pitch_mem B G j with e|e
        · rw [e]
        · rw [Set.mem_singleton_iff] at e;rw [e];dsimp only [G];positivity
      have shrink:=mul_le_mul_of_nonneg_left (b.bias j).1 v.le
      rw [mul_neg] at shrink
      have term:=threshold_lower A.axis (A.pos A.length) (mul_pos v (B.positive j)) (h.positive j _ (pitch_mem ..)) (bs j).1
        (normPos A (fun i=>(a.norm i).2.trans u1) le_rfl) (big j) sep s shrink (mul_nonneg v.le (mul_nonneg kp.le (div_nonneg wp.le vp.le)))
      change _≤cut _ _ _ _ _
      exact (neg_le_neg (by linarith only [high.2.2.2.2] : 2*S+2*(L*(K*(w/V)))≤K^10*(w^2/V))).trans term
  · have paid:=interpolation A B' h a.reads (scaleCalibration B v b.reads) (fun j=>big j) twice
    constructor
    intro x z zp bd
    obtain ⟨y,reads,ort,cap⟩:=paid.interpolate x z zp bd
    exact ⟨y,reads,ort,cap.trans (mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right pwr sn]) zp)⟩

lemma pair (A:Trace I E) (B:Trace J F) {V w K l u r:ℝ} (a:Shape A V w K l u) (b:Shape B V w K l u)
    (k64:64≤K) (r1:1≤r) (rk:r≤K) (v1:1≤V) (vw:V≤w) (lp:0≤l) (u1:u≤1) :
    ∃D:Trace (I⊕J) (WithLp 2 (E×F)),Shape D V (w^2) (K^10) (l/2) (u+1/r) ∧
      D.length=(A.length+1)*B.length ∧ ‖D.axis‖^2=‖A.axis‖^2+‖B.axis‖^2:=by
  obtain ⟨D,h,len,cost⟩:=pairExactRadius A B a b k64 r1 rk v1 vw u1
  exact ⟨D,{h with norm:=fun i=> ⟨by linarith only [(h.norm i).1,lp],(h.norm i).2⟩},len,cost⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
