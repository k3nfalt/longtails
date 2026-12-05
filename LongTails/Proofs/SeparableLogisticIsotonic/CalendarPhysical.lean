import LongTails.Proofs.SeparableLogisticIsotonic.CalendarFunds
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarInteger
noncomputable section
open CalendarTrace CalendarLaunch CalendarFrame LogisticRenewal.Motif LogisticRenewal.Period.Empirical
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open scoped RealInnerProductSpace
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma hard {p:Params} (A:Trace I E) {K V w θ r η c g:ℝ} (H:Shape A V w K (1/8) 1)
    (k1:1≤K) (v1:1≤V) (vw:V≤w) (r0:2048≤r) (price:16+‖A.axis‖^2≤c) (ck:c≤K)
    (rp:0<p.R) (gp:0<g) (exactγ:p.R*g=p.γ) (gc:g^2*c=1) (he:p.ε<Real.log 2)
    (pop:256*(K*V+2)≤(p.n:ℝ)) (fund:65536*r*K^2*w≤θ) (heat:8*Real.log (16+θ+K*w)≤r/K)
    (acc:θ*p.ε≤1) (big:θ≤η*p.R^2) :
    ∃D:Instance p,∀t≤A.length,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  let n:ℝ:=p.n
  let P:=16+θ+K*w
  let B:=θ/n
  let v:=η*p.R^2/θ
  let b:=Real.sqrt (c-‖A.axis‖^2)
  have np:0<n:=by dsimp only [n]; exact_mod_cast p.n.pos
  have n1:1≤n:=by dsimp only [n]; exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have kp:=zero_lt_one.trans_le k1
  have vr:=zero_lt_one.trans_le v1
  have wp:=vr.trans_le vw
  have w1:=v1.trans vw
  have rr:0<r:=by linarith only [r0]
  have tp:0<θ:=(show 0<65536*r*K^2*w by positivity).trans_le fund
  have pp:16≤P:=by dsimp only [P];linarith only [tp.le,mul_nonneg kp.le wp.le]
  have bp:0<B:=div_pos tp np
  have vv:1≤v:=(one_le_div tp).mpr big
  have vp:=zero_lt_one.trans_le vv
  have gain:=mul_pos vp rr
  let D:=scale A gain
  let dose i:=r*A.dose i
  have floor(i):1≤dose i:=one_le_mul_of_one_le_of_one_le (by linarith only [r0]) (H.minDose i)
  have mass: (∑i,dose i)≤r*(K*w):=by
    change (∑i,r*A.dose i)≤_;rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((used_sum A H.used).trans H.upper) rr.le
  have bn:B*n=θ:=div_mul_cancel₀ _ np.ne'
  have lim:K≤K^2:=by simpa only [pow_one] using pow_le_pow_right₀ k1 (by decide:1≤2)
  obtain ⟨N⟩:=allocate dose (p.n:ℕ) bp (fun i=>zero_lt_one.trans_le (floor i))
    (by linarith only [H.rows,pop]) (by
      change 512*(∑i,dose i)≤B*n;rw [bn]
      nlinarith only [mass,fund,mul_le_mul_of_nonneg_right lim (mul_pos rr wp).le,mul_nonneg rr.le (mul_pos kp wp).le])
  let Q:=v*B*(N.k:ℝ)
  have Qb:v*θ/2≤Q:=by
    dsimp only [Q];nlinarith only [mul_le_mul_of_nonneg_left N.half (mul_pos vp bp).le,congrArg (fun x:ℝ=>v*x) bn]
  have upper:Q≤v*θ:=by
    have h:(N.k:ℝ)≤n:=(Nat.cast_le (α:=ℝ)).mpr N.below
    dsimp only [Q];nlinarith only [mul_le_mul_of_nonneg_left h (mul_pos vp bp).le,congrArg (fun x:ℝ=>v*x) bn]
  have sq:b^2=c-‖A.axis‖^2:=Real.sq_sqrt (by linarith only [price])
  have b4:4≤b:=by nlinarith only [sq,price,Real.sqrt_nonneg (c-‖A.axis‖^2)]
  have c1:1≤c:=by linarith only [price,sq_nonneg ‖A.axis‖]
  have eq:‖D.axis‖^2+b^2=c:=by change ‖A.axis‖^2+b^2=c;linarith only [sq]
  obtain ⟨q128,qc,warm,move,cool,pad⟩:=scalar vv k1 w1 r0 fund Qb ck b4
  have glm:Real.log (1+B)≤r:=by
    have ub:B≤θ:=div_le_self tp.le n1
    have log:=Real.log_le_log (by positivity:0<1+B) (show 1+B≤P by dsimp only [P];linarith only [ub,mul_nonneg kp.le wp.le])
    have p1:1≤P:=by linarith only [pp]
    have easy:r/K≤r:=div_le_self rr.le k1
    linarith only [log,heat,easy,Real.log_nonneg p1]
  let s:=fun i=>odds B (dose i)
  obtain ⟨z,reads,orth,size⟩:=bias A H v1 vw k1 (by linarith only [r0]) vv bp glm
  apply witness D z N.m N.k s (B:=v*B) (Q:=Q) (G:=v*(r/K)) (g:=g) (c:=c) (b:=b) _ q128 (mul_pos vp bp) rfl N.total _ N.positive rp gp exactγ gc he H.norm eq c1 b4 _ orth
    (size.trans warm) _ reads (fun i=>(bounds bp (floor i)).1) _ _ _ cool pad _ _
  · dsimp only [v,B,n];field_simp
  · rw [←Finset.mul_sum]
    change v*B*(∑i,(N.m i:ℝ))+2*(v*B)≤(v*B*(N.k:ℝ))/64
    nlinarith only [mul_le_mul_of_nonneg_left N.room (mul_pos vp bp).le]
  · have sq':‖normal D.axis b‖^2=c:=(cert D.axis eq c1).1
    have h:‖normal D.axis b‖≤c:=by nlinarith only [sq',norm_nonneg (normal D.axis b),mul_nonneg (sub_nonneg.mpr c1) (zero_le_one.trans c1)]
    exact h.trans qc
  · rw [show progress D D.length=(v*r)*progress A A.length from scaleProgress A gain A.length]
    exact (mul_le_mul_of_nonneg_left H.upper gain.le).trans move
  · intro i
    change v*B*(N.m i:ℝ)*Real.sigmoid (-odds B (dose i))=(v*r)*A.dose i
    have hit:=N.response i
    change _=r*A.dose i at hit
    linear_combination v*hit
  · intro i;change 2048≤(v*r)*A.dose i
    have m:=mul_le_mul vv (H.minDose i) (by norm_num) vp.le
    nlinarith only [r0,mul_le_mul_of_nonneg_right m rr.le]
  · change v*(r/K)≤(v*r)*A.gap
    nlinarith only [mul_le_mul_of_nonneg_left H.heat gain.le,show v*(r/K)=(v*r)*(1/K) by ring]
  · change 256*((A.length:ℝ)+1)*(Q*Real.exp (-(v*(r/K))))≤1
    apply thermal pp vv heat _ (by dsimp only [Q];positivity) _
    · dsimp only [P];linarith only [length_le A H.minDose,H.upper,tp.le]
    · dsimp only [P];nlinarith only [upper,vp.le,mul_nonneg vp.le (mul_pos kp wp).le]
  · intro i;change 2*(v*B*n)*p.ε<(v*r)*A.dose i
    have g0:=mul_le_mul_of_nonneg_left (H.minDose i) gain.le
    nlinarith only [mul_le_mul_of_nonneg_left acc vp.le,congrArg (fun x:ℝ=>v*x*p.ε) bn,
      g0,mul_le_mul_of_nonneg_right r0 vp.le,vp]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarInteger
