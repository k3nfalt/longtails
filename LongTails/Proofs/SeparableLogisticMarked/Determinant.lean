import LongTails.Proofs.SeparableLogisticMarked.Spectrum
import LongTails.Proofs.SeparableLogisticMarked.MarkedRecursion

namespace LongTails.Proofs.SeparableLogisticMarked

open scoped RealInnerProductSpace
namespace ObtuseClock
noncomputable section
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def face {n:ℕ}(e:Fin n→I):Finset I:=Finset.univ.image e
omit [Fintype I] in
lemma eraseFace {n:ℕ}(e:Fin (n+1)→I)(inj:Function.Injective e)(k:Fin (n+1)):
    (face e).erase (e k)=face (e ∘ k.succAbove):=by
  classical
  ext j
  simp only [face,Finset.mem_erase,Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
  constructor
  · rintro ⟨h,i,rfl⟩
    obtain ⟨v,hv⟩:=Fin.exists_succAbove_eq (show i≠k from fun eq=>h (congrArg e eq))
    exact ⟨v,congrArg e hv⟩
  · rintro ⟨i,rfl⟩
    exact ⟨fun h=>Fin.succAbove_ne k i (inj h),_,rfl⟩
omit [Fintype I] in
lemma layer {n:ℕ}(e:Fin (n+1)→I)(inj:Function.Injective e)(x:I→E)
    (q B m σ K:ℝ)(b:Fin (n+1)→ℝ)(H:Fin (n+1)→ℕ)(Hmax:ℕ)
    (sp:0<σ)(su:σ≤1)(kp:0≤K)(bn:∀i,0≤b i)(mass:(∑i,b i)=1)(hm:∀i,H i≤Hmax)
    (gain:∀j,σ≤∑i,b i*⟪x (e j),x (e i)⟫)
    (price:∀j,(∑i,b i*(H i:ℝ)*max 0 (-⟪x (e j),x (e i)⟫))≤K*(∑i,b i*⟪x (e j),x (e i)⟫))
    (child:∀i,WeightedReturn.MarkTree x q B m (face (e ∘ i.succAbove)) (H i)):
    WeightedReturn.MarkTree x q B m (face e) (WeightedReturn.length q B m σ K Hmax):=by
  classical
  let l:=Function.invFun e
  have leq(i):l (e i)=i:=Function.leftInverse_invFun inj i
  have sumf(f:I→ℝ):(∑i∈face e,f i)=∑j,f (e j):=Finset.sum_image (fun _ _ _ _ hi=>inj hi)
  apply WeightedReturn.MarkTree.layer (face e) (b ∘ l) (H ∘ l) Hmax σ K sp su kp
  · exact fun i _=>bn _
  · simpa only [sumf,Function.comp_apply,leq] using mass
  · exact fun i _=>hm _
  · intro j hj
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hj
    simpa only [WeightedReturn.gain,sumf,Function.comp_apply,leq] using gain k
  · intro j hj
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hj
    simpa only [WeightedReturn.price,WeightedReturn.negGram,WeightedReturn.gain,sumf,Function.comp_apply,leq] using price k
  · intro j hj
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hj
    simpa only [eraseFace e inj k,Function.comp_apply,leq] using child k
end
end ObtuseClock

namespace ObtuseClock
noncomputable section
def rankClock (P:ℕ)(q J:ℝ)(n:ℕ):ℕ:=⌈(10000*((P:ℝ)+1)*(q+1))^n/J⌉₊
lemma rankStep (P:ℕ)(q B m g J:ℝ)(n:ℕ)(qh:1≤q)(bp:0<B)(mp:0<m)(gp:0<g)
    (budget:16*q≤B*m*g^2)(jp:0<J)(ju:J≤1):
    let A:=(10000*((P:ℝ)+1)*(q+1))^n/J
    WeightedReturn.length q B m (g^2/2) (4*(P:ℝ)*A) (rankClock P q J n)≤rankClock P q J (n+1):=by
  intro A
  have ap:1≤A:=by
    apply (le_div_iff₀ jp).2; rw [one_mul]
    exact ju.trans (one_le_pow₀ (by nlinarith only [qh,(Nat.cast_nonneg P:0≤(P:ℝ)),mul_nonneg (Nat.cast_nonneg P:0≤(P:ℝ)) (zero_le_one.trans qh)]))
  have ap0:0≤A:=zero_le_one.trans ap
  have w:8*(q/B)/(g^2/2*m)≤1:=by
    rw [div_le_iff₀ (by positivity)]
    rw [one_mul,mul_div_assoc',div_le_iff₀ bp]
    nlinarith only [budget]
  have warm:⌈8*(q/B)/(g^2/2*m)⌉₊≤1:=Nat.ceil_le.mpr (by simpa using w)
  have ca:(rankClock P q J n:ℝ)≤A+1:=(Nat.ceil_lt_add_one ap0).le
  have rate:(⌈4*(4*(P:ℝ)*A)⌉₊:ℝ)≤16*(P:ℝ)*A+1:=by convert (Nat.ceil_lt_add_one (by positivity:0≤4*(4*(P:ℝ)*A))).le using 1; ring
  have span:(3:ℝ)*(rankClock P q J n)+⌈4*(4*(P:ℝ)*A)⌉₊+1≤(16*(P:ℝ)+9)*A:=by linarith only [ca,rate,ap]
  have sc:(LogisticSimplex.scales q:ℝ)≤4*q+2:=by
    unfold LogisticSimplex.scales;push_cast;linarith only [(Nat.ceil_lt_add_one (show 0≤4*q by linarith only [qh])).le]
  have prod:=mul_le_mul sc span (by positivity) (by linarith only [qh])
  have realcap:(1:ℝ)+(LogisticSimplex.scales q:ℝ)*(3*(rankClock P q J n)+⌈4*(4*(P:ℝ)*A)⌉₊+1)≤
      (⌈(10000*((P:ℝ)+1)*(q+1))^(n+1)/J⌉₊:ℝ):=by
    apply le_trans _ (Nat.le_ceil _)
    have eq:(10000*((P:ℝ)+1)*(q+1))^(n+1)/J=10000*((P:ℝ)+1)*(q+1)*A:=by dsimp [A];ring
    rw [eq];have qa:0≤q*A:=by positivity
    have pqa:0≤(P:ℝ)*(q*A):=by positivity
    have pa:0≤(P:ℝ)*A:=by positivity
    nlinarith only [prod,ap,qa,pa,pqa]
  apply (Nat.add_le_add_right warm _).trans
  unfold rankClock at realcap ⊢
  exact_mod_cast realcap
end
end ObtuseClock

open Matrix
open scoped RealInnerProductSpace
namespace ObtuseClock
noncomputable section
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [Fintype I] in
lemma rankTree (root:ℕ)(rootPos:0<root)(x:I→E)(R:Matrix I I ℝ)(l:I→ℝ)(lp:∀i,0<l i)(norm:∀i,R i i=1)
    (scale:∀i j, ⟪x i,x j⟫=l i*R i j*l j)(pdR:R.PosDef)
    (off:∀i j,i≠j→⟪x i,x j⟫≤0)
    (u:E)(un:‖u‖≤1)(g q B m:ℝ)(gp:0<g)(gu:g≤1)(margin:∀i,g≤⟪u,x i⟫)
    (qh:1≤q)(bp:0<B)(mp:0<m)(temp:16*q≤B*m*g^2):
    ∀(n:ℕ)(e:Fin n→I),n≤root→Function.Injective e→
      WeightedReturn.MarkTree x q B m (face e) (rankClock root q (R.submatrix e e).det n):=by
  intro n;induction n with
  | zero=>
    intro e _ _
    simpa [face,rankClock] using (WeightedReturn.MarkTree.empty (x:=x) (q:=q) (B:=B) (m:=m))
  | succ n ih=>
    intro e nn inj
    let P:=R.submatrix e e
    let G:=gram ℝ (x ∘ e)
    let J:=P.det
    let A:=(10000*((root:ℝ)+1)*(q+1))^n/J
    let minor:=fun i:Fin (n+1)=>(P.submatrix i.succAbove i.succAbove).det
    let H:=fun i=>rankClock root q (minor i) n
    have pp:P.PosDef:=pdR.submatrix inj
    have jj:0<J:=pp.det_pos
    have dP(i):P i i=1:=norm _
    have ju:J≤1:=detCap P pp dP
    have inc i:J≤minor i:=deleteCost P pp dP i
    have md i:minor i≤1:=detCap _ (pp.submatrix Fin.succAbove_right_injective) (fun i=>dP _)
    have mip i:0<minor i:=jj.trans_le (inc i)
    have pow1:1≤(10000*((root:ℝ)+1)*(q+1))^n:=one_le_pow₀ (by nlinarith only [qh,(Nat.cast_nonneg root:0≤(root:ℝ)),mul_nonneg (Nat.cast_nonneg root:0≤(root:ℝ)) (zero_le_one.trans qh)])
    have ap:0<A:=div_pos (zero_lt_one.trans_le pow1) jj
    have top i:H i≤rankClock root q J n:=Nat.ceil_mono (div_le_div_of_nonneg_left (zero_le_one.trans pow1) jj (inc i))
    have foff i j (h:i≠j):G i j≤0:=off (e i) (e j) (fun eq=>h (inj eq))
    have sep:=marginEnergy (x ∘ e) u un g gp.le (fun i=>margin (e i))
    have pg:=definite G (isHermitian_gram ..) foff g gp sep
    have mcap:=inverseMargin G pg foff g gp sep
    have scale' i:G⁻¹ i i*G i i=P⁻¹ i i:=scaledDiagonal G P (l ∘ e) (fun i=>lp _) (fun i j=>scale _ _) dP i
    have term(i):G⁻¹ i i*(G i i*(H i:ℝ))≤2*A:=by
      rw [←mul_assoc,scale',cofactor]
      change minor i/J*(H i:ℝ)≤2*A
      have pos:0≤(10000*((root:ℝ)+1)*(q+1))^n/minor i:=div_nonneg (zero_le_one.trans pow1) (mip i).le
      have ceil:(H i:ℝ)≤(10000*((root:ℝ)+1)*(q+1))^n/minor i+1:=(Nat.ceil_lt_add_one pos).le
      have cm:(H i:ℝ)*minor i≤(10000*((root:ℝ)+1)*(q+1))^n+minor i:=by
        have l:=mul_le_mul_of_nonneg_right ceil (mip i).le
        rwa [add_mul,div_mul_cancel₀ _ (mip i).ne',one_mul] at l
      dsimp only [A]
      field_simp [jj.ne']
      nlinarith only [cm,md i,pow1,jj,div_pos (mip i) jj]
    have pay:2*(∑i,G⁻¹ i i*(G i i*(H i:ℝ)))≤4*(root:ℝ)*A:=by
      have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>term i)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
      have rank:((n+1:ℕ):ℝ)≤root:=by exact_mod_cast nn
      nlinarith only [s,mul_le_mul_of_nonneg_right rank ap.le,ap]
    have rootp:0<(root:ℝ):=by exact_mod_cast rootPos
    obtain ⟨b,bn,bs,bp'⟩:=priced G pg foff (fun i=>(H i:ℝ)) (4*(root:ℝ)*A) (by positivity) (fun i=>Nat.cast_nonneg _) pay
    have ez:0<energy G⁻¹ (fun _=>1):=by
      have nonzero:(fun _:Fin (n+1)=>(1:ℝ))≠0:=fun h=>by simpa using congrFun h 0
      simpa [energy] using pg.inv.dotProduct_mulVec_pos nonzero
    have ss:g^2/2≤1/(2*energy G⁻¹ (fun _=>1)):=by
      apply (le_div_iff₀ (by positivity)).2
      have z:=(le_div_iff₀ (sq_pos_of_pos gp)).mp mcap
      linarith only [z]
    have app:=layer e inj x q B m (g^2/2) (4*(root:ℝ)*A) b H (rankClock root q J n) (by positivity)
      (by nlinarith only [mul_self_le_mul_self gp.le gu]:g^2/2≤1) (by positivity) bn bs top
      (fun j=>by simpa [G,mulVec,dotProduct,mul_comm] using ss.trans (bp' j).1)
      (fun j=>by simpa [G,mulVec,dotProduct,mul_comm] using (bp' j).2)
      (fun i=>ih (e ∘ i.succAbove) (by omega) (inj.comp Fin.succAbove_right_injective))
    exact app.extend (rankStep root q B m g J n qh bp mp gp temp jj ju)
end
end ObtuseClock

open Matrix
open scoped RealInnerProductSpace
namespace ObtuseClock
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma tightData {n:ℕ}(np:0<n)(x:Fin n→E)(u:E)(un:‖u‖≤1)(g q B m:ℝ)(gp:0<g)(gu:g≤1)
    (margin:∀i,g≤⟪u,x i⟫)(rad:∀i,‖x i‖≤1)(off:∀i j,i≠j→⟪x i,x j⟫≤0)
    (qh:1≤q)(bp:0<B)(mp:0<m)(temp:16*q≤B*m*g^2):
    WeightedReturn.MarkTree x q B m Finset.univ ⌈(10000*((n:ℝ)+1)*(q+1))^n/(g^2*(2-g^2))^(n/2)⌉₊:=by
  let l:=fun i=>‖x i‖
  let z:=fun i=>(l i)⁻¹ • x i
  let R:=gram ℝ z
  have lg i:g≤l i:=(margin i).trans ((real_inner_le_norm u _).trans (mul_le_of_le_one_left (norm_nonneg _) un))
  have lp i:0<l i:=gp.trans_le (lg i)
  have zn i:‖z i‖=1:=by simp [z,l,norm_smul, (lp i).ne']
  have zz i:l i • z i=x i:=by simp [z,smul_smul,(lp i).ne']
  have diag i:R i i=1:=by simp [R,zn]
  have normsep i:g≤⟪u,z i⟫:=by
    simp only [z,real_inner_smul_right]
    rw [←div_eq_inv_mul,le_div_iff₀ (lp i)]
    exact (mul_le_of_le_one_right gp.le (rad i)).trans (margin i)
  have scale i j:⟪x i,x j⟫=l i*R i j*l j:=by
    calc
      _=⟪l i • z i,l j • z j⟫:=by rw [zz,zz]
      _=_:=by simp [R,real_inner_smul_left,real_inner_smul_right];ring
  have offo i j (ne:i≠j):R i j≤0:=by
    change ⟪z i,z j⟫≤0
    simp only [z,real_inner_smul_right,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (lp _).le) (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (lp _).le) (off i j ne))
  have sep:=marginEnergy z u un g gp.le normsep
  have pd:=definite R (isHermitian_gram ..) offo g gp sep
  have det:=sharpDet R pd.isHermitian diag offo g gp gu sep
  have raw:=rankTree n np x R l lp diag scale pd off u un g q B m gp gu margin qh bp mp temp n id le_rfl Function.injective_id
  have tree':WeightedReturn.MarkTree x q B m Finset.univ (rankClock n q R.det n):=by simpa [face] using raw
  apply tree'.extend
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (mul_pos (sq_pos_of_pos gp) (by nlinarith only [mul_self_le_mul_self gp.le gu])) _) det
end
end ObtuseClock

end LongTails.Proofs.SeparableLogisticMarked
