import LongTails.Proofs.SeparableLogisticSparseCycle.Geometry
import LongTails.Proofs.SeparableLogisticAlternatingStart.Geometry

namespace LongTails.Proofs.SeparableLogisticSeededStart

lemma grid {s m r : ℝ} (sp:256 ≤ s)(m1:1 ≤ m)(room:1024*r ≤ m*s):
    let q:=⌊s/32⌋₊
    let M:=m*(2*q+1)
    m*s/32 ≤ M ∧ M ≤ m*s/8 ∧ 0 < M ∧ r/M ≤ 1/32 ∧ 8 ≤ M := by
  intro q M
  have q1:=Nat.lt_floor_add_one (s/32)
  have q2:=Nat.floor_le (show 0 ≤ s/32 by linarith only [sp])
  change s/32 < (q:ℝ)+1 at q1
  change (q:ℝ) ≤ s/32 at q2
  have mp:0 < m:=by linarith only [m1]
  have a:m*s/32 ≤ M:=by dsimp only [M];nlinarith only [mul_le_mul_of_nonneg_left (show s/32 ≤ 2*(q:ℝ)+1 by linarith only [q1,sp]) mp.le]
  have b:M ≤ m*s/8:=by dsimp only [M];nlinarith only [mul_le_mul_of_nonneg_left (show 2*(q:ℝ)+1 ≤ s/8 by linarith only [q2,sp]) mp.le]
  have big:8 ≤ M:=by nlinarith only [a,sp,mul_le_mul_of_nonneg_right m1 (show 0 ≤ s by linarith only [sp])]
  have MX:0 < M:=by linarith only [big]
  exact ⟨a,b,MX,(div_le_iff₀ MX).2 (by nlinarith only [room,a]),big⟩

lemma guards {σ m r M v2 o residual : ℝ} (sp:256 ≤ σ)(m1:1 ≤ m)
    (ml:m*σ/32 ≤ M)(mu:M ≤ m*σ/8)(rm:r/M ≤ 1/32)(mb:8 ≤ M)
    (v0:0 ≤ v2)(vu:v2 ≤ r/(2*M^2))(op:0 ≤ o)(ou:o ≤ r/M)
    (low:-(1/(64*M)) ≤ residual)(high:residual ≤ 0):
    let b2:=(1+o)^2/σ
    let t:=(1+o)/σ
    let G:=v2+b2
    let finish:=residual+M*b2+m*t/2
    let f:=2*(finish-m*G/2)/m
    1/σ ≤ G ∧ G ≤ 2/σ ∧ 0 ≤ t ∧ 0 ≤ f ∧ f ≤ 1/3 ∧ m/64 ≤ m*f/2 ∧
      t+f ≤ 1 ∧ b2+v2+f ≤ 1 ∧ m*f/2=finish-m*G/2 := by
  intro b2 t G finish f
  have mp:0 < m:=by linarith only [m1]
  have ss:0 < σ:=by linarith only [sp]
  have mpos:0 < M:=by linarith only [mb]
  have rM:r ≤ M/32:=by linarith only [(div_le_iff₀ mpos).1 rm]
  have o1:o ≤ 1/32:=ou.trans rm
  have bg:1 ≤ (1+o)^2:=by nlinarith only [op,sq_nonneg o]
  have bs:(1+o)^2 ≤ 9/8:=by nlinarith only [pow_le_pow_left₀ (show 0 ≤ 1+o by linarith only [op]) (show 1+o ≤ 33/32 by linarith only [o1]) 2]
  have B1:1/σ ≤ b2:=div_le_div_of_nonneg_right bg ss.le
  have B2:b2 ≤ (9/8)/σ:=div_le_div_of_nonneg_right bs ss.le
  have zp:0 ≤ t:=by dsimp only [t];positivity
  have tu:t ≤ 2/σ:=by apply div_le_div_of_nonneg_right _ ss.le;linarith only [o1]
  have aux:v2 ≤ 1/(64*M):=by
    apply vu.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right rM mpos.le]
  have vσ:v2 ≤ (1/2)/σ:=by
    apply aux.trans
    rw [div_le_div_iff₀ (by positivity) ss]
    nlinarith only [ml,mul_le_mul_of_nonneg_right m1 ss.le]
  have G1:1/σ ≤ G:=by dsimp only [G];linarith only [B1,v0]
  have G2:G ≤ 2/σ:=by
    dsimp only [G];have id:(1/2:ℝ)/σ+(9/8:ℝ)/σ=(13/8:ℝ)/σ:=by ring
    have sum:=(add_le_add vσ B2);rw [id] at sum
    exact sum.trans (div_le_div_of_nonneg_right (by norm_num) ss.le)
  have tb:2/σ ≤ 1/128:=(div_le_iff₀ ss).mpr (by linarith only [sp])
  have invM:1/(64*M) ≤ 1/512:=(div_le_iff₀ (by positivity)).2 (by linarith only [mb])
  have product:m/32 ≤ M*(1/σ):=by
    rw [mul_one_div,le_div_iff₀ ss];linarith only [ml]
  have product':M*((9/8)/σ) ≤ 9*m/64:=by
    rw [←mul_div_assoc,div_le_iff₀ ss];nlinarith only [mu]
  have lower:m/64  ≤  finish-m*G/2 := by
    dsimp only [finish]
    nlinarith only [product,mul_le_mul_of_nonneg_left B1 mpos.le,low,invM,
      mul_nonneg mp.le zp,mul_le_mul_of_nonneg_left (G2.trans tb) mp.le,m1]
  have upper:finish-m*G/2  ≤  m/6 := by
    have gp:0 ≤ G:= (one_div_nonneg.mpr ss.le).trans G1
    dsimp only [finish]
    nlinarith only [high,mul_le_mul_of_nonneg_left B2 mpos.le,product',
      mul_le_mul_of_nonneg_left (tu.trans tb) mp.le,mul_nonneg mp.le gp,mp.le]
  have eq:m*f/2=finish-m*G/2:=by dsimp only [f];field_simp
  have f0:0 ≤ f:=by dsimp only [f];apply div_nonneg _ mp.le;linarith only [lower,mp.le]
  have f3:f ≤ 1/3:=by dsimp only [f];apply (div_le_iff₀ mp).2;linarith only [upper]
  refine ⟨G1,G2,zp,f0,f3,(by rw [eq];exact lower),?_,?_,eq⟩
  · linarith only [tu.trans tb,f3]
  · dsimp only [G] at G2;linarith only [G2.trans tb,f3]

end LongTails.Proofs.SeparableLogisticSeededStart

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiring
namespace LongTails.Proofs.SeparableLogisticSeededStart
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Kit (x:I→E) (θ:I→ℝ) (c σ s m M:ℝ) where
  y : Bool → E
  seed : E
  V : E
  G : ℝ
  f : ℝ
  t : ℝ
  A : ℝ
  cross : ∀i b,⟪y b,x i⟫=(θ i-s/2)/M
  clean : ∀i,⟪seed,x i⟫=0
  twins : ∀b d,⟪y b,y d⟫=if b=d then G+f else G-f
  seedCross : ∀b,⟪y b,seed⟫=if b then t-f else t+f
  unit : ‖seed‖=1
  bounded : ∀b,‖y b‖ ≤ 1
  target : ∀i,⟪V,x i⟫=1
  helper : ∀b,⟪V,y b⟫=1
  seedRead : ⟪V,seed⟫=1
  price : ‖V‖^2=c
  cone : ∃d:I→ℝ,∃q:ℝ,(∀i,0 ≤ d i) ∧ 0 ≤ q ∧ V=(∑i,d i • x i)+q • y true+q • y false
  Gmin : 1/σ ≤ G
  ta : 0 ≤ t
  fc : f ≤ 1/3
  first : -(1/128) ≤ A
  init : A=(∑i,(θ i-s/2)/M)/2+m*t/2
  gain : m/64 ≤ m*f/2
  exit : A+M*G=m*f/2+m*G/2


variable [Nonempty I] in
lemma hardwareOfGram (x:I→E) (e F h:E) (θ:I→ℝ) {s m M c:ℝ} (m1:1 ≤ m)
    (rr:1 ≤ (Fintype.card I:ℝ))(sl:9/10 ≤ s)(su:s ≤ 1)(off:∀i j,j≠i → ⟪x i,x j⟫ ≤ 0)(sum:∀i,∑j,⟪x i,x j⟫=s)
    (ee:‖e‖=1)(FF:‖F‖=1)(hh:‖h‖=1)(ef:⟪e,F⟫=0)(eh:⟪e,h⟫=0)(fh:⟪F,h⟫=0)
    (ex:∀i,⟪e,x i⟫=0)(fx:∀i,⟪F,x i⟫=0)(hx:∀i,⟪h,x i⟫=0)
    (z0:∀i,0 ≤ θ i)(zs:(∑i,θ i) ≤ 1/64)
    (σ:ℝ) (σeq:σ=c-(Fintype.card I:ℝ)/s)(sp:256 ≤ σ)
    (ml:m*σ/32 ≤ M)(mu:M ≤ m*σ/8)(rm:(Fintype.card I:ℝ)/M ≤ 1/32)(mb:8 ≤ M):
    Nonempty (Kit x θ c σ s m M) := by
  let r:ℝ:=Fintype.card I
  have mp:0 < M:=by linarith only [mb]
  have spos:0 < s:=by linarith only [sl]
  have σp:0 < σ:=by linarith only [sp]
  have rn:0 < Fintype.card I:=by exact_mod_cast (show 0 < (Fintype.card I:ℝ) by linarith only [rr])
  have lo(i):θ i ≤ s/2:=by
    have h:=Finset.single_le_sum (s:=Finset.univ) (fun j _=>z0 j) (Finset.mem_univ i)
    linarith only [h,zs,sl]
  have col(i):∑j,⟪x j,x i⟫=s:=by simp_rw [real_inner_comm (x i)];exact sum i
  obtain ⟨d,dn,db,cross,small⟩:=LongTails.Proofs.SeparableLogisticSparseCycle.chart x (fun i j=>⟪x i,x j⟫) θ spos su mp (fun _ _=>rfl) sum off z0 lo
  let v:=∑i,d i • x i
  let u:=s⁻¹ • ∑i,x i
  let R:=Real.sqrt σ
  let o:=-⟪u,v⟫
  let b:=(1+o)/R
  let res:=∑i,d i*θ i
  let t:=(1+o)/σ
  let G:=‖v‖^2+b^2
  let H:=res+M*b^2+m*t/2
  let f:=2*(H-m*G/2)/m
  let k:=Real.sqrt f
  let z:=Real.sqrt (1-1/σ-f)
  let P:=v+b • e
  let Y:=fun side:Bool=>P+(if side then k else -k) • F
  let Z:=R⁻¹ • e+(-k) • F+z • h
  let V:=u+R • e
  let A:=(∑i,(θ i-s/2)/M)/2+m*t/2
  obtain ⟨us,_⟩:=LongTails.Proofs.SeparableLogisticSparseCycle.coreSeparator x spos col
  have uv:⟪u,v⟫=∑i,d i:=by dsimp only [v];simp only [inner_sum,real_inner_smul_right,us,mul_one,u]
  have o0:0 ≤ o:=by dsimp only [o];rw [uv];exact neg_nonneg.mpr (Finset.sum_nonpos fun i _=>dn i)
  have os:o ≤ r/M:=by
    dsimp only [o];rw [uv,←Finset.sum_neg_distrib]
    have q:= Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(neg_le_abs (d i)).trans (db i))
    simpa [r,div_eq_mul_inv] using q
  have res0:res ≤ 0:=Finset.sum_nonpos fun i _=>mul_nonpos_of_nonpos_of_nonneg (dn i) (z0 i)
  have reslo:-(1/(64*M)) ≤ res:=by
    have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_right (abs_le.mp (db i)).1 (z0 i))
    rw [←Finset.mul_sum] at q
    dsimp only [res]
    have hq:=mul_le_mul_of_nonneg_left zs (one_div_nonneg.mpr mp.le)
    rw [show 1/(64*M)=(1/M)*(1/64) by ring];linarith only [q,hq]
  have b2:b^2=(1+o)^2/σ:=by dsimp only [b,R];rw [div_pow,Real.sq_sqrt σp.le]
  have σR:R^2=σ:=Real.sq_sqrt σp.le
  have Rp:0 < R:=Real.sqrt_pos.mpr σp
  have tB:b*R⁻¹=t:=by dsimp only [b,t];rw [←σR];field_simp
  have aux:=guards sp m1 ml mu rm mb (sq_nonneg ‖v‖) small o0 os reslo res0
  dsimp only at aux
  rw [←b2] at aux
  change 1/σ ≤ G ∧ G ≤ 2/σ ∧ 0 ≤ t ∧ 0 ≤ f ∧ f ≤ 1/3 ∧ m/64 ≤ m*f/2 ∧ t+f ≤ 1 ∧ b^2+‖v‖^2+f ≤ 1 ∧ m*f/2=H-m*G/2 at aux
  obtain ⟨Glo,_,tp,fp,fc,gain,_,rad,feq⟩:=aux
  have k2:k^2=f:=Real.sq_sqrt fp
  have zpos:0 ≤ 1-1/σ-f:=by
    have inv:1/σ ≤ 1/2:=(div_le_iff₀ σp).2 (by linarith only [sp])
    linarith only [inv,fc]
  have z2:z^2=1-1/σ-f:=Real.sq_sqrt zpos
  have inv2:(R⁻¹)^2=1/σ:=by rw [inv_pow,σR,one_div]
  have proj (i) : ⟪v,x i⟫=(θ i-s/2)/M:=cross i
  have perp (w:E) (per:∀i,⟪w,x i⟫=0) : ⟪w,v⟫=0 ∧ ⟪w,u⟫=0 := by
    dsimp only [v,u];simp [inner_sum,real_inner_smul_right,per]
  have ev:=(perp e ex).1;have ve:=(real_inner_comm e v).trans ev
  have fv:=(perp F fx).1;have vf:=(real_inner_comm F v).trans fv
  have hv:=(perp h hx).1;have vh:=(real_inner_comm h v).trans hv
  have ue:=(real_inner_comm e u).trans (perp e ex).2
  have uf:=(real_inner_comm F u).trans (perp F fx).2
  have uh:=(real_inner_comm h u).trans (perp h hx).2
  have Fe:=(real_inner_comm e F).trans ef;have he:=(real_inner_comm e h).trans eh
  have hF:=(real_inner_comm F h).trans fh
  obtain ⟨_,ux,uy,un,cone⟩:=LongTails.Proofs.SeparableLogisticSparseCycle.dual x e F spos col d dn ee ef ex fx k (show 0 < c-(Fintype.card I:ℝ)/s by rwa [←σeq])
  have exactV:V=u+Real.sqrt (c-(Fintype.card I:ℝ)/s) • e:=by dsimp only [V,R];rw [σeq]
  have yEq(side:Bool):Y side=(v+((1-⟪u,v⟫)/Real.sqrt (c-(Fintype.card I:ℝ)/s)) • e)+(if side then k else -k) • F:=by dsimp only [Y,b,P,R,o];rw [σeq];simp [sub_eq_add_neg]
  have gramY(i j:Bool):⟪Y i,Y j⟫=if i=j then G+f else G-f:=by
    cases i  <;> cases j  <;> dsimp only [Y,P,G]  <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,inner_add_left,inner_add_right,
        real_inner_smul_left,real_inner_smul_right,ve,ev,vf,fv,Fe,ef,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,FF,ee,one_pow,sq_abs,neg_sq]
       <;> nlinarith only [k2]
  have meanScore: (∑i,(θ i-s/2)/M)/2+M*‖v‖^2=res:=by
    have pv:⟪v,v⟫=∑i,d i*((θ i-s/2)/M):=by
      conv_lhs => rhs;change ∑i,d i • x i
      rw [inner_sum];simp only [real_inner_smul_right,proj]
    have sumd:∑i,d i*((θ i-s/2)/M)=((∑i,d i*θ i)-(s/2)*∑i,d i)/M:=by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl;intro i _;ring
    have sumw:∑i,(θ i-s/2)/M=s*∑i,d i:=by
      have id : ∑i,⟪v,x i⟫=s*∑i,d i:=by
        dsimp only [v];simp only [sum_inner,real_inner_smul_left];rw [Finset.sum_comm]
        rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _
        rw [←Finset.mul_sum,mul_comm];congr 1
        exact sum j
      simpa only [proj] using id
    rw [sumd,real_inner_self_eq_norm_sq] at pv
    rw [sumw];dsimp only [res]
    have v':=(eq_div_iff mp.ne').mp pv;linarith only [v']
  have warmA:-(1/128) ≤ A:=by
    have lo:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>div_le_div_of_nonneg_right (show -(1/2) ≤ θ i-s/2 by linarith only [z0 i,su]) mp.le)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at lo
    rw [show (Fintype.card I:ℝ)*(-(1/2)/M)=-((Fintype.card I:ℝ)/M)/2 by ring] at lo
    dsimp only [A]; linarith only [lo,rm,mul_nonneg (by linarith only [m1]:0 ≤ m) tp]
  refine ⟨⟨Y,Z,V,G,f,t,A,?_,?_,gramY,?_,?_,?_,?_,?_,?_,?_,?_,Glo,tp,fc,warmA,rfl,gain,?_⟩⟩
  · intro i side;cases side <;> dsimp only [Y,P] <;> simp [inner_add_left,real_inner_smul_left,ex,fx,proj]
  · intro i;dsimp only [Z];simp [inner_add_left,real_inner_smul_left,ex,fx,hx]
  · intro side;cases side  <;> dsimp only [Y,P,Z]  <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,inner_add_left,inner_add_right,real_inner_smul_left,
        real_inner_smul_right,ve,vf,vh,ef,eh,fh,Fe,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,ee,FF,one_pow,sq_abs,neg_sq]
       <;> nlinarith only [tB,k2]
  · have zz:⟪Z,Z⟫=1:=by
      dsimp only [Z];simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        eh,fh,he,hF,ef,Fe,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,ee,hh,FF,one_pow,sq_abs,neg_sq];nlinarith only [inv2,k2,z2]
    rw [real_inner_self_eq_norm_sq] at zz;nlinarith only [zz,norm_nonneg Z,sq_nonneg (‖Z‖-1)]
  · intro side;have q:=gramY side side;rw [ite_eq_left rfl,real_inner_self_eq_norm_sq] at q
    dsimp only [G] at q;nlinarith only [q,rad,sq_nonneg (‖Y side‖-1)]
  · intro i;rw [exactV];exact ux i
  · intro side;rw [exactV,yEq];exact uy side
  · dsimp only [V,Z];simp only [inner_add_left,inner_add_right,real_inner_smul_left,
       real_inner_smul_right,ue,uf,uh,ef,eh,real_inner_self_eq_norm_sq,ee,one_pow];field_simp [Rp.ne'];ring
  · rw [exactV];exact un
  · rw [exactV,yEq,yEq];exact cone
  · dsimp only [H,A,G] at feq ⊢;linarith only [feq,meanScore]


lemma hardware (x:I→E) (e F h:E) (θ:I→ℝ) {a s m M c:ℝ} (m1:1 ≤ m)
    (rr:1 ≤ (Fintype.card I:ℝ))(sl:9/10 ≤ s)(su:s ≤ 1)(ap:0 ≤ a)(ss:s=1-((Fintype.card I:ℝ)-1)*a)
    (gram:∀i j,⟪x i,x j⟫=column a i j)
    (ee:‖e‖=1)(FF:‖F‖=1)(hh:‖h‖=1)(ef:⟪e,F⟫=0)(eh:⟪e,h⟫=0)(fh:⟪F,h⟫=0)
    (ex:∀i,⟪e,x i⟫=0)(fx:∀i,⟪F,x i⟫=0)(hx:∀i,⟪h,x i⟫=0)
    (z0:∀i,0 ≤ θ i)(zs:(∑i,θ i) ≤ 1/64)
    (σ:ℝ) (σeq:σ=c-(Fintype.card I:ℝ)/s)(sp:256 ≤ σ)
    (ml:m*σ/32 ≤ M)(mu:M ≤ m*σ/8)(rm:(Fintype.card I:ℝ)/M ≤ 1/32)(mb:8 ≤ M):
    Nonempty (Kit x θ c σ s m M) := by
  have rn:0 < Fintype.card I:=by exact_mod_cast (show 0 < (Fintype.card I:ℝ) by linarith only [rr])
  let : Nonempty I:=Fintype.card_pos_iff.mp rn
  have symm(i j:I):column a i j=column a j i:=by simp [column,eq_comm]
  apply hardwareOfGram x e F h θ m1 rr sl su _ _ ee FF hh ef eh fh ex fx hx z0 zs σ σeq sp ml mu rm mb
  · intro i j ne;rw [gram];simp [column,ne,ap]
  · intro i
    have id:=LongTails.Proofs.SeparableLogisticHelper.gram_sum a (fun _:I=>(1:ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at id
    simp_rw [gram,symm i];rw [id,ss];ring

end LongTails.Proofs.SeparableLogisticSeededStart
