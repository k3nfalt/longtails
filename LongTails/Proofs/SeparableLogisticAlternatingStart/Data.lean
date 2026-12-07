import LongTails.Proofs.SeparableLogisticAlternatingStart.Geometry
import LongTails.Proofs.SeparableLogisticAlternatingStart.Launch
import LongTails.Proofs.SeparableLogisticInstances

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticFiring
namespace LongTails.Proofs.SeparableLogisticAlternatingStart
variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype I] [DecidableEq I] in
private lemma oriented (p f : E) (q u v : ℝ) (pp : ⟪p,p⟫=q) (fn : ‖f‖=1) (pf : ⟪p,f⟫=0) :
    ⟪p+u • f,p+v • f⟫=q+u*v := by
  have fp : ⟪f,p⟫=0 := (real_inner_comm p f).trans pf
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,pp,pf,fp,real_inner_self_eq_norm_sq,fn,one_pow]
  ring

set_option maxHeartbeats 650000 in
lemma hardware (l : ℕ) (ll : 4≤l) (k n : ℕ) (hk : k=14*l) (hn : n=Fintype.card I+k)
    (r2 : 2≤Fintype.card I) (ru : (Fintype.card I:ℝ)≤4*(l:ℝ)^2)
    (x : I → E) (e f : E) {a s : ℝ} (ha : 0≤a)
    (ss : s=1-((Fintype.card I:ℝ)-1)*a) (level : s=1-1/(100*(Fintype.card I:ℝ)))
    (gram : ∀j i,⟪x j,x i⟫=column a j i) (ee : ‖e‖=1) (fn : ‖f‖=1) (ef : ⟪e,f⟫=0)
    (ex : ∀i,⟪e,x i⟫=0) (fx : ∀i,⟪f,x i⟫=0)
    (z : I → ℝ) (z0 : ∀i,0≤z i) (zs : (∑i,z i)≤1/64) :
    let M := 2*(l:ℝ)*(k:ℝ)-1
    let A := ((∑ i,z i)-(Fintype.card I:ℝ)*s/2)/(2*M)
    ∃(y w U:E) (h F :ℝ),
      (∀i,⟪y,x i⟫=(z i-s/2)/M) ∧ (∀i,⟪w,x i⟫=(z i-s/2)/M) ∧
      ⟪y,y⟫=h+F ∧ ⟪w,w⟫=h+F ∧ ⟪y,w⟫=h-F ∧
      99/100≤h*k ∧ h*k≤7/5 ∧ -(1/8)≤A ∧ A≤0 ∧ F=fast l h A M ∧ h+F≤1 ∧
      (∀i,⟪U,x i⟫=1) ∧ ⟪U,y⟫=1 ∧ ⟪U,w⟫=1 ∧ ‖U‖^2=n ∧
      ∃c:I→ℝ, ∃ q:ℝ, (∀i,0≤c i) ∧ 0≤q ∧ U=(∑i,c i • x i)+q • y+q • w := by
  intro M A
  let r : ℝ := Fintype.card I
  have rp : 2≤r := by dsimp [r];exact_mod_cast r2
  have lpos : (4:ℝ)≤l := by exact_mod_cast ll
  have kk : (k:ℝ)=14*(l:ℝ) := by exact_mod_cast hk
  have nn : (n:ℝ)=r+k := by dsimp [r];exact_mod_cast hn
  have pos : 0<M := by dsimp [M];rw [kk];nlinarith [mul_le_mul_of_nonneg_right lpos (show 0≤(l:ℝ) by positivity)]
  have sp : 9/10 ≤ s := by
    have v : 1/(100*r)≤1/10 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have su : s≤1 := by rw [level];exact sub_le_self _ (by positivity)
  obtain ⟨d,dn,_,cross,vb⟩ := coreChart x z (by omega) ha ss sp su pos z0 zs gram
  let v:=∑i,d i • x i
  let u:=s⁻¹ • ∑ i,x i
  let R:=Real.sqrt ((n:ℝ)-r/s)
  let b:=(1-⟪u,v⟫)/R
  let P:=v+b • e
  let h:=‖v‖^2+b^2
  let F:=fast l h A M
  let D:=Real.sqrt F
  have sum : ⟪u,v⟫=((∑i,z i)/s-r/2)/M := by
    dsimp only [u]
    rw [real_inner_smul_left,sum_inner]
    have dx (i) : ⟪x i,v⟫=(z i-s/2)/M := (real_inner_comm v _).trans (cross i)
    simp_rw [dx,←Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    dsimp only [r]
    field_simp
  have sr : 0<(n:ℝ)-r/s := by
    have sp0 : 0<s := by linarith
    have ex' : r*(1-s)=1/100 := by rw [level];dsimp only [r];field_simp;ring
    have extra : r/s<r+1 := by rw [div_lt_iff₀ sp0];nlinarith
    rw [nn];linarith
  have b2 : b^2=(1+(r/2-(∑i,z i)/s)/M)^2/((n:ℝ)-r/s) := by
    dsimp only [b,R];rw [div_pow,Real.sq_sqrt sr.le,sum]
    ring
  obtain ⟨_,_,lo,hi,al,au⟩ := price lpos kk (M:=M) rfl rp ru nn level (Finset.sum_nonneg fun i _ => z0 i) zs
    (a:=A) rfl (sq_nonneg ‖v‖) vb (show h=_ by dsimp only [h];rw [b2])
  obtain ⟨fl,_,rad⟩ := size lpos kk (M:=M) rfl lo hi al au
  have fpos : 0≤F := by dsimp only [F];linarith only [fl,lo]
  obtain ⟨_,ux,uy,un,co⟩ := dual x e f ss (by linarith) gram d dn ee ef ex fx D sr
  let Y:=P+D • f
  let W:=P+(-D) • f
  let U:=u+R • e
  have ev : ⟪e,v⟫=0 := by dsimp only [v];simp [inner_sum,real_inner_smul_right,ex]
  have ve : ⟪v,e⟫=0 := (real_inner_comm e v).trans ev
  have vf : ⟪v,f⟫=0 := by dsimp only [v];simp [sum_inner,real_inner_smul_left,fun i=>(real_inner_comm f (x i)).trans (fx i)]
  have pf : ⟪P,f⟫=0 := by dsimp only [P]; rw [inner_add_left,vf,real_inner_smul_left,ef];ring
  have pp : ⟪P,P⟫=h := by
    have eq := oriented v e (‖v‖^2) b b (real_inner_self_eq_norm_sq v) ee ve
    dsimp only [P,h]
    nlinarith only [eq]
  have d2 : D^2=F := Real.sq_sqrt fpos
  have xy (i) (b':ℝ) : ⟪P+b' • f,x i⟫=(z i-s/2)/M := by
    dsimp only [P]
    rw [inner_add_left,inner_add_left,real_inner_smul_left,ex,real_inner_smul_left,fx,cross]
    ring
  have dot (u' v':ℝ) : ⟪P+u' • f,P+v' • f⟫=h+u'*v' := oriented P f h u' v' pp fn pf
  refine ⟨Y,W,U,h,F,fun i=>xy i D,fun i=>xy i (-D),?_,?_,?_,lo,hi,al,au,rfl,rad,ux,uy true,uy false,un,co⟩
  · dsimp only [Y];rw [dot];nlinarith only [d2]
  · dsimp only [W];rw [dot];nlinarith only [d2]
  · dsimp only [W,Y];rw [dot];nlinarith only [d2]

end LongTails.Proofs.SeparableLogisticAlternatingStart

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticInstances
namespace LongTails.Proofs.SeparableLogisticAlternatingStart

lemma labels {n r l : ℕ} (full : n=r+14*l) (ll : 4 ≤ l) :
    ∃ tag : Fin n → Fin r ⊕ Bool, Function.Surjective tag ∧
    ∀ φ : Fin r ⊕ Bool → ℝ, (∑j,φ (tag j)) =
      (∑i,φ (.inl i))+(7*(l:ℝ)-1)*φ (.inr true)+(7*(l:ℝ)+1)*φ (.inr false) := by
  let eqv : (Fin r ⊕ (Fin (7*l-1) ⊕ Fin (7*l+1))) ≃ Fin n := Fintype.equivOfCardEq (by simp; omega)
  let id : (Fin r ⊕ (Fin (7*l-1) ⊕ Fin (7*l+1))) → Fin r ⊕ Bool :=
    Sum.elim Sum.inl (Sum.elim (fun _=>Sum.inr true) (fun _=>Sum.inr false))
  refine ⟨id ∘ eqv.symm,?_,?_⟩
  · intro j
    cases j with
    | inl i => exact ⟨eqv (.inl i),by simp [id]⟩
    | inr b =>
      cases b
      · exact ⟨eqv (.inr (.inr ⟨0,by omega⟩)),by simp [id]⟩
      · exact ⟨eqv (.inr (.inl ⟨0,by omega⟩)),by simp [id]⟩
  · intro φ
    rw [←eqv.sum_comp (fun j=>φ ((id ∘ eqv.symm) j))]
    simp [id,Fintype.sum_sum_type,Nat.cast_sub (by omega : 1≤7*l)]
    ring

lemma instanceData {p:Params} {I : Type*} [Fintype I] (tag : Fin p.n → I ⊕ Bool)
    (onto : Function.Surjective tag) (x:I→Point p) (y w U:Point p)
    (rpos : Nonempty I) (rp : 0<p.R) (gp : 0<p.γ) (price : ‖U‖=p.R/p.γ)
    (same : ∀i,⟪U,x i⟫=1) (sepY : ⟪U,y⟫=1) (sepW : ⟪U,w⟫=1)
    (size : ∀i,‖x i‖=1) (yu : ‖y‖≤1) (wu : ‖w‖≤1)
    (c:I→ℝ) (q:ℝ) (cn : ∀i,0≤c i) (qn : 0≤q)
    (dual : U=(∑i,c i • x i)+q • y+q • w) :
    let X : I ⊕ Bool → Point p := Sum.elim x (fun b=> if b then y else w)
    ∃ D : Instance p, ∀i,signed D.val i=p.R • X (tag i) := by
  classical
  intro X
  let Z:=fun j => X (tag j)
  let D : Data p := ⟨fun i => p.R • Z i, fun _=>true⟩
  have real (i) : signed D i=p.R • Z i := by simp [D,signed]
  let g:=p.γ/p.R
  have gpos : 0<g := div_pos gp rp
  have gpR : p.R*g=p.γ := by dsimp [g];field_simp
  have ng : ‖U‖*g=1 := by rw [price];dsimp [g];field_simp
  have vals (i) : ⟪U,X i⟫=1 := by
    cases i with
    | inl i => exact same i
    | inr b => cases b;exact sepW;exact sepY
  have siz (i) : ‖X i‖≤1 := by
    cases i with
    | inl i => exact (size i).le
    | inr b => cases b;exact wu;exact yu
  have rad : radius D=p.R := by
    obtain ⟨i⟩ := rpos
    obtain ⟨j,jm⟩ := onto (.inl i)
    refine radius_of_witness D (fun j=>?_) j ?_
    · change ‖p.R • Z j‖≤p.R
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos rp]
      exact mul_le_of_le_one_right rp.le (siz _)
    · change p.R ≤ ‖p.R • X (tag j)‖
      rw [jm,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
      change _≤p.R*‖x i‖
      rw [size i,mul_one]
  let t : I ⊕ Bool → ℝ := Sum.elim c (fun _=>q)
  let ind (j : I ⊕ Bool) := (onto j).choose
  have code (j) : tag (ind j)=j := (onto j).choose_spec
  have tn (j) : 0≤t j := by cases j with | inl i => exact cn i | inr b => exact qn
  have sum : ∑j,t j • X j=U := by
    rw [Fintype.sum_sum_type,Fintype.sum_bool]
    dsimp [t,X];rw [dual];abel
  have sumT : (∑j,t j)=‖U‖^2 := by
    have h:=congrArg (fun w:Point p=>⟪U,w⟫) sum
    simpa only [inner_sum,real_inner_smul_right,vals,mul_one,real_inner_self_eq_norm_sq] using h
  have marg : margin D=p.γ := by
    refine margin_of_barycenter D (g • U) ind (fun j=>g^2*t j) gp.le ?_ ?_ (fun j=>mul_nonneg (sq_nonneg _) (tn j)) ?_ ?_
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos gpos,mul_comm,ng]
    · intro j
      rw [real,real_inner_smul_left,real_inner_smul_right]
      change p.γ≤g*(p.R*⟪U,X (tag j)⟫)
      rw [vals,mul_one,mul_comm,gpR]
    · rw [← Finset.mul_sum,sumT,←mul_pow,mul_comm g,ng,one_pow]
    · simp_rw [real,Z,code,smul_smul]
      calc
        (∑ j,((g^2*t j)*p.R) • X j) = (p.R*g^2) • ∑ j,t j • X j := by
          rw [Finset.smul_sum];simp_rw [smul_smul];apply Finset.sum_congr rfl;intro j _;congr 1;ring
        _=p.γ • g • U := by rw [sum,smul_smul,←gpR];congr 1;ring
      rw [smul_smul]
  exact ⟨⟨D,marg,rad⟩,real⟩

end LongTails.Proofs.SeparableLogisticAlternatingStart

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
namespace LongTails.Proofs.SeparableLogisticAlternatingStart

structure LaunchData (p:Params) (l r:ℕ) (s a:ℝ) (z:Fin r→ℝ) where
  data : Instance p
  X : Fin r ⊕ Bool → Point p
  tag : Fin p.n → Fin r ⊕ Bool
  onto : Function.Surjective tag
  count : ∀φ : Fin r ⊕ Bool → ℝ, (∑j,φ (tag j))=
      (∑i,φ (.inl i))+(7*(l:ℝ)-1)*φ (.inr true)+(7*(l:ℝ)+1)*φ (.inr false)
  actual : ∀i,signed data.val i=p.R • X (tag i)
  bound : ∀i,‖X i‖≤1
  gram : ∀i j,⟪X (.inl i),X (.inl j)⟫=column a i j
  h : ℝ
  f : ℝ
  cross : ∀b i,⟪X (.inr b),X (.inl i)⟫=(z i-s/2)/(2*(l:ℝ)*(14*l)-1)
  gg : ∀b,⟪X (.inr b),X (.inr b)⟫=h+f
  off : ⟪X (.inr true),X (.inr false)⟫=h-f
  hlo : 99/100≤h*(14*l)
  hhi : h*(14*l)≤7/5
  pars :
    let M:=2*(l:ℝ)*(14*l)-1
    let A:=((∑i,z i)-(r:ℝ)*s/2)/(2*M)
    (-(1/8)≤ A ∧ A≤0 ∧ f=fast l h A M)

set_option maxHeartbeats 500000 in
lemma dataset {p:Params} {l r:ℕ} (ll:4≤l) (rr:2≤r) (size:(r:ℝ)≤4*(l:ℝ)^2)
    (N:(p.n:ℕ)=r+14*l) (rp:0<p.R) (gp:0<p.γ) (price:(p.R/p.γ)^2=(p.n:ℝ))
    {a s:ℝ} (ha:0≤a) (ss:s=1-((r:ℝ)-1)*a) (level:s=1-1/(100*(r:ℝ)))
    (z:Fin r→ℝ) (zn:∀i,0≤z i) (zs:(∑i,z i)≤1/64) : Nonempty (LaunchData p l r s a z) := by
  have r2 : (2:ℝ)≤r := by exact_mod_cast rr
  have sl : 0≤ s := by rw [level,sub_nonneg,div_le_one (by positivity : (0:ℝ)<100*r)];linarith
  obtain ⟨x,e,f,_,gram,ee,ff,ef,_,_,_,_,ex,fx⟩:=frame (n:=p.n) (r:=r) (by omega) (by omega) ha ss sl
  obtain ⟨y,w,U,h,F,hy,hw,yy,ww,yw,lo,hi,al,au,fa,cap,ux,uy,uw,un,c,q,cn,qn,rep⟩:=
    hardware l ll (14*l) p.n rfl (by simpa using N) (by simpa using rr) (by simpa using size)
      x e f ha (by simpa using ss) (by simpa using level) gram ee ff ef ex fx z zn zs
  obtain ⟨tag,onto,count⟩:=labels N ll
  have xn (i) : ‖x i‖=1 := by
    have hh:=gram i i
    simp only [real_inner_self_eq_norm_sq,column,ite_true] at hh
    nlinarith [norm_nonneg (x i)]
  have yn : ‖y‖≤1 := by rw [real_inner_self_eq_norm_sq] at yy;nlinarith [norm_nonneg y]
  have wn : ‖w‖≤1 := by rw [real_inner_self_eq_norm_sq] at ww;nlinarith [norm_nonneg w]
  have pn : ‖U‖=p.R/p.γ := by
    have np : 0≤p.R/p.γ := div_nonneg rp.le gp.le
    nlinarith [norm_nonneg U]
  obtain ⟨D,realize⟩:=instanceData tag onto x y w U ⟨⟨0,by omega⟩⟩ rp gp pn ux uy uw xn yn wn c q cn qn rep
  let X : Fin r⊕Bool→Point p := Sum.elim x (fun b=>if b then y else w)
  refine ⟨⟨D,X,tag,onto,count,realize,?_,gram,h,F,?_,?_,yw,?_,?_,?_⟩⟩
  · intro i
    cases i with
    | inl j => exact (xn j).le
    | inr b => cases b;exact wn;exact yn
  · intro b i
    cases b
    · simpa [X] using hw i
    · simpa [X] using hy i
  · intro b
    cases b;exact ww;exact yy
  · simpa using lo
  · simpa using hi
  · simpa using And.intro al (And.intro au fa)

end LongTails.Proofs.SeparableLogisticAlternatingStart
