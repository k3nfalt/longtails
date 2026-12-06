import LongTails.Proofs.SeparableLogisticFiniteFace.Five.Readings

namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
noncomputable def avoid (k r w:ℝ) : ℝ :=
  min w (min (max 0 (k-2*r)*w) (max 0 (k-2*r)+max 0 (-2*r)*max 0 (w-1)))
noncomputable def now (w d z r:ℝ) : ℝ :=
  d^2*z+2*d*r+2*d*avoid (64103/100000) r w
noncomputable def pre (C H:ℝ) : ℝ :=
  min (3*H) (H^2)+(66668/100000)*H+min (3*C) (min (2*H) (C*H))

def ExactFee : Prop := ∀ C H w d z r m A:ℝ,
  0≤C → 0≤H → C+H≤10 → 0≤w → w≤2 → 1≤d → d≤3 →
  17948/100000≤z → z≤1 → -1≤r → r≤33334/100000 →
  0≤A → A≤9/4 → -(64103/100000:ℝ)≤m → (1+z)/2-2*A/d≤m →
  (2<d → d*z-2≤(d-2)*m) →
  max (d*z+(3-d)*m) (3-4*A/d)/2-r+m*H-1/1000≤(64103/100000:ℝ)*C →
  (100001/100000)*w+(357144/100000)*max 0 (now w d z r)+1/100 ≤
    (w+d)*(5+2*(C+H)+w+d) ∨
  (100001/100000)*(w+C)+(357144/100000)*max 0 (pre C H+now w d z r-3*A/4)+1/100 ≤
    (C+H+w+d)*(5+C+H+w+d)

lemma lightRule {w d lam b y:ℝ} (wp:0≤w) (dp:0≤d) (du:d≤1)
    (lp:0≤lam) (lu:lam≤357144/100000) (bl:lam*b≤100001/100000)
    (act:y≤b*w+d^2+(66668/100000)*d+w*d) :
    lam*y+(w+d)/2000≤(w+d)*(5+w+d) := by
  have q:=mul_le_mul_of_nonneg_left act lp
  have kw:=mul_le_mul_of_nonneg_right bl wp
  have term:0≤d^2+(66668/100000)*d+w*d:=by positivity
  have h:=mul_le_mul_of_nonneg_right lu term
  nlinarith only [q,kw,h,wp,dp,mul_nonneg wp (sub_nonneg.mpr du),
    mul_nonneg dp (sub_nonneg.mpr du),sq_nonneg w]

lemma largeRule {R W lam y:ℝ} (rw:10≤R) (wp:0≤W) (wc:W≤5)
    (lp:0≤lam) (lu:lam≤357144/100000) (act:y≤W^2+2*W) :
    lam*y+W/2000≤W*(5+2*R+W) := by
  have h:=mul_le_mul_of_nonneg_left act lp
  have kw:=mul_le_mul_of_nonneg_right lu (show 0≤W^2+2*W by positivity)
  nlinarith only [h,kw,mul_nonneg wp (sub_nonneg.mpr rw),
    mul_nonneg wp (sub_nonneg.mpr wc),wp]

lemma applyLocal {w d R lam b y V:ℝ} (wp:0≤w) (wu:w≤2) (du:d≤3) (lp:0≤lam)
    (lu:lam≤357144/100000) (bl:lam*b≤100001/100000) (est:y≤b*w+V)
    (paid:(100001/100000)*w+(357144/100000)*max 0 V+1/100≤(w+d)*(5+2*R+w+d)) :
    lam*y+(w+d)/2000≤(w+d)*(5+2*R+w+d) := by
  have a:=mul_le_mul_of_nonneg_left est lp
  have z:=mul_le_mul_of_nonneg_right bl wp
  have t:=mul_le_mul_of_nonneg_left (le_max_right 0 V) lp
  have f:=mul_le_mul_of_nonneg_right lu (le_max_left 0 V)
  nlinarith only [a,z,t,f,paid,wu,du]

lemma applyGlobal {C H w d lam b y Y P V A:ℝ} (cp:0≤C) (wp:0≤w) (ru:C+H≤10) (wu:w≤2)
    (du:d≤3) (lp:0≤lam) (lu:lam≤357144/100000) (bl:lam*b≤100001/100000)
    (old:Y≤b*C+P) (est:y≤b*w+V)
    (paid:(100001/100000)*(w+C)+(357144/100000)*max 0 (P+V-3*A/4)+1/100≤
      (C+H+w+d)*(5+C+H+w+d)) :
    lam*(Y+y-3*A/4)+(C+H+w+d)/2000≤(C+H+w+d)*(5+C+H+w+d) := by
  have a:=mul_le_mul_of_nonneg_left old lp
  have b':=mul_le_mul_of_nonneg_left est lp
  have z:=mul_le_mul_of_nonneg_right bl (add_nonneg wp cp)
  have t:=mul_le_mul_of_nonneg_left (le_max_right 0 (P+V-3*A/4)) lp
  have f:=mul_le_mul_of_nonneg_right lu (le_max_left 0 (P+V-3*A/4))
  nlinarith only [a,b',z,t,f,paid,du,wu,ru]

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
lemma cloudBounds (x:Fin 5→E) (sz:∀j,‖x j‖≤1) : 0≤cloud x ∧ cloud x≤9/4 := by
  have s:‖x 2+x 3+x 4‖≤3:=by linarith only [norm_add_le (x 2+x 3) (x 4),norm_add_le (x 2) (x 3),sz 2,sz 3,sz 4]
  dsimp only [cloud]
  constructor <;> nlinarith only [pow_le_pow_left₀ (norm_nonneg _) s 2,sq_nonneg ‖x 2+x 3+x 4‖]

lemma crude (x:Fin 5→E) (w:Fin 5→ℝ) (wp:∀i,0≤w i) (sz:∀i,‖x i‖≤1) :
    work x w≤(co w+ho w)^2+2*(co w+ho w) := by
  have a:=LongTails.Proofs.SeparableLogisticFiniteFace.mixNorm x w wp sz
  simp only [LongTails.Proofs.SeparableLogisticFiniteFace.mix,sumVec,sumNum] at a
  have en:‖halfCenter x‖≤1:=by
    dsimp only [halfCenter];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith only [norm_add_le (x 0) (x 1),sz 0,sz 1]
  have z:=real_inner_le_norm (-halfCenter x) (dose x w)
  rw [inner_neg_left,norm_neg] at z
  unfold work
  nlinarith only [z,pow_le_pow_left₀ (norm_nonneg _) a 2,a,mul_le_mul_of_nonneg_right en (norm_nonneg (dose x w))]

lemma choice (rule:ExactFee) (x:Fin 5→E) (U:E) {B c:ℝ} (t:ℕ) (bn:3000≤B)
    (uc:‖U‖^2≤c) (cu:c≤39/7+1/10^15) (sz:∀j,‖x j‖≤1) (sep:∀j,1≤⟪U,x j⟫)
    (pk:⟪x 0,x 1⟫≤1/10^15) (lp:0≤c-1/‖halfCenter x‖^2) :
    let w:=weight x B (t+1)
    let W:=co w
    let d:=ho w
    let C:=co (paid x B (t+1))
    let H:=ho (paid x B (t+1))
    let R:=C+H
    let lam:=c-1/‖halfCenter x‖^2
    lam*work x w+(W+d)/2000≤(W+d)*(5+2*R+W+d) ∨
    lam*(cost x B t+work x w-3*cloud x/4)+(R+W+d)/2000≤(R+W+d)*(5+R+W+d) := by
  intro w W d C H R lam
  have wl:=bounds x B (t+1)
  rcases wl with ⟨wp,wu,dp,du⟩
  change 0≤W at wp;change W≤2 at wu;change 0≤d at dp;change d≤3 at du
  have g:=paidPos x B (t+1) (by omega)
  have cp:0≤C:=by dsimp only [C,co];linarith only [g 0,g 1]
  have hp:0≤H:=by dsimp only [H,ho];linarith only [g 2,g 3,g 4]
  have epos:0<‖halfCenter x‖^2:=by
    have f:1≤⟪U,halfCenter x⟫:=by dsimp only [halfCenter];rw [real_inner_smul_right,inner_add_right];linarith only [sep 0,sep 1]
    apply sq_pos_of_pos;apply norm_pos_iff.mpr;intro h;rw [h,inner_zero_right] at f;linarith only [f]
  have a:‖halfCenter x‖^2≤(1+⟪x 0,x 1⟫)/2:=by
    dsimp only [halfCenter];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),mul_pow,norm_add_sq_real]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (sz 0) 2,pow_le_pow_left₀ (norm_nonneg _) (sz 1) 2]
  obtain ⟨lu,lb⟩:=coefficients cu epos a pk
  have pos (i:Fin 5):0≤w i:=Real.sigmoid_nonneg _
  have cap (i:Fin 5):w i≤1:=Real.sigmoid_le_one _
  by_cases big:10≤R
  · left; simpa only [add_assoc] using largeRule big (add_nonneg wp dp) (by linarith only [wu,du]) lp lu (crude x w pos sz)
  by_cases small:d≤1
  · left
    have f:=lightRule wp dp small lp lu lb (fee x U (uc.trans cu) sz sep pk w pos cap)
    exact f.trans (by dsimp only [R];nlinarith only [mul_nonneg (add_nonneg wp dp) (add_nonneg cp hp)])
  let v:=(1/d) • young (x 2) (x 3) (x 4) w
  let r:=-⟪halfCenter x,v⟫
  let m:=min ⟪v,x 2⟫ (min ⟪v,x 3⟫ ⟪v,x 4⟫)
  obtain ⟨zl,zu,rl,ru,ml,m1,m2,bill,xv,yv,vn,vdef⟩:=readModel x U B (t+1) (by omega) bn sz
    (uc.trans cu) sep pk (by linarith only [small])
  change 17948/100000≤‖v‖^2 at zl;change ‖v‖^2≤1 at zu
  have ao:=cloudBounds x sz
  have fg:=rule C H W d (‖v‖^2) r m (cloud x) cp hp (by linarith only [big]) wp wu
    (by linarith only [small]) du zl zu rl ru ao.1 ao.2 ml m1 (fun _=>m2) bill
  change ‖v‖≤1 at vn
  have up (i:Fin 5):⟪x i,v⟫≤1:=(real_inner_le_norm ..).trans
    (by simpa using mul_le_mul (sz i) vn (norm_nonneg _) (by norm_num : (0:ℝ)≤1))
  have price:=kineticNow (x 0) (x 1) (x 2) (x 3) (x 4) v w pos cap
    (up 0) (up 1) xv yv vdef.symm r rfl
  change work x w≤max 0 (-⟪x 0,x 1⟫)*W+d^2*‖v‖^2+2*d*r+2*d*avoid (64103/100000) r W at price
  have px:work x w≤max 0 (-⟪x 0,x 1⟫)*W+now W d (‖v‖^2) r:= by
    unfold now;linarith only [price]
  rcases fg with fg|fg
  · left;exact applyLocal wp wu du lp lu lb px fg
  · right
    have pastPrice:=pastFee x U B t (uc.trans cu) sz sep pk
    change cost x B t≤max 0 (-⟪x 0,x 1⟫)*C+min (3*H) (H^2)+(66668/100000:ℝ)*H+min (3*C) (min (2*H) (C*H)) at pastPrice
    have py:cost x B t≤max 0 (-⟪x 0,x 1⟫)*C+pre C H:=by dsimp only [pre];linarith only [pastPrice]
    simpa only [R,add_assoc] using applyGlobal cp wp (by linarith only [big]) wu du lp lu lb py px fg

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma startTotal (x:Fin 5→E) (B:ℝ):total x B 1=5/2 := by
  norm_num [total,coeff,weight,point]
lemma deltaMass (x:Fin 5→E) (B:ℝ) (t:ℕ) :
    total x B (t+1+1)=total x B (t+1)+co (weight x B (t+1))+ho (weight x B (t+1)) := by
  rw [total_succ,sumNum];ring
lemma rawLedger (rule:ExactFee) (x:Fin 5→E) (U:E) {B c:ℝ} (t:ℕ) (bn:3000≤B)
    (uc:‖U‖^2≤c) (cu:c≤39/7+1/10^15) (sz:∀j,‖x j‖≤1) (sep:∀j,1≤⟪U,x j⟫)
    (pk:⟪x 0,x 1⟫≤1/10^15) (lp:0≤c-1/‖halfCenter x‖^2) :
    let lam:=c-1/‖halfCenter x‖^2
    let M:=total x B (t+1)
    lam*(cost x B t-3*cloud x/4)+(M-5/2)/2000≤M^2-25/4 := by
  intro l M
  induction t with
  | zero =>
    dsimp only [M,cost];rw [startTotal,Finset.sum_range_zero];have a:0≤l*cloud x:=mul_nonneg lp (cloudBounds x sz).1
    linarith only [a]
  | succ t ih =>
    change _≤(total x B (t+1+1))^2-25/4
    change l*(cost x B t-3*cloud x/4)+(total x B (t+1)-5/2)/2000≤(total x B (t+1))^2-25/4 at ih
    let W:=co (weight x B (t+1))
    let d:=ho (weight x B (t+1))
    let C:=co (paid x B (t+1))
    let H:=ho (paid x B (t+1))
    let y:=work x (weight x B (t+1))
    have alt:=choice rule x U t bn uc cu sz sep pk lp
    change l*y+(W+d)/2000≤(W+d)*(5+2*(C+H)+W+d) ∨ _ at alt
    have pc:cost x B (t+1)=cost x B t+y:=Finset.sum_range_succ ..
    have m0:total x B (t+1)=5/2+C+H:=paidMass ..
    have mi:total x B (t+1+1)=5/2+C+H+W+d:=(deltaMass ..).trans (by rw [m0])
    change l*(cost x B (t+1)-3*cloud x/4)+(total x B (t+1+1)-5/2)/2000≤_
    rw [pc,mi];rw [m0] at ih
    rcases alt with first|endp
    · nlinarith only [first,ih]
    · change l*(cost x B t+y-3*cloud x/4)+(C+H+W+d)/2000≤(C+H+W+d)*(5+(C+H)+W+d) at endp
      nlinarith only [endp]

lemma liveMass (x:Fin 5→E) (B m:ℝ) (t:ℕ)
    (live:∀s,1≤s→s<t+1→m≤∑j,weight x B s j) :
    t*m≤total x B (t+1)-5/2 := by
  induction t with
  | zero => simp [startTotal]
  | succ t ih =>
    have h:=ih (fun s sp st=>live s sp (by omega))
    have f:=live (t+1) (by omega) (by omega)
    rw [total_succ];push_cast;linarith only [h,f]

lemma ledger (rule:ExactFee) (x:Fin 5→E) (U:E) {B c m:ℝ} (s:ℕ) (sp:1≤s) (bn:3000≤B) (heat:500000≤B*m)
    (uc:‖U‖^2≤c) (cu:c≤39/7+1/10^15) (sz:∀j,‖x j‖≤1) (sep:∀j,1≤⟪U,x j⟫)
    (pk:⟪x 0,x 1⟫≤1/10^15) (lp:0≤c-1/‖halfCenter x‖^2)
    (live:∀t,1≤t→t<s→m≤∑j,weight x B t j) :
    let lam:=c-1/‖halfCenter x‖^2
    let M:=total x B s
    lam*(‖point x B s-halfCenter x‖^2-‖point x B 1-halfCenter x‖^2-3*cloud x/4)+
      (M-5/2)/4000≤M^2-25/4 := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:s≠0)
  intro l M
  have raw:=rawLedger rule x U t bn uc cu sz sep pk lp
  change l*(_-3*cloud x/4)+(M-5/2)/2000≤M^2-25/4 at raw
  have bp:0<B:=by linarith only [bn]
  have sum:=accumulated x B t bp
  have it:=liveMass x B m t live
  change (t:ℝ)*m≤M-5/2 at it
  have lu:l≤4:=by
    have epos:0<‖halfCenter x‖^2:=by
      have f:1≤⟪U,halfCenter x⟫:=by dsimp only [halfCenter];rw [real_inner_smul_right,inner_add_right];linarith only [sep 0,sep 1]
      apply sq_pos_of_pos;apply norm_pos_iff.mpr;intro h;rw [h,inner_zero_right] at f;linarith only [f]
    have a:‖halfCenter x‖^2≤(1+⟪x 0,x 1⟫)/2:=by
      dsimp only [halfCenter];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),mul_pow,norm_add_sq_real]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (sz 0) 2,pow_le_pow_left₀ (norm_nonneg _) (sz 1) 2]
    linarith only [(coefficients cu epos a pk).1]
  have ht:0≤(t:ℝ):=Nat.cast_nonneg _
  have one:(40/B)≤m/4000:=(div_le_iff₀ bp).mpr (by nlinarith only [heat])
  have two:l*(10/B)≤40/B:=by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right (by linarith only [lu]) bp.le
  have pay:l*((10/B)*t)≤(M-5/2)/4000:=by
    nlinarith only [mul_le_mul_of_nonneg_right (two.trans one) ht,it]
  have h:=mul_le_mul_of_nonneg_left sum lp
  change l*_≤l*_ at h
  nlinarith only [raw,pay,h]

end LongTails.Proofs.SeparableLogisticFiniteFace.Five

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticFiniteFace.Five
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma permPoint (x:Fin 5→E) (π:Equiv.Perm (Fin 5)) (B:ℝ) (s:ℕ) :
    point (x ∘ π) B s=point x B s := by
  induction s with
  | zero => rfl
  | succ t ih =>
    simp only [point,ih,Function.comp_apply]
    congr 1
    exact Equiv.sum_comp π (fun i=>Real.sigmoid (-(B*⟪point x B t,x i⟫)) • x i)

private lemma permWeight (x:Fin 5→E) (π:Equiv.Perm (Fin 5)) (B:ℝ) (s:ℕ) (j:Fin 5) :
    weight (x ∘ π) B s j=weight x B s (π j) :=by simp only [weight,Function.comp_apply,permPoint]

private lemma permTotal (x:Fin 5→E) (π:Equiv.Perm (Fin 5)) (B:ℝ) (s:ℕ) :
    total (x ∘ π) B s=total x B s := by
  simp only [total,coeff,permWeight]
  exact Equiv.sum_comp π (fun i=>∑j∈Finset.range s,weight x B j i)

private lemma bring (i j:Fin 5) (ij:i≠j) : ∃π:Equiv.Perm (Fin 5), π 0=i ∧ π 1=j := by
  let e:=Equiv.swap 0 i
  have f:e 0=i:=Equiv.swap_apply_left ..
  have u:(0:Fin 5)≠e.symm j:=by intro h;apply ij;rw [←f,h,Equiv.apply_symm_apply]
  let d:=Equiv.swap 1 (e.symm j)
  refine ⟨d.trans e,?_,?_⟩
  · change e (Equiv.swap 1 (e.symm j) 0)=i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5)≠1) u,f]
  · change e (Equiv.swap 1 (e.symm j) 1)=j
    rw [Equiv.swap_apply_left,Equiv.apply_symm_apply]

private lemma startCloud (x:Fin 5→E) (B:ℝ) : cloud x=9/4-‖point x B 1-halfCenter x‖^2 := by
  have f:point x B 1-halfCenter x=(1/2:ℝ) • (x 2+x 3+x 4):=by
    rw [paidPoint];simp [dose,all,old,young,paid,point,coeff,weight]
  rw [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),mul_pow]
  unfold cloud;ring

lemma actualLedger (rule:ExactFee) (x:Fin 5→E) (U:E) {B c m:ℝ} (s:ℕ) (sp:1≤s) (bn:3000≤B)
    (heat:500000≤B*m) (uc:‖U‖^2≤c) (cu:c≤39/7+1/10^15) (sz:∀j,‖x j‖≤1)
    (sep:∀j,1≤⟪U,x j⟫) (i j:Fin 5) (ij:i≠j) (pk:⟪x i,x j⟫≤1/10^15)
    (live:∀t,1≤t→t<s→m≤∑j,weight x B t j) :
    let e:=(1/2:ℝ) • (x i+x j)
    let lam:=c-1/‖e‖^2
    let M:=total x B s
    let A:=9/4-‖point x B 1-e‖^2
    lam*(‖point x B s-e‖^2-‖point x B 1-e‖^2-3*A/4)+(M-5/2)/4000≤M^2-25/4 := by
  intro e l M A
  obtain ⟨π,pi,pj⟩:=bring i j ij
  have he:halfCenter (x ∘ π)=e:=by simp only [halfCenter,Function.comp_apply,pi,pj,e]
  have sepE:1≤⟪U,e⟫:=by simp only [e,real_inner_smul_right,inner_add_right];linarith only [sep i,sep j]
  have ep:0<‖e‖:=by apply norm_pos_iff.mpr;intro ez;rw [ez,inner_zero_right] at sepE;linarith only [sepE]
  have lp:0≤c-1/‖e‖^2:=by
    have a:=pow_le_pow_left₀ zero_le_one (sepE.trans (real_inner_le_norm ..)) 2
    rw [mul_pow] at a
    have b:=mul_le_mul_of_nonneg_right uc (sq_nonneg ‖e‖)
    have d:1/‖e‖^2≤c:=(div_le_iff₀ (sq_pos_of_pos ep)).mpr (by nlinarith only [a,b])
    exact sub_nonneg.mpr d
  have z:=ledger rule (x ∘ π) U s sp bn heat uc cu (fun j=>sz (π j)) (fun j=>sep (π j))
    (by simpa only [Function.comp_apply,pi,pj] using pk) (he ▸ lp)
    (fun t l h=>by simp only [permWeight];exact (Equiv.sum_comp π (weight x B t)) ▸ live t l h)
  simp only [startCloud (x ∘ π) B,permTotal,permPoint,he] at z
  exact z

end LongTails.Proofs.SeparableLogisticFiniteFace.Five
