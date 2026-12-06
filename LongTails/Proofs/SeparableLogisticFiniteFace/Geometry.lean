import LongTails.Proofs.SeparableLogisticTrajectory

section
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticMass LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticFiniteFace
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
noncomputable def mix (x:I→E)(a:I→ℝ):E := ∑i,a i • x i
lemma mixNorm (x:I→E)(a:I→ℝ)(pos:∀i,0≤a i)(sz:∀i,‖x i‖≤1):‖mix x a‖≤∑i,a i := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pos i)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (sz i) (pos i)
lemma mixRead (x:I→E)(U:E)(a:I→ℝ)(pos:∀i,0≤a i)(sep:∀i,1≤⟪U,x i⟫):∑i,a i≤⟪U,mix x a⟫ := by
  dsimp only [mix];rw [inner_sum];simp only [real_inner_smul_right]
  apply Finset.sum_le_sum;intro i _
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (sep i) (pos i)
lemma heat (x:I→E){B:ℝ}(bp:0<B)(s:ℕ) :
    ⟪point x B s,mix x (weight x B s)⟫≤Fintype.card I/B := by
  apply (le_div_iff₀ bp).mpr
  have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>logistic_work (B*⟪point x B s,x i⟫))
  simpa [mix,inner_sum,real_inner_smul_right,Finset.sum_mul,Finset.mul_sum,weight,mul_comm,mul_left_comm,mul_assoc] using z
lemma start (x:I→E)(B:ℝ){s:ℕ}(s1:1≤s)(i:I):1/2≤coeff x B s i := by
  have z:=coeff_mono x B i s1
  convert z using 1
  norm_num [coeff,weight,point]
lemma share (x:I→E)(U:E){B c:ℝ}(bp:0<B)(cc:‖U‖^2≤c)(sz:∀i,‖x i‖≤1)
    (sep:∀i,1≤⟪U,x i⟫){s:ℕ}(s1:1≤s) :
    let D:=∑i,weight x B s i
    let M:=total x B s
    (M+D/2)^2≤c*((M-D/2)^2+2*Fintype.card I/B) := by
  intro D M
  let P:=point x B s
  let d:=mix x (weight x B s)
  have wp (i:I) : 0≤weight x B s i := Real.sigmoid_nonneg _
  have wu (i:I) : weight x B s i≤1 := Real.sigmoid_le_one _
  have f:∀i,0≤coeff x B s i-weight x B s i/2 := fun i => by linarith only [start x B s1 i,wu i]
  have mag : P-(1/2:ℝ) • d=mix x (fun i => coeff x B s i-weight x B s i/2) := by
    dsimp only [P,d,mix];rw [point_eq,Finset.smul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i _
    rw [smul_smul,←sub_smul];congr 1;ring
  have cap := mixNorm x _ f sz
  rw [←mag,Finset.sum_sub_distrib,←Finset.sum_div] at cap
  change ‖P-(1/2:ℝ) • d‖≤M-D/2 at cap
  have sp:=mixRead x U (coeff x B s) (coeff_nonneg x B s) sep
  change M≤⟪U,∑i,coeff x B s i • x i⟫ at sp
  rw [←point_eq] at sp
  have sd:=mixRead x U (weight x B s) wp sep
  change D≤⟪U,d⟫ at sd
  have h : M+D/2≤⟪U,P+(1/2:ℝ) • d⟫ := by
    rw [inner_add_right,real_inner_smul_right];linarith only [sp,sd]
  have pp:0≤D := Finset.sum_nonneg fun i _=>wp i
  have mp:0≤M := Finset.sum_nonneg fun i _=>coeff_nonneg x B s i
  have lb:=pow_le_pow_left₀ (show 0≤M+D/2 by linarith only [mp,pp]) (h.trans (real_inner_le_norm ..)) 2
  rw [mul_pow] at lb
  have cap2:=pow_le_pow_left₀ (norm_nonneg _) cap 2
  have gap : ‖P+(1/2:ℝ) • d‖^2=‖P-(1/2:ℝ) • d‖^2+2*⟪P,d⟫ := by
    rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right];ring
  have charge:=heat x bp s
  change ⟪P,d⟫≤ (Fintype.card I:ℝ)/B at charge
  rw [show 2*(Fintype.card I:ℝ)/B=2*((Fintype.card I:ℝ)/B) by ring]
  exact lb.trans (mul_le_mul cc (by linarith only [gap,cap2,charge] : ‖P+(1/2:ℝ) • d‖^2≤_)
    (sq_nonneg _) ((sq_nonneg _).trans cc))
lemma smallDose {M D c n B:ℝ}(m:3≤M)(_d0:0≤D)(dm:D≤2*M)(cc:c≤23/5)(c0:0≤c)
    (bn:0≤n/B)(tiny:n/B≤1/100)(h:(M+D/2)^2≤c*((M-D/2)^2+2*n/B)):
    D≤4*M/5 := by
  by_contra! big
  have lo := pow_le_pow_left₀ (show 0≤7*M/5 by linarith only [m]) (show 7*M/5≤M+D/2 by linarith only [big]) 2
  have up := pow_le_pow_left₀ (show 0≤M-D/2 by linarith only [dm]) (show M-D/2≤3*M/5 by linarith only [big]) 2
  have mono := mul_le_mul_of_nonneg_left up c0
  have hi := mul_le_mul_of_nonneg_right cc (sq_nonneg (3*M/5))
  have ear := mul_le_mul cc tiny bn (by norm_num)
  have M9:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) m 2
  rw [show 2*n/B=2*(n/B) by ring] at h
  generalize n/B=w at ear h
  nlinarith only [lo,mono,hi,ear,h,M9]
end LongTails.Proofs.SeparableLogisticFiniteFace
end

section
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticMass LongTails.Proofs.SeparableLogisticTrajectory
namespace LongTails.Proofs.SeparableLogisticFiniteFace
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
lemma cross (U e x:E)(c:‖U‖^2≤23/5)(ue:1≤⟪U,e⟫)(ux:1≤⟪U,x⟫)(en:‖e‖^2≤51/100)(xn:‖x‖≤1) :
    -(1/3:ℝ)≤⟪e,x⟫ := by
  have h : 2≤⟪U,e+x⟫ := by rw [inner_add_right];linarith only [ue,ux]
  have a:=pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) (h.trans (real_inner_le_norm ..)) 2
  rw [mul_pow] at a
  have b:=mul_le_mul_of_nonneg_right c (sq_nonneg ‖e+x‖)
  rw [norm_add_sq_real] at a b
  nlinarith only [a,b,en,pow_le_pow_left₀ (norm_nonneg x) xn 2]
lemma step (x:I→E)(U e:E){B m:ℝ}(bp:0<B)(C:‖U‖^2≤23/5)(sz:∀i,‖x i‖≤1)
    (sep:∀i,1≤⟪U,x i⟫)(eU:1≤⟪U,e⟫)(en:‖e‖^2≤51/100)(n6:6≤Fintype.card I)
    (nB:(Fintype.card I:ℝ)/B≤1/100)(heatB:(Fintype.card I:ℝ)/B≤m/1000)
    {s:ℕ}(s1:1≤s)(live:m≤∑i,weight x B s i) :
    let M:=total x B s
    let N:=total x B (s+1)
    (8/3:ℝ)*(‖point x B (s+1)-e‖^2-‖point x B s-e‖^2)+(N-M)/10 ≤ N^2-M^2 := by
  intro M N
  let d:=mix x (weight x B s)
  let D:=∑i,weight x B s i
  let P:=point x B s
  have wp (i:I):0≤weight x B s i := Real.sigmoid_nonneg _
  have wu (i:I):weight x B s i≤1 := Real.sigmoid_le_one _
  have np:0≤D := Finset.sum_nonneg fun i _ => wp i
  have cap:D≤Fintype.card I := by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => wu i)
  have mp:(Fintype.card I:ℝ)/2≤M := by
    have z:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>start x B s1 i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at z
    change _ ≤ ∑i,coeff x B s i
    linarith only [z]
  have n6r:6≤(Fintype.card I:ℝ) := by exact_mod_cast n6
  have m3:3≤M := by linarith only [mp,n6r]
  have q:=share x U bp C sz sep s1
  have enough:=smallDose (c:=23/5) m3 np (by linarith only [cap,mp]) le_rfl (by norm_num)
    (div_nonneg (Nat.cast_nonneg _) bp.le) nB q
  have dn:=pow_le_pow_left₀ (norm_nonneg d) (mixNorm x _ wp sz) 2
  change ‖d‖^2≤D^2 at dn
  have r:-(D/3)≤⟪e,d⟫ := by
    have hh:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (cross U e (x i) C eU (sep i) en (sz i)) (wp i))
    dsimp only [d,mix];rw [inner_sum];simp only [real_inner_smul_right]
    rw [←Finset.sum_mul] at hh
    dsimp only [D];linarith only [hh]
  have h:=heat x bp s
  change ⟪P,d⟫≤ (Fintype.card I:ℝ)/B at h
  change m≤D at live
  have h' : ⟪P,d⟫≤D/1000 := by linarith only [h,heatB,live]
  have np1 : N=M+D := total_succ ..
  have eq : point x B (s+1)-e=(P-e)+d := by
    change P+d-e=P-e+d;abel
  rw [eq,norm_add_sq_real,inner_sub_left,np1]
  change (8/3:ℝ) * (‖P-e‖^2 + 2*(⟪P,d⟫-⟪e,d⟫)+‖d‖^2 - ‖P-e‖^2)+(M+D-M)/10 ≤ (M+D)^2-M^2
  have s:=mul_le_mul_of_nonneg_right enough np
  have z:=mul_le_mul_of_nonneg_right m3 np
  nlinarith only [h',r,dn,s,z,np]

lemma ledger (x:I→E)(U e:E){B m:ℝ}(bp:0<B)(C:‖U‖^2≤23/5)(sz:∀i,‖x i‖≤1)
    (sep:∀i,1≤⟪U,x i⟫)(eU:1≤⟪U,e⟫)(en:‖e‖^2≤51/100)(n6:6≤Fintype.card I)
    (nB:(Fintype.card I:ℝ)/B≤1/100)(heatB:(Fintype.card I:ℝ)/B≤m/1000)
    {t:ℕ}(ht:1≤t)(live:∀s,1≤s→s<t→m≤∑i,weight x B s i) :
    8/3*(‖point x B t-e‖^2-‖point x B 1-e‖^2)+(total x B t-total x B 1)/10 ≤ (total x B t)^2-(total x B 1)^2 := by
  induction t,ht using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    have old:=ih (fun k hk kk=>live k hk (by omega))
    have inc:=step x U e bp C sz sep eU en n6 nB heatB hs (live s hs (by omega))
    dsimp only at inc;linarith only [inc,old]

end LongTails.Proofs.SeparableLogisticFiniteFace
end

section
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticFiniteFace
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
lemma tangent (U P e:E){M a c h:ℝ}(_m0:0≤M)(ap:0<a)(ae:a=‖e‖^2)(cc:‖U‖^2≤c)
    (xs:1≤⟪U,e⟫)(mass:M≤⟪U,P⟫)(hot:⟪P,e⟫≤h)(hp:0≤h)(low:0≤M-c*h) :
    0≤c-1/a ∧ (M-c*h)^2≤(c-1/a)*‖P‖^2 := by
  let v:=U-(1/a) • e
  have one:0≤1/a := by positivity
  have nv:‖v‖^2≤c-1/a := by
    dsimp only [v];rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg one,real_inner_smul_right]
    have red:((1/a)*‖e‖)^2=1/a := by rw [mul_pow,←ae];field_simp
    rw [red];nlinarith only [cc,mul_le_mul_of_nonneg_left xs one]
  have cp:0≤c-1/a := (sq_nonneg _).trans nv
  have vP:M-c*h≤⟪v,P⟫ := by
    dsimp only [v];rw [inner_sub_left,real_inner_smul_left,real_inner_comm P e]
    nlinarith only [mass,mul_le_mul_of_nonneg_left hot one,mul_nonneg cp hp]
  have b:=pow_le_pow_left₀ low (vP.trans (real_inner_le_norm ..)) 2
  rw [mul_pow] at b
  exact ⟨cp,b.trans (mul_le_mul_of_nonneg_right nv (sq_nonneg _))⟩
lemma slope {a c b p κ:ℝ}(ap:0<a)(a51:a≤51/100)(c0:0≤c)(cp:c≤23/5)(inv:0≤c-1/a)
    (lo:2≤b)(hi:b≤11)(ac:a≤(1+p)/2)(pk:p≤κ)(kp:0≤κ):
    (c-1/a)*(b^2-a)+max 0 (-p)+max 0 (1/2-a)≤(c-2)*(b^2-1/2)+3000*κ := by
  have eq:(c-1/a)*(b^2-a)-(c-2)*(b^2-1/2)=(a-1/2)*(2*b^2/a-c) := by field_simp;ring
  have base:4≤b^2:=by nlinarith only [pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) lo 2]
  have top:b^2≤121:=by nlinarith only [pow_le_pow_left₀ (by linarith only [lo]:0≤b) hi 2]
  have g:4≤2*b^2/a-c := by
    have lower:10≤2*b^2/a := (le_div_iff₀ ap).mpr (by nlinarith only [base,a51])
    linarith only [lower,cp]
  have high:2*b^2/a-c≤2000 := by
    have r: 2*b^2/a=(2*b^2)*(1/a) := by ring
    rw [r]
    have au:1/a≤23/5:=by linarith only [inv,cp]
    nlinarith only [mul_le_mul (show 2*b^2≤242 by linarith only [top]) au (by positivity) (by norm_num),c0]
  generalize 2*b^2/a-c=j at eq g high
  have a2:a-1/2≤p/2:=by linarith only [ac]
  have mult:=mul_le_mul_of_nonneg_right a2 (by linarith only [g]:0≤j)
  by_cases a0 : 0≤a-1/2
  · rw [max_eq_left (show 1/2-a≤0 by linarith only [a0]),max_eq_left (show -p≤0 by linarith only [a2,a0])]
    nlinarith only [eq,mult,mul_le_mul_of_nonneg_left high (show 0≤p by linarith only [a2,a0]),pk,kp]
  · rw [max_eq_right (show 0≤1/2-a by linarith only [not_le.mp a0])]
    have loss:=mul_le_mul_of_nonpos_left g (show a-1/2≤0 by linarith only [not_le.mp a0])
    rcases le_total 0 p with p0|p0
    · rw [max_eq_left (show -p≤0 by linarith only [p0])]
      nlinarith only [loss,eq,kp,not_le.mp a0]
    · rw [max_eq_right (show 0≤ -p by linarith only [p0])]
      nlinarith only [loss,eq,kp,a2,not_le.mp a0]

lemma payment {M n c a p h κ W A:ℝ}(nr:6≤n)(nu:n≤24)(cp:0≤c)(cu:c≤23/5)
    (dc:n/2≤M)(cap:M≤250)(ap:0<a)(a51:a≤51/100)(ang:a≤(1+p)/2)(pk:p≤κ)(kp:0≤κ)
    (hp:0≤h)(hu:h≤1/100000)(A0:0≤A)
    (ratep:0≤c-1/a)
    (tangent:(M-c*h)^2≤(c-1/a)*(W-a+2*h))
    (ledger:(8/3)*(W-(((n-2)/2)^2-A))+(M-n/2)/10≤M^2-(n/2)^2):
    let C:=2+n^2/((n-2)^2-2)
    (M-n/2)/100+A/2+max 0 (-p)+max 0 (1/2-a)≤((n-2)^2/4-1/2)*(c-C)+3000*(κ+h) := by
  intro C
  let rate:=c-1/a
  let b:=(n-2)/2
  have bp:2≤b := by dsimp only [b];linarith only [nr]
  have bu:b≤11 := by dsimp only [b];linarith only [nu]
  have lp:0≤rate := ratep
  have qu:1/a≥100/51 := (le_div_iff₀ ap).mpr (by nlinarith only [a51])
  have lu: rate≤53/20 := by dsimp only [rate];linarith only [qu,cu]
  have old:=slope ap a51 cp cu ratep bp bu ang pk kp
  change rate*(b^2-a)+max 0 (-p)+max 0 (1/2-a)≤(c-2)*(b^2-1/2)+3000*κ at old
  have b2:0< (n-2)^2-2:=by nlinarith only [nr,sq_nonneg (n-6)]
  have id:(n/2)^2=(C-2)*(b^2-1/2):=by dsimp only [C,b];field_simp;ring
  have m0:0≤M-n/2:=by linarith only [dc]
  have diff:M^2-(n/2)^2≥6*(M-n/2):=by nlinarith only [sq_nonneg (M-n/2),mul_le_mul_of_nonneg_right nr m0]
  have eheat:2*M*c*h≤2300*h:=by
    have z:=mul_le_mul cap cu cp (by norm_num)
    nlinarith only [mul_le_mul_of_nonneg_right z hp]
  have therm:(M-c*h)^2≥M^2-2300*h := by nlinarith only [eheat,sq_nonneg (c*h)]
  change (M-c*h)^2≤rate*(W-a+2*h) at tangent
  change (8/3)*(W-(b^2-A))+(M-n/2)/10≤M^2-(n/2)^2 at ledger
  have inc:W≤b^2-A+(3/8)*(M^2-(n/2)^2) := by linarith only [ledger,m0]
  have grow:=mul_le_mul_of_nonneg_left inc lp
  have dam:=mul_le_mul_of_nonneg_right lu (show 0≤M^2-(n/2)^2 by linarith only [diff,m0])
  have late: (M^2-(n/2)^2)/200+rate*A≤rate*(b^2-a)-(n/2)^2+2400*h := by
    have hT : M^2 ≤ rate*(W-a+2*h)+2300*h := by linarith only [therm,tangent]
    have hh := mul_le_mul_of_nonneg_right lu hp
    have hm:0≤M^2-(n/2)^2 := by linarith only [diff,m0]
    linear_combination (norm := (ring_nf; linarith only [hp])) hT + grow + (3/8:ℝ)*dam + 2*hh + (1/800:ℝ)*(neg_nonpos.mpr hm)
  have lam:1/2≤rate := by
    by_contra! bad
    have s0:0≤b^2-a:=by nlinarith only [bp,sq_nonneg (b-2),a51]
    have lim:=mul_le_mul_of_nonneg_right bad.le s0
    dsimp only [b] at lim late
    nlinarith only [lim,late,mul_nonneg lp A0,diff,m0,hu,nr,sq_nonneg (n-6),ap.le]
  have aa:=mul_le_mul_of_nonneg_right lam A0
  rw [show (n-2)^2/4=b^2 by dsimp only [b];ring]
  nlinarith only [old,id,late,aa,diff,m0,hp]
end LongTails.Proofs.SeparableLogisticFiniteFace
end
