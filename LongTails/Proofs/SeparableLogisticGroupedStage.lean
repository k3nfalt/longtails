import LongTails.Proofs.SeparableLogisticMarked.MarkedRecursion

namespace LongTails.Proofs.SeparableLogisticGroupedStage

open scoped RealInnerProductSpace Classical
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticMarked
open LongTails.Proofs.SeparableLogisticMarked.WeightedReturn

noncomputable section

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma ledger (x:I→E) (B:ℝ) (F:Finset I) (b c u:I→ℝ) (H:I→ℕ)
    (bp:∀i∈F,0≤b i) (cp:∀i∈F,0≤c i) (bu:∀i∈F,b i≤u i) (cu:∀i∈F,c i≤u i)
    (bs:(∑i∈F,b i)=1) (cs:(∑i∈F,c i)=1)
    (clock:ℕ→ℕ) (order:Monotone clock) (a T Hmax N:ℕ) (room:a+N+Hmax≤T) (hmax:∀i∈F,H i≤Hmax)
    {V τ:ℝ}
    (peakb:∀s,a≤s→s≤T→V≤∑i∈F,b i*⟪point x B (clock s),x i⟫)
    (peakc:∀s,a≤s→s≤T→V≤∑i∈F,c i*⟪point x B (clock s),x i⟫)
    (ret:∀s,a≤s→s+Hmax≤T→
      (∀i∈F,b i≠0→∃v,clock s≤v ∧ v≤clock (s+H i) ∧ ⟪point x B v,x i⟫≤τ) ∨
      (∀i∈F,c i≠0→∃v,clock s≤v ∧ v≤clock (s+H i) ∧ ⟪point x B v,x i⟫≤τ)):
    (N:ℝ)*(V-τ)≤∑j,price x F u H j*(coeff x B (clock T) j-coeff x B (clock a) j):=by
  let M:=fun j k=>coeff x B (clock k) j
  let A:=fun t i j=>u i*negGram x j i*(M j (a+t+H i)-M j (a+t))
  have up(i)(iF:i∈F):0≤u i:=(bp i iF).trans (bu i iF)
  have gen(w:I→ℝ)(wp:∀i∈F,0≤w i)(wu:∀i∈F,w i≤u i)(ws:(∑i∈F,w i)=1)(t:ℕ)
      (pk:V≤∑i∈F,w i*⟪point x B (clock (a+t)),x i⟫)
      (rt:∀i∈F,w i≠0→∃v,clock (a+t)≤v ∧ v≤clock (a+t+H i) ∧ ⟪point x B v,x i⟫≤τ):
      V-τ≤∑i∈F,∑j,A t i j:=by
    have each(i)(iF:i∈F):w i*⟪point x B (clock (a+t)),x i⟫≤w i*τ+∑j,A t i j:=by
      have step(j):0≤M j (a+t+H i)-M j (a+t):=
        sub_nonneg.mpr (coeff_mono x B j (order (Nat.le_add_right _ _)))
      have nn:0≤∑j,A t i j:=Finset.sum_nonneg (fun j _=>
        mul_nonneg (mul_nonneg (up i iF) (le_max_left ..)) (step j))
      by_cases z:w i=0
      · rw [z,zero_mul,zero_mul,zero_add];exact nn
      · obtain ⟨v,sv,ve,hot⟩:=rt i iF z
        have p:=mul_le_mul_of_nonneg_left (one_read x B sv ve i hot) (wp i iF)
        have q:w i*(∑j,negGram x j i*(coeff x B (clock (a+t+H i)) j-coeff x B (clock (a+t)) j))
            ≤∑j,A t i j:=by
          rw [Finset.mul_sum];apply Finset.sum_le_sum;intro j _
          change w i*(negGram x j i*(M j (a+t+H i)-M j (a+t)))≤u i*negGram x j i*(M j (a+t+H i)-M j (a+t))
          rw [←mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (wu i iF) (le_max_left ..)) (step j)
        rw [mul_add] at p
        linarith only [p,q]
    have z:=Finset.sum_le_sum (s:=F) (fun i hi=>each i hi)
    rw [Finset.sum_add_distrib,←Finset.sum_mul,ws,one_mul] at z
    linarith only [z,pk]
  have one(t)(tN:t<N):V-τ≤∑i∈F,∑j,A t i j:=by
    rcases ret (a+t) (Nat.le_add_right _ _) (by omega) with h|h
    · exact gen b bp bu bs t (peakb _ (Nat.le_add_right _ _) (by omega)) h
    · exact gen c cp cu cs t (peakc _ (Nat.le_add_right _ _) (by omega)) h
  have all:=Finset.sum_le_sum (s:=Finset.range N) (fun t ht=>one t (Finset.mem_range.mp ht))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at all
  rw [Finset.sum_comm] at all
  apply all.trans
  have swap:(∑j,price x F u H j*(M j T-M j a))=∑i∈F,∑j,u i*negGram x j i*((H i:ℝ)*(M j T-M j a)):=by
    simp only [price,Finset.sum_mul];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring
  change _≤∑j,price x F u H j*(M j T-M j a);rw [swap]
  apply Finset.sum_le_sum;intro i hi;rw [Finset.sum_comm];apply Finset.sum_le_sum;intro j _
  dsimp only [A];rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (LogisticCone.sliding (M j) ((coeff_mono x B j).comp order) a T N (H i) (by have :=hmax i hi;omega))
    (mul_nonneg (up i hi) (le_max_left ..))

lemma pay (x:I→E) (B:ℝ) (F:Finset I) (b u:I→ℝ) (H:I→ℕ) (up:∀i∈F,0≤u i) (sum:(∑i∈F,u i)≤2)
    (rad:∀i,‖x i‖≤1) {Hmax a t T:ℕ} (at':a≤t) (tt:t≤T) (hmax:∀i∈F,H i≤Hmax)
    {K θ:ℝ} (kp:0≤K) (tp:0≤θ) (rates:∀j∈F,price x F u H j≤K*gain x F b j)
    (cold:∀v,a≤v→v<t→∀j∉F,weight x B v j≤θ):
    (∑j,price x F u H j*(coeff x B t j-coeff x B a j))≤
      K*(account x B F b t-account x B F b a)+2*Hmax*((Fintype.card I:ℝ)*T*θ):=by
  let w:=fun j=>coeff x B t j-coeff x B a j
  have wp(j):0≤w j:=sub_nonneg.mpr (coeff_mono x B j at')
  have bound(j):price x F u H j≤2*Hmax:=by
    have row(i)(hi:i∈F):u i*(H i:ℝ)*negGram x j i≤u i*Hmax:=by
      have z:negGram x j i≤1:=max_le zero_le_one (by have r:|⟪x j,x i⟫|≤1:=(abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (rad i)).trans (rad j));linarith only [(abs_le.mp r).1])
      apply (mul_le_of_le_one_right (mul_nonneg (up i hi) (Nat.cast_nonneg _)) z).trans
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax i hi) (up i hi)
    have all:=Finset.sum_le_sum (s:=F) row;rw [←Finset.sum_mul] at all
    exact all.trans (mul_le_mul_of_nonneg_right sum (Nat.cast_nonneg _))
  have one(j):price x F u H j*w j≤K*(w j*max 0 (gain x F b j))+2*Hmax*(T*θ):=by
    by_cases inside:j∈F
    · have top:price x F u H j≤K*max 0 (gain x F b j):=(rates j inside).trans (mul_le_mul_of_nonneg_left (le_max_right ..) kp)
      nlinarith only [mul_le_mul_of_nonneg_right top (wp j),mul_nonneg (Nat.cast_nonneg Hmax) (mul_nonneg (Nat.cast_nonneg T) tp)]
    · have spill:w j≤T*θ:=by
        apply (coeff_interval_le x B θ a t at' j (fun v av vt=>cold v av vt j inside)).trans;gcongr;omega
      have h2:(0:ℝ)≤2*Hmax:=by positivity
      nlinarith only [mul_le_mul (bound j) spill (wp j) h2,mul_nonneg kp (mul_nonneg (wp j) (le_max_left 0 (gain x F b j)))]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>one j)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
  rw [delta];change _≤K*(∑j,w j*max 0 (gain x F b j))+_;nlinarith only [all]

lemma groupedStage (x:I→E) {B θ q σ K m S:ℝ} (bp:0<B) (qh:1≤q) (tp:0<θ) (sp:0<σ) (su:σ≤1) (kp:0≤K) (mp:0<m) (capS:0≤S)
    (F:Finset I) (b c u:I→ℝ) (H:I→ℕ) (Hmax:ℕ)
    (bpos:∀i∈F,0≤b i) (cpos:∀i∈F,0≤c i) (bu:∀i∈F,b i≤u i) (cu:∀i∈F,c i≤u i)
    (bs:(∑i∈F,b i)=1) (cs:(∑i∈F,c i)=1) (us:(∑i∈F,u i)≤2) (hmax:∀i∈F,H i≤Hmax)
    (rad:∀i,‖x i‖≤1)
    (supportb:∀j∈F,σ≤gain x F b j) (supportc:∀j∈F,σ≤gain x F c j)
    (ratesb:∀j∈F,price x F u H j≤K*gain x F b j) (ratesc:∀j∈F,price x F u H j≤K*gain x F c j)
    (clock:ℕ→ℕ) (cm:StrictMono clock) {a T:ℕ} (feas:∀i∈F,0≤⟪point x B (clock a),x i⟫)
    (live:∀v,clock a≤v→v<clock T→m≤∑i,weight x B v i)
    (cold:∀v,clock a≤v→v<clock T→∀j∉F,weight x B v j≤θ) (top:total x B (clock T)≤S)
    (heat:-Real.log θ≤q) (dust:(Fintype.card I:ℝ)*clock T*θ≤q/B) (logs:Real.log (1+S*B)≤q)
    (visits:∀s,a≤s→s+Hmax≤T→
      (∀i∈F,b i≠0→∃v,clock s≤v ∧ v≤clock (s+H i) ∧ θ≤weight x B v i) ∨
      (∀i∈F,c i≠0→∃v,clock s≤v ∧ v≤clock (s+H i) ∧ θ≤weight x B v i)):
    T<a+length q B m σ K Hmax:=by
  classical
  let Q:=q/B
  let W:=⌈8*Q/(σ*m)⌉₊
  let J:=LogisticSimplex.scales q
  let L:=3*Hmax+⌈4*K⌉₊+1
  let Pb:=fun k=>account x B F b (clock k)
  let Pc:=fun k=>account x B F c (clock k)
  let M:=fun j:ℕ=>min (Pb (a+W+j*L)-Pb a) (Pc (a+W+j*L)-Pc a)
  have qp:=zero_lt_one.trans_le qh
  have Qp:0<Q:=div_pos qp bp
  have monb:Monotone Pb:=(account_mono x B F b).comp cm.monotone
  have monc:Monotone Pc:=(account_mono x B F c).comp cm.monotone
  have mono:Monotone M:=fun _ _ ab=>min_le_min
    (sub_le_sub_right (monb (Nat.add_le_add_left (Nat.mul_le_mul_right L ab) _)) _)
    (sub_le_sub_right (monc (Nat.add_le_add_left (Nat.mul_le_mul_right L ab) _)) _)
  by_contra! room
  change a+(W+J*L)≤T at room
  have aw:a+W≤T:=by omega
  have span(k:ℕ):clock a+k≤clock (a+k):=by
    induction k with
    | zero=>simp
    | succ k ih=>have z:=cm (show a+k<a+(k+1) by omega);omega
  have near:=span W
  have phys:=LocalFaceMass.tick_mass x (clock a) W (fun v vW=>live _ (Nat.le_add_right _ _) (lt_of_lt_of_le (Nat.add_lt_add_left vW _) (near.trans (cm.monotone aw))))
  have steps:=phys.trans (sub_le_sub_right (total_mono x B near) _)
  have bill:8*Q≤W*(σ*m):=(div_le_iff₀ (mul_pos sp mp)).mp (Nat.le_ceil _)
  have dustQ:(Fintype.card I:ℝ)*clock T*θ≤Q:=dust
  have firstw(w:I→ℝ)(wpos:∀i∈F,0≤w i)(ws:(∑i∈F,w i)=1)(support:∀j∈F,σ≤gain x F w j):
      4*Q≤account x B F w (clock (a+W))-account x B F w (clock a):=by
    have paid:=loss x B F w wpos ws rad (cm.monotone (Nat.le_add_right a W)) (cm.monotone aw) tp.le sp.le su support
      (fun v av vt=>cold v av (vt.trans_le (cm.monotone aw))) feas
    nlinarith only [paid.1,mul_le_mul_of_nonneg_left steps sp.le,bill,dustQ,Qp]
  have first:4*Q≤M 0:=by
    simp only [M,Nat.zero_mul,Nat.add_zero]
    exact le_min (firstw b bpos bs supportb) (firstw c cpos cs supportc)
  have cap:S<2^J*(4*Q):=LogisticSimplex.dyadic qh capS bp (by dsimp [Q];linarith only [div_le_div_of_nonneg_right qh bp.le,Qp]) logs
  have positive:0≤Pb a:=Finset.sum_nonneg (fun j _=>mul_nonneg (coeff_nonneg ..) (le_max_left ..))
  have slow:∃j<J,M (j+1)<2*M j:=by
    by_contra! fast
    have rise(k:ℕ)(hk:k≤J):2^k*(4*Q)≤M k:=by
      induction k with
      | zero=>simpa using first
      | succ i ih=>rw [pow_succ];nlinarith only [ih (by omega),fast i (by omega)]
    have z:=rise J le_rfl
    have end':Pb (a+W+J*L)≤S:=(account_le x B F b bpos bs rad _).trans ((total_mono x B (cm.monotone (by omega:a+W+J*L≤T))).trans top)
    have zb:M J≤Pb (a+W+J*L)-Pb a:=min_le_left ..
    linarith only [positive,cap,z,end',zb]
  obtain ⟨j,jJ,cheap⟩:=slow
  let s:=a+W+j*L
  let e:=a+W+(j+1)*L
  have ls:e=s+L:=by dsimp only [s,e];rw [Nat.add_mul,one_mul];omega
  have as':a≤s:=by dsimp [s];omega
  have se:s≤e:=ls ▸ Nat.le_add_right _ _
  have eT:e≤T:=by change a+W+(j+1)*L≤T;exact (Nat.add_le_add_left (Nat.mul_le_mul_right L jJ) _).trans (by omega)
  have Z:4*Q≤M j:=first.trans (mono (Nat.zero_le _))
  have peakw(w:I→ℝ)(wpos:∀i∈F,0≤w i)(ws:(∑i∈F,w i)=1)(support:∀j∈F,σ≤gain x F w j)
      (low:M j≤account x B F w (clock s)-account x B F w (clock a))(v)(sv:s≤v)(ve:v≤e):
      M j-Q≤∑i∈F,w i*⟪point x B (clock v),x i⟫:=by
    have g:=loss x B F w wpos ws rad (cm.monotone (as'.trans sv)) (cm.monotone (ve.trans eT)) tp.le sp.le su support
      (fun k ak kv=>cold k ak (kv.trans_le (cm.monotone (ve.trans eT)))) feas
    linarith only [g.2,dustQ,low,account_mono x B F w (cm.monotone sv)]
  let N:=L-Hmax
  have fit:s+N+Hmax≤e:=by dsimp only [N,L] at *;omega
  have times:=ledger x B F b c u H bpos cpos bu cu bs cs clock cm.monotone s e Hmax N fit hmax (τ:=Q)
    (peakw b bpos bs supportb (min_le_left ..)) (peakw c cpos cs supportc (min_le_right ..)) (by
    intro v sv ve
    have hot(i)(v':ℕ)(h:θ≤weight x B v' i):⟪point x B v',x i⟫≤Q:=
      (LocalFaceMass.hot_score x bp tp h).trans (div_le_div_of_nonneg_right heat bp.le)
    rcases visits v (as'.trans sv) (ve.trans eT) with h|h
    · left;intro i hi nz
      obtain ⟨u',vu,ue,ht⟩:=h i hi nz
      exact ⟨u',vu,ue,hot i u' ht⟩
    · right;intro i hi nz
      obtain ⟨u',vu,ue,ht⟩:=h i hi nz
      exact ⟨u',vu,ue,hot i u' ht⟩)
  have upos(i)(iF:i∈F):0≤u i:=(bpos i iF).trans (bu i iF)
  have costb:=pay x B F b u H upos us rad (cm.monotone se) le_rfl hmax kp tp.le ratesb (fun v sv ve=>cold v ((cm.monotone as').trans sv) (ve.trans_le (cm.monotone eT)))
  have costc:=pay x B F c u H upos us rad (cm.monotone se) le_rfl hmax kp tp.le ratesc (fun v sv ve=>cold v ((cm.monotone as').trans sv) (ve.trans_le (cm.monotone eT)))
  have D:(Fintype.card I:ℝ)*clock e*θ≤Q:=by apply le_trans _ dustQ;gcongr;exact cm.monotone eT
  have sb:M j≤Pb s-Pb a:=min_le_left ..
  have sc:M j≤Pc s-Pc a:=min_le_right ..
  have NN:4*K+Hmax<N:=by
    have exact':N=2*Hmax+⌈4*K⌉₊+1:=by dsimp [N,L];omega
    rw [exact'];push_cast;linarith only [Nat.le_ceil (4*K),(Nat.cast_nonneg Hmax:0≤(Hmax:ℝ))]
  have mp':0<M j:=by linarith only [Z,Qp]
  have paid:(N:ℝ)*(M j-Q-Q)≤K*M j+2*(Hmax:ℝ)*Q:=by
    apply times.trans
    rcases min_choice (Pb e-Pb a) (Pc e-Pc a) with h|h
    · have pcap:Pb e-Pb s≤M j:=by
        change min (Pb e-Pb a) (Pc e-Pc a)<2*M j at cheap
        rw [h] at cheap;linarith only [cheap,sb]
      apply costb.trans
      exact add_le_add (mul_le_mul_of_nonneg_left pcap kp) (mul_le_mul_of_nonneg_left D (by positivity))
    · have pcap:Pc e-Pc s≤M j:=by
        change min (Pb e-Pb a) (Pc e-Pc a)<2*M j at cheap
        rw [h] at cheap;linarith only [cheap,sc]
      apply costc.trans
      exact add_le_add (mul_le_mul_of_nonneg_left pcap kp) (mul_le_mul_of_nonneg_left D (by positivity))
  nlinarith only [paid,mul_le_mul_of_nonneg_left Z (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left Z (Nat.cast_nonneg Hmax),mul_lt_mul_of_pos_right NN mp',
    mul_nonneg kp mp'.le,mul_nonneg (Nat.cast_nonneg Hmax) mp'.le]

end

end LongTails.Proofs.SeparableLogisticGroupedStage
