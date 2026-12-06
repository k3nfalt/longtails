import LongTails.Proofs.SeparableLogisticMarked.Weights

namespace LongTails.Proofs.SeparableLogisticMarked

open scoped RealInnerProductSpace Classical
open LongTails.Proofs.SeparableLogisticTrajectory

namespace WeightedReturn

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def length (q B m σ K:ℝ) (H:ℕ):ℕ:=
  ⌈8*(q/B)/(σ*m)⌉₊+LogisticSimplex.scales q*(3*H+⌈4*K⌉₊+1)

inductive MarkTree (x:I→E)(q B m:ℝ):Finset I→ℕ→Prop where
  | empty:MarkTree x q B m ∅ 1
  | layer (F:Finset I)(b:I→ℝ)(H:I→ℕ)(Hmax:ℕ)(σ K:ℝ)(sp:0<σ)(su:σ≤1)(kp:0≤K)
      (pos:∀i∈F,0≤b i)(sum:(∑i∈F,b i)=1)(hmax:∀i∈F,H i≤Hmax)
      (support:∀j∈F,σ≤gain x F b j)(rates:∀j∈F,price x F b H j≤K*gain x F b j)
      (child:∀i∈F,MarkTree x q B m (F.erase i) (H i)):
      MarkTree x q B m F (length q B m σ K Hmax)
  | extend {F L}(cert:MarkTree x q B m F L){L':ℕ}(en:L≤L'):MarkTree x q B m F L'

omit [DecidableEq I] in
lemma sampledLedger (x:I→E) (B:ℝ) (F:Finset I) (b:I→ℝ) (H:I→ℕ)
    (pos:∀i∈F,0≤b i) (sum:(∑i∈F,b i)=1) (clock:ℕ→ℕ)(order:Monotone clock) (a T Hmax N:ℕ) (room:a+N+Hmax≤T) (hmax:∀i∈F,H i≤Hmax)
    {V τ:ℝ} (peak:∀s,a≤s→s≤T→V≤∑i∈F,b i*⟪point x B (clock s),x i⟫)
    (ret:∀i∈F,∀s,a≤s→s+H i≤T→∃v,clock s≤v ∧ v≤clock (s+H i) ∧ ⟪point x B v,x i⟫≤τ):
    (N:ℝ)*(V-τ)≤∑j,price x F b H j*(coeff x B (clock T) j-coeff x B (clock a) j):=by
  let M:=fun j k=>coeff x B (clock k) j
  let A:=fun t i j=>b i*negGram x j i*(M j (a+t+H i)-M j (a+t))
  have one(t)(tN:t<N):V-τ≤∑i∈F,∑j,A t i j:=by
    have each(i)(iF:i∈F):b i*⟪point x B (clock (a+t)),x i⟫≤b i*τ+∑j,A t i j:=by
      obtain ⟨v,sv,ve,hot⟩:=ret i iF (a+t) (Nat.le_add_right _ _) (by have :=hmax i iF;omega)
      have p:=mul_le_mul_of_nonneg_left (one_read x B sv ve i hot) (pos i iF)
      simpa only [mul_add,Finset.mul_sum,A,M,mul_assoc] using p
    have z:=Finset.sum_le_sum (s:=F) (fun i hi=>each i hi)
    rw [Finset.sum_add_distrib,←Finset.sum_mul,sum,one_mul] at z
    linarith only [z,peak (a+t) (Nat.le_add_right _ _) (by omega)]
  have all:=Finset.sum_le_sum (s:=Finset.range N) (fun t ht=>one t (Finset.mem_range.mp ht))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at all
  rw [Finset.sum_comm] at all
  apply all.trans
  have swap:(∑j,price x F b H j*(M j T-M j a))=∑i∈F,∑j,b i*negGram x j i*((H i:ℝ)*(M j T-M j a)):=by
    simp only [price,Finset.sum_mul];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring
  change _≤∑j,price x F b H j*(M j T-M j a);rw [swap]
  apply Finset.sum_le_sum;intro i hi;rw [Finset.sum_comm];apply Finset.sum_le_sum;intro j _
  dsimp only [A];rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (LogisticCone.sliding (M j) ((coeff_mono x B j).comp order) a T N (H i) (by have :=hmax i hi;omega))
    (mul_nonneg (pos i hi) (le_max_left ..))

lemma markedStage (x:I→E) {B θ q σ K m S:ℝ} (bp:0<B) (qh:1≤q) (tp:0<θ) (sp:0<σ) (su:σ≤1) (kp:0≤K) (mp:0<m) (capS:0≤S)
    (F:Finset I) (b:I→ℝ) (H:I→ℕ) (Hmax:ℕ) (pos:∀i∈F,0≤b i) (sum:(∑i∈F,b i)=1) (hmax:∀i∈F,H i≤Hmax)
    (rad:∀i,‖x i‖≤1) (support:∀j∈F,σ≤gain x F b j) (rates:∀j∈F,price x F b H j≤K*gain x F b j)
    (clock:ℕ→ℕ)(cm:StrictMono clock) {a T:ℕ} (feas:∀i∈F,0≤⟪point x B (clock a),x i⟫) (live:∀v,clock a≤v→v<clock T→m≤∑i,weight x B v i)
    (cold:∀v,clock a≤v→v<clock T→∀j∉F,weight x B v j≤θ) (top:total x B (clock T)≤S)
    (heat:-Real.log θ≤q) (dust:(Fintype.card I:ℝ)*clock T*θ≤q/B) (logs:Real.log (1+S*B)≤q)
    (visits:∀i∈F,∀s,a≤s→s+H i≤T→∃v,clock s≤v ∧ v≤clock (s+H i) ∧ θ≤weight x B v i):
    T<a+length q B m σ K Hmax:=by
  classical
  let Q:=q/B
  let W:=⌈8*Q/(σ*m)⌉₊
  let J:=LogisticSimplex.scales q
  let L:=3*Hmax+⌈4*K⌉₊+1
  let P:=fun k=>account x B F b (clock k)
  let M:=fun j:ℕ=>P (a+W+j*L)-P a
  have qp:=zero_lt_one.trans_le qh
  have Qp:0<Q:=div_pos qp bp
  have mon:Monotone P:=(account_mono x B F b).comp cm.monotone
  have mono:Monotone M:=fun _ _ ab=>sub_le_sub_right (mon (Nat.add_le_add_left (Nat.mul_le_mul_right L ab) _)) _
  by_contra! room
  change a+(W+J*L)≤T at room
  have aw:a+W≤T:=by omega
  have first:4*Q≤M 0:=by
    have span(k:ℕ):clock a+k≤clock (a+k):=by
      induction k with
      | zero=>simp
      | succ k ih=>have z:=cm (show a+k<a+(k+1) by omega);omega
    have near:=span W
    have phys:=LocalFaceMass.tick_mass x (clock a) W (fun v vW=>live _ (Nat.le_add_right _ _) (lt_of_lt_of_le (Nat.add_lt_add_left vW _) (near.trans (cm.monotone aw))))
    have steps:=phys.trans (sub_le_sub_right (total_mono x B near) _)
    have paid:=loss x B F b pos sum rad (cm.monotone (Nat.le_add_right a W)) (cm.monotone aw) tp.le sp.le su support
      (fun v av vt=>cold v av (vt.trans_le (cm.monotone aw))) feas
    have bill:8*Q≤W*(σ*m):=(div_le_iff₀ (mul_pos sp mp)).mp (Nat.le_ceil _)
    simp only [M,Nat.zero_mul,Nat.add_zero,P];change _≤Q at dust
    nlinarith only [paid.1,mul_le_mul_of_nonneg_left steps sp.le,bill,dust,Qp]
  have cap:S<2^J*(4*Q):=LogisticSimplex.dyadic qh capS bp (by dsimp [Q];linarith only [div_le_div_of_nonneg_right qh bp.le,Qp]) logs
  have positive:0≤P a:=Finset.sum_nonneg (fun j _=>mul_nonneg (coeff_nonneg ..) (le_max_left ..))
  have slow:∃j<J,M (j+1)<2*M j:=by
    by_contra! fast
    have rise(k:ℕ)(hk:k≤J):2^k*(4*Q)≤M k:=by
      induction k with
      | zero=>simpa using first
      | succ i ih=>rw [pow_succ];nlinarith only [ih (by omega),fast i (by omega)]
    have z:=rise J le_rfl
    have end':P (a+W+J*L)≤S:=(account_le x B F b pos sum rad _).trans ((total_mono x B (cm.monotone (by omega:a+W+J*L≤T))).trans top)
    dsimp only [M] at z;linarith only [positive,cap,z,end']
  obtain ⟨j,jJ,cheap⟩:=slow
  let s:=a+W+j*L
  let e:=a+W+(j+1)*L
  have ls:e=s+L:=by dsimp only [s,e];rw [Nat.add_mul,one_mul];omega
  have as':a≤s:=by dsimp [s];omega
  have se:s≤e:=ls ▸ Nat.le_add_right _ _
  have eT:e≤T:=by change a+W+(j+1)*L≤T;exact (Nat.add_le_add_left (Nat.mul_le_mul_right L jJ) _).trans (by omega)
  have Z:4*Q≤M j:=first.trans (mono (Nat.zero_le _))
  have peak(v)(sv:s≤v)(ve:v≤e):M j-Q≤∑i∈F,b i*⟪point x B (clock v),x i⟫:=by
    have g:=loss x B F b pos sum rad (cm.monotone (as'.trans sv)) (cm.monotone (ve.trans eT)) tp.le sp.le su support
      (fun k ak kv=>cold k ak (kv.trans_le (cm.monotone (ve.trans eT)))) feas
    change _≤Q at dust
    change P s-P a-Q≤_;linarith only [g.2,dust,mon sv]
  let N:=L-Hmax
  have fit:s+N+Hmax≤e:=by dsimp only [N,L] at *;omega
  have times:=sampledLedger x B F b H pos sum clock cm.monotone s e Hmax N fit hmax peak (τ:=Q) (by
    intro i hi v sv ve
    obtain ⟨u,vu,ue,hot⟩:=visits i hi v (as'.trans sv) (ve.trans eT)
    exact ⟨u,vu,ue,(LocalFaceMass.hot_score x bp tp hot).trans (div_le_div_of_nonneg_right heat bp.le)⟩)
  have cost:=pay x B F b H pos sum rad (cm.monotone se) le_rfl hmax kp tp.le rates (fun v sv ve=>cold v ((cm.monotone as').trans sv) (ve.trans_le (cm.monotone eT)))
  have D:(Fintype.card I:ℝ)*clock e*θ≤Q:=by apply le_trans _ dust;gcongr;exact cm.monotone eT
  have pcap:P e-P s≤M j:=by change P e-P a<2*(P s-P a) at cheap;change _≤P s-P a;linarith only [cheap]
  have NN:4*K+Hmax<N:=by
    have exact':N=2*Hmax+⌈4*K⌉₊+1:=by dsimp [N,L];omega
    rw [exact'];push_cast;linarith only [Nat.le_ceil (4*K),(Nat.cast_nonneg Hmax:0≤(Hmax:ℝ))]
  have mp':0<M j:=by linarith only [Z,Qp]
  have paid:(N:ℝ)*(M j-Q-Q)≤K*M j+(Hmax:ℝ)*Q:=by
    apply times.trans;apply cost.trans
    exact add_le_add (mul_le_mul_of_nonneg_left pcap kp) (mul_le_mul_of_nonneg_left D (Nat.cast_nonneg _))
  nlinarith only [paid,mul_le_mul_of_nonneg_left Z (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_left Z (Nat.cast_nonneg Hmax),mul_lt_mul_of_pos_right NN mp',
    mul_nonneg kp mp'.le,mul_nonneg (Nat.cast_nonneg Hmax) mp'.le]

lemma markedDeny (x:I→E){B θ q S m:ℝ}(bp:0<B)(qh:1≤q)(tp:0<θ)(mp:0<m)(rad:∀i,‖x i‖≤1)
    (T:ℕ)(live:∀t<T,m≤∑i,weight x B t i)(cap:total x B T≤S)(heat:-Real.log θ≤q)
    (dust:(Fintype.card I:ℝ)*T*θ≤q/B)(logs:Real.log (1+S*B)≤q)(tiny:(Fintype.card I:ℝ)*θ<m)
    (clock:ℕ→ℕ)(cm:StrictMono clock)(Z:ℕ)(last:clock Z≤T)(feas:∀k<Z,∀i,0≤⟪point x B (clock k),x i⟫)
    {F:Finset I}{L:ℕ}(tree:MarkTree x q B m F L):
    ∀a,a+L≤Z → (∀t,clock a≤t → t<clock (a+L) → ∀j∉F,weight x B t j≤θ) → False:=by
  have sp:0≤S:=(Finset.sum_nonneg (s:=Finset.univ) (fun i _=>coeff_nonneg x B T i)).trans cap
  induction tree with
  | empty=>
    intro a lim cold
    have f:=cm (Nat.lt_succ_self a)
    have all:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>cold (clock a) le_rfl f j (Finset.notMem_empty _))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at all
    exact (not_le_of_gt tiny) ((live _ (f.trans_le ((cm.monotone lim).trans last))).trans all)
  | extend _ en ih=>
    intro a fit cold
    exact ih a (by omega) (fun v va vl=>cold v va (vl.trans_le (cm.monotone (Nat.add_le_add_left en a))))
  | layer F b H Hmax σ K sig su kp pos sum hmax support rates _ ih=>
    intro a fit cold
    let e:=a+length q B m σ K Hmax
    have ez:e≤Z:=fit
    have eT:clock e≤T:=(cm.monotone ez).trans last
    have ae:a<e:=by
      have qp:=zero_lt_one.trans_le qh
      have h:=Nat.ceil_pos.mpr (show 0<8*(q/B)/(σ*m) by positivity)
      dsimp only [e,length];omega
    have bad(i)(hi:i∈F)(s)(as':a≤s)(end':s+H i≤e):∃v,clock s≤v ∧ v≤clock (s+H i) ∧ θ≤weight x B v i:=by
      by_contra! missed
      apply ih i hi s (end'.trans ez)
      intro t st endt j out
      by_cases eq:j=i
      · subst j;exact (missed t st endt.le).le
      · exact cold t ((cm.monotone as').trans st) (endt.trans_le (cm.monotone end')) j (fun hj=>out (Finset.mem_erase.mpr ⟨eq,hj⟩))
    have result:=markedStage x bp qh tp sig su kp mp sp F b H Hmax pos sum hmax rad support rates clock cm
      (fun i _=>feas a (ae.trans_le ez) i) (fun t _ ht=>live t (ht.trans_le eT)) cold ((total_mono x B eT).trans cap) heat
      (by apply le_trans _ dust;gcongr) logs bad
    exact (lt_irrefl e) result

lemma sample (S:Finset ℕ)(T:ℕ)(inside:∀s∈S,s<T):
    ∃c:ℕ→ℕ,StrictMono c ∧ c S.card=T ∧ ∀k<S.card,c k∈S:=by
  let c:=fun k:ℕ=>if h:k<S.card then S.orderEmbOfFin rfl ⟨k,h⟩ else T+(k-S.card)
  have pre(k)(h:k<S.card):c k∈S:=by dsimp only [c];simp only [h,↓reduceDIte];exact Finset.orderEmbOfFin_mem ..
  have inc:StrictMono c:=by
    apply strictMono_nat_of_lt_succ
    intro k
    by_cases h:k+1<S.card
    · have hk:k<S.card:=by omega
      dsimp only [c];simp only [hk,h,↓reduceDIte]
      exact (S.orderEmbOfFin rfl).strictMono (show (⟨k,hk⟩:Fin S.card)<⟨k+1,h⟩ from Nat.lt_succ_self _)
    · by_cases hk:k<S.card
      · have prev:=inside _ (pre k hk)
        change c k<(if _:_ then _ else _);simp only [h,↓reduceDIte];omega
      · dsimp only [c];simp only [h,hk,↓reduceDIte];omega
  refine ⟨c,inc,?_,pre⟩
  dsimp only [c];simp

lemma fullTree (x:I→E){B θ q S m:ℝ}(bp:0<B)(qh:1≤q)(tp:0<θ)(mp:0<m)(rad:∀i,‖x i‖≤1)
    (T:ℕ)(live:∀t<T,m≤∑i,weight x B t i)(cap:total x B T≤S)(heat:-Real.log θ≤q)
    (dust:(Fintype.card I:ℝ)*T*θ≤q/B)(logs:Real.log (1+S*B)≤q)(tiny:(Fintype.card I:ℝ)*θ<m)
    {L:ℕ}(tree:MarkTree x q B m Finset.univ L):
    (T:ℝ)<L+2*S:=by
  classical
  let good:=fun t=>∀i,0≤⟪point x B t,x i⟫
  let G:=(Finset.range T).filter good
  obtain ⟨c,cm,ce,inside⟩:=sample G T (fun _ h=>Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have len:G.card<L:=by
    by_contra! fits
    apply markedDeny x bp qh tp mp rad T live cap heat dust logs tiny c cm G.card ce.le
      (fun k kk=>(Finset.mem_filter.mp (inside k kk)).2) tree 0 (by simpa only [Nat.zero_add] using fits)
    intro v _ _ j no;exact False.elim (no (Finset.mem_univ j))
  have bill(k):((Finset.range k).filter (fun t=>¬good t)).card≤2*total x B k:=by
    induction k with
    | zero=>simp [total,coeff]
    | succ k ih=>
      rw [Finset.range_add_one,Finset.filter_insert,total_succ]
      by_cases bad:¬good k
      · have out:k∉(Finset.range k).filter (fun t=>¬good t):=by simp
        simp [bad,Finset.card_insert_of_notMem out]
        have b:=LocalFaceMass.missedScore x Finset.univ bp k (by simpa only [Finset.mem_univ,true_implies] using bad)
        rw [total_succ] at b;linarith only [ih,b]
      · simp only [bad,↓reduceIte]
        linarith only [ih,Finset.sum_nonneg (s:=Finset.univ) (fun i _=>(show 0≤weight x B k i from Real.sigmoid_nonneg _))]
  have eq:G.card+((Finset.range T).filter (fun t=>¬good t)).card=T:=by
    simpa only [G,Finset.card_range] using Finset.card_filter_add_card_filter_not (s:=Finset.range T) good
  have z:=Nat.cast_lt (α:=ℝ).mpr len
  have e: (G.card:ℝ)+(((Finset.range T).filter (fun t=>¬good t)).card:ℝ)=T:=by exact_mod_cast eq
  linarith only [e,z,bill T,cap]

end

end WeightedReturn

end LongTails.Proofs.SeparableLogisticMarked
