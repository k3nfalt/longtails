import LongTails.Proofs.SeparableLogisticGroupedStage

namespace LongTails.Proofs.SeparableLogisticGroupedStage

open scoped RealInnerProductSpace Classical
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticMarked
open LongTails.Proofs.SeparableLogisticMarked.WeightedReturn

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

inductive GroupTree (x:I→E)(q B m:ℝ):Finset I→ℕ→Prop where
  | empty:GroupTree x q B m ∅ 1
  | single (F:Finset I)(b:I→ℝ)(H:I→ℕ)(Hmax:ℕ)(σ K:ℝ)(sp:0<σ)(su:σ≤1)(kp:0≤K)
      (pos:∀i∈F,0≤b i)(sum:(∑i∈F,b i)=1)(hmax:∀i∈F,H i≤Hmax)
      (support:∀j∈F,σ≤gain x F b j)(rates:∀j∈F,price x F b H j≤K*gain x F b j)
      (child:∀i∈F,GroupTree x q B m (F.erase i) (H i)):
      GroupTree x q B m F (length q B m σ K Hmax)
  | pair (F:Finset I)(i j:I)(iF:i∈F)(b c u:I→ℝ)(H:I→ℕ)(Hmax:ℕ)(σ K:ℝ)(sp:0<σ)(su:σ≤1)(kp:0≤K)
      (bpos:∀k∈F,0≤b k)(cpos:∀k∈F,0≤c k)(bu:∀k∈F,b k≤u k)(cu:∀k∈F,c k≤u k)
      (bs:(∑k∈F,b k)=1)(cs:(∑k∈F,c k)=1)(us:(∑k∈F,u k)≤2)(hmax:∀k∈F,H k≤Hmax)
      (bj:b j=0)(ci:c i=0)(same:H i=H j)
      (supportb:∀k∈F,σ≤gain x F b k)(supportc:∀k∈F,σ≤gain x F c k)
      (ratesb:∀k∈F,price x F u H k≤K*gain x F b k)(ratesc:∀k∈F,price x F u H k≤K*gain x F c k)
      (child:∀k∈F,k≠i→k≠j→GroupTree x q B m (F.erase k) (H k))
      (both:GroupTree x q B m ((F.erase i).erase j) (H i)):
      GroupTree x q B m F (length q B m σ K Hmax)
  | extend {F L}(cert:GroupTree x q B m F L){L':ℕ}(en:L≤L'):GroupTree x q B m F L'

lemma groupDeny (x:I→E){B θ q S m:ℝ}(bp:0<B)(qh:1≤q)(tp:0<θ)(mp:0<m)(rad:∀i,‖x i‖≤1)
    (T:ℕ)(live:∀t<T,m≤∑i,weight x B t i)(cap:total x B T≤S)(heat:-Real.log θ≤q)
    (dust:(Fintype.card I:ℝ)*T*θ≤q/B)(logs:Real.log (1+S*B)≤q)(tiny:(Fintype.card I:ℝ)*θ<m)
    (clock:ℕ→ℕ)(cm:StrictMono clock)(Z:ℕ)(last:clock Z≤T)(feas:∀k<Z,∀i,0≤⟪point x B (clock k),x i⟫)
    {F:Finset I}{L:ℕ}(tree:GroupTree x q B m F L):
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
  | single F b H Hmax σ K sig su kp pos sum hmax support rates _ ih=>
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
  | pair F i j iF b c u H Hmax σ K sig su kp bpos cpos bu cu bs cs us hmax bj ci same supportb supportc ratesb ratesc _ _ ih ihb=>
    intro a fit cold
    let e:=a+length q B m σ K Hmax
    have ez:e≤Z:=fit
    have eT:clock e≤T:=(cm.monotone ez).trans last
    have ae:a<e:=by
      have qp:=zero_lt_one.trans_le qh
      have h:=Nat.ceil_pos.mpr (show 0<8*(q/B)/(σ*m) by positivity)
      dsimp only [e,length];omega
    have bad(k)(hk:k∈F)(ki:k≠i)(kj:k≠j)(s)(as':a≤s)(end':s+H k≤e):
        ∃v,clock s≤v ∧ v≤clock (s+H k) ∧ θ≤weight x B v k:=by
      by_contra! missed
      apply ih k hk ki kj s (end'.trans ez)
      intro t st endt l out
      by_cases eq:l=k
      · subst l;exact (missed t st endt.le).le
      · exact cold t ((cm.monotone as').trans st) (endt.trans_le (cm.monotone end')) l (fun hl=>out (Finset.mem_erase.mpr ⟨eq,hl⟩))
    have grp(s)(as':a≤s)(end':s+H i≤e):
        (∃v,clock s≤v ∧ v≤clock (s+H i) ∧ θ≤weight x B v i) ∨
        (∃v,clock s≤v ∧ v≤clock (s+H i) ∧ θ≤weight x B v j):=by
      by_contra! missed
      apply ihb s (end'.trans ez)
      intro t st endt l out
      by_cases eqi:l=i
      · subst l;exact (missed.1 t st endt.le).le
      · by_cases eqj:l=j
        · subst l;exact (missed.2 t st endt.le).le
        · exact cold t ((cm.monotone as').trans st) (endt.trans_le (cm.monotone end')) l
            (fun hl=>out (Finset.mem_erase.mpr ⟨eqj,Finset.mem_erase.mpr ⟨eqi,hl⟩⟩))
    have vis(s)(as':a≤s)(end':s+Hmax≤e):
        (∀k∈F,b k≠0→∃v,clock s≤v ∧ v≤clock (s+H k) ∧ θ≤weight x B v k) ∨
        (∀k∈F,c k≠0→∃v,clock s≤v ∧ v≤clock (s+H k) ∧ θ≤weight x B v k):=by
      have room(k)(kF:k∈F):s+H k≤e:=by have:=hmax k kF;omega
      rcases grp s as' (room i iF) with h|h
      · left;intro k kF nz
        by_cases ki:k=i
        · subst k;exact h
        · have kj:k≠j:=fun eq=>nz (by rw [eq];exact bj)
          exact bad k kF ki kj s as' (room k kF)
      · right;intro k kF nz
        by_cases kj:k=j
        · subst k;rw [same] at h;exact h
        · have ki:k≠i:=fun eq=>nz (by rw [eq];exact ci)
          exact bad k kF ki kj s as' (room k kF)
    have result:=groupedStage x bp qh tp sig su kp mp sp F b c u H Hmax bpos cpos bu cu bs cs us hmax rad
      supportb supportc ratesb ratesc clock cm
      (fun i _=>feas a (ae.trans_le ez) i) (fun t _ ht=>live t (ht.trans_le eT)) cold ((total_mono x B eT).trans cap) heat
      (by apply le_trans _ dust;gcongr) logs vis
    exact (lt_irrefl e) result

lemma groupTotal (x:I→E){B θ q S m:ℝ}(bp:0<B)(qh:1≤q)(tp:0<θ)(mp:0<m)(rad:∀i,‖x i‖≤1)
    (T:ℕ)(live:∀t<T,m≤∑i,weight x B t i)(cap:total x B T≤S)(heat:-Real.log θ≤q)
    (dust:(Fintype.card I:ℝ)*T*θ≤q/B)(logs:Real.log (1+S*B)≤q)(tiny:(Fintype.card I:ℝ)*θ<m)
    {L:ℕ}(tree:GroupTree x q B m Finset.univ L):
    (T:ℝ)<L+2*S:=by
  classical
  let good:=fun t=>∀i,0≤⟪point x B t,x i⟫
  let G:=(Finset.range T).filter good
  obtain ⟨c,cm,ce,inside⟩:=sample G T (fun _ h=>Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  have len:G.card<L:=by
    by_contra! fits
    apply groupDeny x bp qh tp mp rad T live cap heat dust logs tiny c cm G.card ce.le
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

end LongTails.Proofs.SeparableLogisticGroupedStage
