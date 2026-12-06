import LongTails.Proofs.SeparableLogisticOneLink.Boundary

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
open SeparableLogisticPivotClock (Tick)
open OneLinkMotion (lastTime)
open OneLinkFamily (Used)
variable {K P J:ℕ}
noncomputable section
lemma noMain {b t:ℕ} (k:Fin K)
    (place:(∃i:Fin P,t=coreDate J b k (.pair i true)) ∨ ∃d:Fin 4,t=lastTime (P:=P) (J:=J) b k d):
    auxAt (K:=K) (P:=P) (J:=J) b t=none:=by
  rcases place with ⟨i,rfl⟩|⟨d,rfl⟩
  · exact noneLeft b k i
  · exact noneTail b k d d.isLt
lemma mainOld (N:ℤ) {b t:ℕ} (k:Fin K) (pp:0<P) (jp:0<J)
    (place:(∃i:Fin P,t=coreDate J b k (.pair i true)) ∨ ∃d:Fin 4,t=lastTime (P:=P) (J:=J) b k d):
    ∃o:Tick K P,atOld (J:=J) N b t=some o ∧ (o=.third k ↔ t=coreDate J b k (.third:SeparableLogisticMixedPivots.Gate P)):=by
  have third:=oldCore (P:=P) N jp b k SeparableLogisticMixedPivots.Gate.third
  have unique {t:ℕ} {o:Tick K P} (on:atOld (J:=J) N b t=some o) (back:o=.third k→t=coreDate J b k (.third:SeparableLogisticMixedPivots.Gate P)):
      ∃o:Tick K P,atOld (J:=J) N b t=some o ∧ (o=.third k ↔ t=coreDate J b k (.third:SeparableLogisticMixedPivots.Gate P)):=by
    refine ⟨o,on,back,fun eq=>?_⟩;rw [eq] at on;exact Option.some.inj (on.symm.trans third)
  rcases place with ⟨i,rfl⟩|⟨d,rfl⟩
  · apply unique (oldCore N jp b k (.pair i true));intro h;contradiction
  · fin_cases d
    · rw [←OneLinkPhysical.lastRight b k pp];apply unique (oldCore N jp b k (.pair ⟨0,pp⟩ false));intro h;contradiction
    · rw [←(OneLinkMotion.tailDates (P:=P) b k).1];apply unique (oldCore N jp b k .initial);intro h;contradiction
    · rw [←(OneLinkMotion.tailDates (P:=P) b k).2];apply unique third;intro _;rfl
    · apply unique (OneLinkMotion.oldHot N b k jp);intro h;contradiction

lemma origAux {b:ℕ} {t:Fin (total b K P J)} {k:Fin K} {i:Fin P} {j:Fin J} {s:Bool}
    (on:auxAt (K:=K) (P:=P) (J:=J) b t=some (k,i,j,s)):t.val=auxDate b k i j s:=by
  by_cases h:t.val≤b
  · rw [noneBurn h] at on;contradiction
  obtain ⟨k',hk⟩:=coverage b t (by omega)
  rcases hk with ⟨i',⟨j',s',eq⟩|eq⟩|⟨d,eq⟩
  · rw [eq,decodeAux] at on;cases on;exact eq
  · rw [eq,noneLeft] at on;contradiction
  · rw [eq] at on;erw [noneTail _ _ _ d.isLt] at on;contradiction

lemma origMark (N m:ℤ) (b:ℕ) (t:Fin (total b K P J)) (i:Fin 5):
    (label (K:=K) (P:=P) (J:=J) N m b t i=.half →t.val=0) ∧
    ∀p,label (K:=K) (P:=P) (J:=J) N m b t i=.gate p →address b p=(t.val,i) ∧ Used p:=by
  let o:=atOld (K:=K) (P:=P) (J:=J) N b t
  by_cases low:i.val<3
  · let l:Fin 3:=⟨_,low⟩
    have li:l.castLE (by decide)=i:=rfl
    cases a:o with
    | none => simp [label,low,show atOld (K:=K) (P:=P) (J:=J) N b t=none from a]
    | some tick =>
      have on:atOld (J:=J) N b t=some tick:=a
      cases act:SeparableLogisticPivotActions.read N tick l with
      | half =>
        have mark:label (K:=K) (P:=P) (J:=J) N m b t i=.half:=by simp [label,low,on,show SeparableLogisticPivotActions.read N tick ⟨i.val,low⟩=.half from act,Mark.ofCore]
        rw [mark];exact ⟨fun _=>oldHalf on act,by simp⟩
      | saturated s =>
        have mark:label (K:=K) (P:=P) (J:=J) N m b t i=.sat s:=by simp [label,low,on,show SeparableLogisticPivotActions.read N tick ⟨i.val,low⟩=.saturated s from act,Mark.ofCore]
        simp [mark]
      | pivot k g =>
        have mark:label (K:=K) (P:=P) (J:=J) N m b t i=.gate (.core k g):=by simp [label,low,on,show SeparableLogisticPivotActions.read N tick ⟨i.val,low⟩=.pivot k g from act,Mark.ofCore]
        simp [mark,oldPivotAddr on act,li,Used]
  · cases ax:auxAt (K:=K) (P:=P) (J:=J) b t with
    | some p =>
      obtain ⟨k,i',j,s⟩:=p
      have eq:=origAux ax
      have ii:i=3 ∨ i=4:=by have :=i.isLt;omega
      rcases ii with rfl|rfl <;> cases s <;> simp [label,ax,address,eq.symm,Used,ExpandedClock.rankRow_rank]
    | none =>
      cases a:o with
      | none=>simp [label,low,ax,show atOld (K:=K) (P:=P) (J:=J) N b t=none from a]
      | some tick=>
        have on:atOld (J:=J) N b t=some tick:=a
        cases tick with
        | start=>
          have zero:=oldHalf (l:=0) on rfl
          constructor
          · exact fun _=>zero
          · simp [label,low,ax,on]
        | third k=>
          have eq:=oldPivotAddr (l:=2) on (k:=k) (a:=.third) rfl
          have date:coreDate J b k (.third:SeparableLogisticMixedPivots.Gate P)=t.val:=congrArg Prod.fst eq
          have ii:i=3 ∨ i=4:=by have :=i.isLt;omega
          rcases ii with rfl|rfl <;> simp [label,ax,on,address,date,Used]
        | burn v => simp [label,low,ax,on]
        | hot k => simp [label,low,ax,on]
        | initial k => simp [label,low,ax,on]
        | pair k i s => simp [label,low,ax,on]
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits
open SeparableLogisticPivotClock (Tick)
variable {K P J:ℕ}
noncomputable section
lemma someOldFires (N m:ℤ) (b t:ℕ) (o:Tick K P) (on:atOld (J:=J) N b t=some o):
    ∃i:Fin 5,label (K:=K) (P:=P) (J:=J) N m b t i≠.sat false:=by
  cases o with
  | start => exact ⟨0,by simp [label,on,Mark.ofCore,SeparableLogisticPivotActions.read]⟩
  | burn s =>
    by_cases h:s.t=1
    · exact ⟨2,by simp [label,on,h,Mark.ofCore,SeparableLogisticPivotActions.read]⟩
    · exact ⟨0,by simp [label,on,h,Mark.ofCore,SeparableLogisticPivotActions.read]⟩
  | pair k i s =>
    cases s
    · exact ⟨1,by simp [label,on,Mark.ofCore,SeparableLogisticPivotActions.read]⟩
    · exact ⟨0,by simp [label,on,Mark.ofCore,SeparableLogisticPivotActions.read]⟩
  | initial k => exact ⟨0,by simp [label,on,Mark.ofCore,SeparableLogisticPivotActions.read]⟩
  | third k => exact ⟨1,by simp [label,on,Mark.ofCore,SeparableLogisticPivotActions.read]⟩
  | hot k => exact ⟨0,by simp [label,on,Mark.ofCore,SeparableLogisticPivotActions.read]⟩
lemma active (N m:ℤ) (b:ℕ) (jp:0<J) (pp:0<P) (t:Fin (total b K P J)):
    ∃i:Fin 5,label (K:=K) (P:=P) (J:=J) N m b t i≠.sat false:=by
  by_cases h:t.val≤b
  · rcases Nat.eq_zero_or_pos t.val with eq|pos
    · rw [eq];exact someOldFires N m b 0 .start (OneLinkMotion.start_old N b jp)
    · obtain ⟨d,eq⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
      rw [eq];apply someOldFires N m b _ _ (OneLinkMotion.burning_old N (by omega:d<b) jp)
  obtain ⟨k,q⟩:=coverage b t (by omega)
  rcases q with ⟨i,⟨j,p,eq⟩|left⟩|tail
  · rw [eq];cases p
    · exact ⟨4,by simp [label,decodeAux]⟩
    · exact ⟨3,by simp [label,decodeAux]⟩
  · obtain ⟨o,on,_⟩:=mainOld N k pp jp (Or.inl ⟨i,left⟩);exact someOldFires N m b _ o on
  · obtain ⟨o,on,_⟩:=mainOld N k pp jp (Or.inr tail);exact someOldFires N m b _ o on
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkVisits

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkVisits (label atOld auxAt address coreDate auxDate)
open OneLinkMotion (multiplierIndex lastTime)
open SeparableLogisticPivotClock (Tick)
open SeparableLogisticThreeSampleTime (epochs pairs)
variable {c j B:ℝ}
noncomputable section
def signed (θ v:ℝ) (h:Bool):Prop:=if h then v≤ -θ else θ≤v
lemma microSigns (D:Design c j) (x:X D.δ D.N j)
    (hot:ThermalResolution.heat (resolution D.N j)≤B)
    (M:Matches x D.r c B (multiplierIndex D.N j) D.burn)
    (k:Fin (epochs D.δ)) (i:Fin (pairs D.δ 16384)) (a:Fin (sweepLength j)) (s:Bool)
    (l:Fin 5) (h:Bool):
    let t:=auxDate D.burn k i a s
    let m:=multiplierIndex D.N j
    label (K:=epochs D.δ) (P:=pairs D.δ 16384) (J:=sweepLength j) D.N m D.burn t l=.sat h →
      signed (2/resolution D.N j) (score D.δ D.r j c D.N m D.burn x t l) h:=by
  intro t m tag
  have p:=microClear D x hot M k i a s
  let q:=score D.δ D.r j c D.N m D.burn x t
  let θ:=2/resolution D.N j
  have ax:=OneLinkVisits.decodeAux D.burn k i a s
  rcases OneLinkVisits.outPair D.N D.burn k i a s with ⟨on,_⟩|⟨before,_,on,_⟩
  · have s0:θ≤q 0:=p.1;have s1:θ≤q 1:=p.2.1 on;have s2:θ≤q 2:=p.2.2.1;have s3:θ≤q (if s then 4 else 3):=p.2.2.2
    fin_cases l <;> cases s <;> cases h <;> simp [t,label,on,ax] at tag <;> first | exact s0 | exact s1 | exact s2 | exact s3
  · have s0:θ≤q 0:=p.1;have s2:θ≤q 2:=p.2.2.1;have s3:θ≤q (if s then 4 else 3):=p.2.2.2
    fin_cases l <;> cases s <;> cases h <;> simp [t,label,on,ax,Mark.ofCore,SeparableLogisticPivotActions.read] at tag <;> first | exact s0 | exact s2 | exact s3

lemma mainSigns (D:Design c j) (x:X D.δ D.N j) (M:Matches x D.r c B (multiplierIndex D.N j) D.burn)
    (k:Fin (epochs D.δ)) (t:ℕ)
    (place:(∃i:Fin (pairs D.δ 16384),t=coreDate (sweepLength j) D.burn k (.pair i true)) ∨
       ∃d:Fin 4,t=lastTime (P:=pairs D.δ 16384) (J:=sweepLength j) D.burn k d)
    (l:Fin 5) (h:Bool):
    let m:=multiplierIndex D.N j
    label (K:=epochs D.δ) (P:=pairs D.δ 16384) (J:=sweepLength j) D.N m D.burn t l=.sat h →
      signed (2/resolution D.N j) (score D.δ D.r j c D.N m D.burn x t l) h:=by
  intro m mark
  let P:=pairs D.δ 16384
  let J:=sweepLength j
  let b:=D.burn
  let f:=score D.δ D.r j c D.N m b x t
  let θ:=2/resolution D.N j
  have jp0:0<j:=by linarith only [D.hw.sweep]
  have jp:0<J:=Nat.ceil_pos.mpr (by positivity)
  have pp:0<P:=Nat.ceil_pos.mpr (by positivity [D.hw.core.pos])
  have ax:=OneLinkVisits.noMain k place
  obtain ⟨o,on,iff'⟩:=OneLinkVisits.mainOld D.N k pp jp place
  have clear:=mainClear D x M k t place
  have reads:=physicalViews (m:=m) (b:=b) x D.hw t
  by_cases low:l.val<2
  · let i:Fin 2:=⟨l.val,low⟩
    have h3:l.val<3:=by omega
    have act:SeparableLogisticPivotActions.read D.N o (i.castLE (by decide))=.saturated h:=by
      simp only [label,dite_eq_left h3,on] at mark
      change Mark.ofCore (SeparableLogisticPivotActions.read D.N o (i.castLE (by decide)))=Mark.sat h at mark
      cases g:SeparableLogisticPivotActions.read D.N o (i.castLE (by decide)) <;> simp [g,Mark.ofCore] at mark
      rw [mark]
    exact sat01 D x M t i h o on act clear.1
  have missing (v:SeparableLogisticMixedBurn.State):o≠.burn v:=by
    intro bad
    rw [bad] at on
    rcases place with ⟨i,dt⟩|⟨d,dt⟩
    · rw [dt,OneLinkVisits.oldCore D.N jp b k (.pair i true)] at on;cases on
    · fin_cases d
      · rw [dt,←OneLinkPhysical.lastRight b k pp,OneLinkVisits.oldCore D.N jp b k (.pair ⟨0,pp⟩ false)] at on;cases on
      · rw [dt,←(OneLinkMotion.tailDates (P:=P) (J:=J) b k).1,OneLinkVisits.oldCore D.N jp b k .initial] at on;cases on
      · rw [dt,←(OneLinkMotion.tailDates (P:=P) (J:=J) b k).2,OneLinkVisits.oldCore D.N jp b k .third] at on;cases on
      · rw [dt,OneLinkMotion.oldHot D.N b k jp] at on;cases on
  have off:l=2 ∨ l=3 ∨ l=4:=by have z:=l.isLt;omega
  by_cases third:o=.third k
  · rw [third] at on
    rcases off with rfl|rfl|rfl <;> simp [label,on,ax,Mark.ofCore,SeparableLogisticPivotActions.read] at mark
  · have safe:=clear.2 (fun dt=>third (iff'.2 dt))
    have s2:θ≤f 2:=safe.2.2
    have s3:θ≤f 3:=reads.2.2.2.1.trans_ge safe.1
    have s4:θ≤f 4:=reads.2.2.2.2.trans_ge safe.2.1
    have hfalse:h=false:=by
      by_contra! bad
      have yes:h=true:=by cases h <;> simp_all
      rw [yes] at mark
      cases o with
      | burn v=>exact missing v rfl
      | pair k i s=>rcases off with rfl|rfl|rfl <;> cases s <;> simp [label,on,ax,Mark.ofCore,SeparableLogisticPivotActions.read] at mark
      | start | initial | third | hot =>rcases off with rfl|rfl|rfl <;> simp [label,on,ax,Mark.ofCore,SeparableLogisticPivotActions.read] at mark
    subst h
    rcases off with rfl|rfl|rfl
    · exact s2
    · exact s3
    · exact s4

lemma allSigns (D:Design c j) (x:X D.δ D.N j) (wide:(10:ℝ)^15≤j)
    (hot:ThermalResolution.heat (resolution D.N j)≤B)
    (M:Matches x D.r c B (multiplierIndex D.N j) D.burn)
    (t:Fin (OneLinkVisits.total D.burn (epochs D.δ) (pairs D.δ 16384) (sweepLength j))) (l:Fin 5) (h:Bool):
    let m:=multiplierIndex D.N j
    label (K:=epochs D.δ) (P:=pairs D.δ 16384) (J:=sweepLength j) D.N m D.burn t l=.sat h →
      signed (2/resolution D.N j) (score D.δ D.r j c D.N m D.burn x t l) h:=by
  intro m lab
  let w:=physical D.δ D.r D.N j x
  have jp:0<sweepLength j:=Nat.ceil_pos.mpr (by positivity [show 0<j by linarith only [wide]])
  by_cases e:t.val≤D.burn
  · rcases Nat.eq_zero_or_pos t.val with z|p
    · rw [z,OneLinkMotion.start_label D.N m D.burn jp] at lab;contradiction
    · obtain ⟨i,eq⟩:=Nat.exists_eq_succ_of_ne_zero p.ne'
      have hi:i<D.burn:=by omega
      have a:=OneLinkMotion.burn_dose w D.N m hi jp l
      rw [eq] at lab ⊢;rw [lab] at a
      have g:=burnMargin D x wide M i hi l
      change (if OneLinkMotion.burnWeights D.N m (OneLinkBurn.counter D.N m i) (Startup.integerState D.N i) l=1 then _ else _) at g
      cases h
      · change 0=_ at a
        change signed _ _ false
        rw [←a,ite_eq_right zero_ne_one] at g;exact g
      · change 1=_ at a
        rw [←a,ite_eq_left rfl] at g;exact g
  obtain ⟨k,hk⟩:=OneLinkVisits.coverage D.burn t (by omega)
  rcases hk with ⟨i,⟨a,s,dt⟩|dt⟩|⟨d,dt⟩
  · rw [dt] at lab ⊢;exact microSigns D x hot M k i a s l h lab
  · exact mainSigns D x M k t (Or.inl ⟨i,dt⟩) l h lab
  · exact mainSigns D x M k t (Or.inr ⟨d,dt⟩) l h lab
end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily

namespace LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
open OneLinkVisits (label address)
open OneLinkMotion (multiplierIndex)
open SeparableLogisticThreeSampleTime (epochs pairs)
variable {c j B:ℝ}
noncomputable section
lemma traceRows (D:Design c j) (x:X D.δ D.N j) (wide:(10:ℝ)^15≤j)
    (hot:ThermalResolution.heat (resolution D.N j)≤B)
    (M:Matches x D.r c B (multiplierIndex D.N j) D.burn) (real:ℕ→Fin 5→ℝ)
    (z0:∀i,real 0 i=0)
    (step:∀t<OneLinkVisits.total D.burn (epochs D.δ) (pairs D.δ 16384) (sweepLength j),∀i,
      real (t+1) i=real t i+∑a,Real.sigmoid (-(B*real t a))*matrix D.δ D.r D.N j c x a i) :
    let m:=multiplierIndex D.N j
    let T:=OneLinkVisits.total D.burn (epochs D.δ) (pairs D.δ 16384) (sweepLength j)
    let mark:=label (K:=epochs D.δ) (P:=pairs D.δ 16384) (J:=sweepLength j) D.N m D.burn
    ∀t<T,∀i,
      |real t i-score D.δ D.r j c D.N m D.burn x t i|≤1/resolution D.N j ∧
      (mark t i=.half → Real.sigmoid (-(B*real t i))=1/2) ∧
      (∀a,mark t i=.gate a → Real.sigmoid (-(B*real t i))=OneLink.weight (physical D.δ D.r D.N j x) a) ∧
      (∀h,mark t i=.sat h → if h then real t i≤ -(1/resolution D.N j) else 1/resolution D.N j≤real t i) :=by
  let m:=multiplierIndex D.N j
  let Q:=resolution D.N j
  let w:=physical D.δ D.r D.N j x
  let K:=epochs D.δ
  let P:=pairs D.δ 16384
  let J:=sweepLength j
  let T:=OneLinkVisits.total D.burn K P J
  let z:=score D.δ D.r j c D.N m D.burn x
  let mark:=label (K:=K) (P:=P) (J:=J) D.N m D.burn
  let tag:=fun t i=>(mark t i).tail
  let G:=matrix D.δ D.r D.N j c x
  let d:=1/Q
  let E:=ghost B d tag G z
  let q:=fun t i=>amount w (mark t i)
  have q4:4≤Q:=(hardware D.hw x).2.2.1
  have qp:0<Q:=by linarith only [q4]
  have qb:Q≤B:=ThermalResolution.above (by linarith only [q4]) hot
  have bp:0<B:=qp.trans_le qb
  have bound (t:ℕ) (ht:t<T) (i:Fin 5):|E t i|≤d:=by
    have s:=(ghost_bound bp.le d tag (matrix_unit D.hw x) z t i).trans (ThermalResolution.tail (by linarith only [q4]) hot ((Nat.cast_le.mpr ht.le).trans D.high))
    exact s.trans (one_div_le_one_div_of_le qp (by linarith only [qb,bp]:Q≤10*B))
  have proper (t:ℕ) (ht:t<T) (i:Fin 5) (u:tag t i=none):
      q t i=Real.sigmoid (-(B*(z t i+E t i))):=by
    cases eq:mark t i with
    | half=>
      have t0: t=0:=(OneLinkVisits.origMark D.N m D.burn ⟨t,ht⟩ i).1 eq
      change amount w (mark t i)=_;rw [eq,t0]
      have zer:z 0 i=0:=by simp [z,score]
      change 1/2=Real.sigmoid (-(B*(z 0 i+0)));simp [zer,Real.sigmoid_zero,one_div]
    | sat h=>change (mark t i).tail=none at u;rw [eq] at u;contradiction
    | gate p=>
      obtain ⟨eq',used⟩:=(OneLinkVisits.origMark D.N m D.burn ⟨t,ht⟩ i).2 p eq
      have F:=properSigmoid D x bp M p used
      dsimp only at F
      change Real.sigmoid (-(B*(z (address D.burn p).1 (address D.burn p).2+E (address D.burn p).1 (address D.burn p).2)))=_ at F
      rw [eq'] at F
      change amount w (mark t i)=_;rw [eq];exact F.symm
  have sat (t:ℕ) (ht:t<T) (i:Fin 5) (h:Bool) (u:tag t i=some h):
      q t i=(if h then 1 else 0) ∧ (if h then z t i+E t i≤ -d else d≤z t i+E t i):=by
    have eq:mark t i=.sat h:=by change (mark t i).tail=some h at u;cases ha:mark t i <;> simp_all [Mark.tail]
    refine ⟨by change amount w (mark t i)=_;rw [eq];rfl,?_⟩
    have s:=allSigns D x wide hot M ⟨t,ht⟩ i h eq
    have near:=abs_le.mp (bound t ht i)
    cases h
    · change 2/Q≤z t i at s;change d≤_;dsimp [d] at near ⊢
      simp only [div_eq_mul_inv,one_mul] at near s ⊢;linarith only [near.1,s]
    · change z t i≤ -(2/Q) at s;change _≤ -d;dsimp [d] at near ⊢
      simp only [div_eq_mul_inv,one_mul] at near s ⊢;linarith only [near.2,s]
  have replay:=corrected_run tag G z real q T (fun i=>by rw [z0];simp [z,score]) step
    (fun t _ i=>by simp [z,score,Finset.sum_range_succ];rfl) proper sat

  intro _ _ _ t ht i
  rw [replay t ht.le i]
  refine ⟨?_,?_,?_,?_⟩
  · change |z t i+E t i-z t i|≤d
    simpa using bound t ht i
  · intro lab
    change mark t i=.half at lab
    have h:=proper t ht i (by change (mark t i).tail=none;rw [lab];rfl)
    change amount w (mark t i)=_ at h
    rw [lab] at h
    exact h.symm
  · intro a lab
    change mark t i=.gate a at lab
    have h:=proper t ht i (by change (mark t i).tail=none;rw [lab];rfl)
    change amount w (mark t i)=_ at h
    rw [lab] at h
    exact h.symm
  · intro high lab
    change mark t i=.sat high at lab
    exact (sat t ht i high (by change (mark t i).tail=some high;rw [lab];rfl)).2

lemma sigmoidTrace (D:Design c j) (x:X D.δ D.N j) (wide:(10:ℝ)^15≤j)
    (hot:ThermalResolution.heat (resolution D.N j)≤B)
    (M:Matches x D.r c B (multiplierIndex D.N j) D.burn) (real:ℕ→Fin 5→ℝ)
    (z0:∀i,real 0 i=0)
    (step:∀t<OneLinkVisits.total D.burn (epochs D.δ) (pairs D.δ 16384) (sweepLength j),∀i,
      real (t+1) i=real t i+∑a,Real.sigmoid (-(B*real t a))*matrix D.δ D.r D.N j c x a i)
    {ε:ℝ} (gap:5*ε<1/resolution D.N j):
    ∀t<OneLinkVisits.total D.burn (epochs D.δ) (pairs D.δ 16384) (sweepLength j),∃i,5*ε<Real.sigmoid (-(B*real t i)):=by
  let m:=multiplierIndex D.N j
  let K:=epochs D.δ
  let P:=pairs D.δ 16384
  let J:=sweepLength j
  let mark:=label (K:=K) (P:=P) (J:=J) D.N m D.burn
  have q4:4≤resolution D.N j:=(hardware D.hw x).2.2.1
  have jp:0<J:=Nat.ceil_pos.mpr (by positivity [show 0<j by linarith only [wide]])
  have pp:0<P:=Nat.ceil_pos.mpr (by positivity [D.hw.core.pos])
  have bp:0<B:=(show 0<resolution D.N j by linarith only [q4]).trans_le
    (ThermalResolution.above (by linarith only [q4]) hot)
  intro t ht
  obtain ⟨i,act⟩:=OneLinkVisits.active D.N m D.burn jp pp ⟨t,ht⟩
  refine ⟨i,?_⟩
  have read:=(traceRows D x wide hot M real z0 step t ht i).2
  have half:5*ε<1/2:=gap.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith only [q4]))
  change mark t i≠.sat false at act
  cases eq:mark t i with
  | half => exact half.trans_eq (read.1 eq).symm
  | gate a => rw [read.2.1 a eq];exact gap.trans_le (minWeight D.hw x a).1
  | sat h =>
    cases h
    · exact False.elim (act eq)
    · have nr:real t i≤0:=(show real t i≤ -(1/resolution D.N j) from read.2.2 true eq).trans (by
        have q:0<resolution D.N j:=by linarith only [q4]
        exact neg_nonpos.mpr (one_div_pos.mpr q).le)
      have h:=Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le nr))
      rw [Real.sigmoid_zero] at h
      exact half.trans_le (by simpa only [one_div] using h)

end
end LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily
