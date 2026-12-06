import LongTails.Proofs.SeparableLogisticIntervals.Words
import LongTails.Proofs.SeparableLogisticIntervals.Packing
open scoped Classical
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section

lemma twoWords {X A B:Type*}[Fintype X][Fintype A][Fintype B][DecidableEq A][DecidableEq B]
    (f:X→A→ℕ)(h:X→B→ℕ)(C J:ℕ)(fc:∀x,(∑i,f x i)≤C)(hc:∀x,(∑i,h x i)≤J)
    (inj:∀x y,f x=f y→h x=h y→x=y):
    Fintype.card X≤(Fintype.card A+C).choose (Fintype.card A)*(Fintype.card B+J).choose (Fintype.card B):=by
  let map:=fun x=>(pack (f x) C (fc x),pack (h x) J (hc x))
  have im:Function.Injective map:=by
    intro x y eq
    apply inj x y
    · funext i;exact congrArg (fun w:((Finset.univ:Finset (Option A)).finsuppAntidiag C)=>w.val (some i)) (congrArg Prod.fst eq)
    · funext i;exact congrArg (fun w:((Finset.univ:Finset (Option B)).finsuppAntidiag J)=>w.val (some i)) (congrArg Prod.snd eq)
  have lim:=Fintype.card_le_of_injective map im
  simp only [Fintype.card_prod,Fintype.card_coe,Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ,Fintype.card_option] at lim
  rw [show Fintype.card A+1+C-1=Fintype.card A+C by omega,show Fintype.card B+1+J-1=Fintype.card B+J by omega] at lim
  simpa only [Nat.choose_symm_add] using lim
namespace Run
variable {E I:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][Fintype I]
variable (R:Run E I)

lemma decode {t:ℕ}(ht:t∈R.dates)(i:ℕ): record R.key R.dates t i=
    if (R.word t i).fee=0 then none else some (R.word t i):=by
  rcases (starts_le R.key ht i).lt_or_eq with lt|eq
  · rw [R.read i lt.ne]
    have fp:0<((feeOf (R.price (R.anchor t i) t)):ℝ):=(zero_lt_one.trans_le (R.price_one lt (R.member ht).1.le)).trans_le (roundFee (R.price_one lt (R.member ht).1.le)).1
    have pos:(R.key (R.anchor t i) t).fee≠0:=Nat.ne_of_gt (by exact_mod_cast fp)
    rw [ite_eq_right pos]
    change (if t=R.anchor t i then _ else _)=_
    rw [ite_eq_right (show t≠R.anchor t i from lt.ne')]
    rfl
  · rw [R.blank i eq,ite_eq_left (show (⟨0,0,0⟩:Label).fee=0 from rfl)]
    change (if t=R.anchor t i then _ else _)=_
    rw [ite_eq_left (show t=R.anchor t i from eq.symm)]

lemma cost {t v:ℕ}(ht:t∈R.dates)(hv:v∈R.dates){n:ℕ}
    (sameGap:∀i<n,R.gap t i=R.gap v i)
    (sameFee:∀i<n,(R.word t i).fee=(R.word v i).fee)
    (sameSlot:∀i<n,(R.word t i).slot=(R.word v i).slot):
    ∀i<n,record R.key R.dates t i=record R.key R.dates v i:=by
  have levels(i:ℕ)(lim:i<n):(R.word t i).level=(R.word v i).level:=by
    induction i with
    | zero=>
      have a:=sameGap 0 lim;have b:=R.le_prior ht 0;have c:=R.le_prior hv 0
      dsimp only [gap,prior] at a b c;omega
    | succ i ih=>
      have a:=sameGap (i+1) lim;have b:=R.le_prior ht (i+1);have c:=R.le_prior hv (i+1)
      have d:=ih (by omega)
      dsimp only [gap,prior] at a b c;omega
  intro i hi
  have eq:R.word t i=R.word v i:=by
    have l:=levels i hi;have f:=sameFee i hi;have s:=sameSlot i hi
    revert l f s
    generalize R.word t i=a;generalize R.word v i=b
    cases a;cases b;simp;tauto
  rw [R.decode ht,R.decode hv,eq]

lemma horizon :
    let n:=Fintype.card I
    R.dates.card≤(n+R.K).choose n*(n+64*⌈10/R.g^2⌉₊).choose n:=by
  intro n
  let f:=fun (t:R.dates)(i:Fin n)=>R.gap t i
  let h:=fun (t:R.dates)=>(fun i:Fin n=>(R.word t i).slot)
  let J:=64*⌈10/R.g^2⌉₊
  have fc(t:R.dates):(∑i,f t i)≤R.K:=by
    dsimp only [f];rw [Fin.sum_univ_eq_sum_range];have:=R.gaps t.property n;omega
  have hc(t:R.dates):(∑i,h t i)≤J:=by
    dsimp only [h];rw [Fin.sum_univ_eq_sum_range (fun i=>(R.word t i).slot) n]
    have ss:=Finset.sum_le_sum (s:=Finset.range n) (fun i _=>R.slots t.property i)
    rw [←Finset.mul_sum] at ss
    exact ss.trans (Nat.mul_le_mul_left 64 (R.fees t.property))
  have inj(t v:R.dates)(e:f t=f v)(d:h t=h v):t=v:=by
    apply Subtype.ext
    apply same_date R.key (R.done t.property) (R.done v.property)
    apply R.cost t.property v.property
    · intro i hi;exact congrFun e (⟨i,hi⟩:Fin n)
    · intro i hi;rw [←R.unprice t.property,←R.unprice v.property];exact congrArg recoverFee (congrFun d (⟨i,hi⟩:Fin n))
    · intro i hi;exact congrFun d (⟨i,hi⟩:Fin n)
  simpa [J,two_mul] using twoWords f h R.K J fc hc inj
end Run
end
end LongTails.Proofs.SeparableLogisticIntervals
