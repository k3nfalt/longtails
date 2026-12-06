import LongTails.Proofs.SeparableLogisticNestedPair.HiddenBlock
import LongTails.Proofs.SeparableLogisticNestedPair.CalendarBounds

namespace LongTails.Proofs.SeparableLogisticPairExtension.Dates

open SeparableLogisticNestedPair SeparableLogisticNestedPair.ExpandedClock
open SeparableLogisticPivotClock
noncomputable section

def time (b P J h : ℕ) := b+1+h+h/(2*J)+3*(h/(2*J)/(2*P))
def count (K P J : ℕ) := K*(2*P)*(2*J)

private lemma divStep {i d : ℕ} (dp : 0<d) : (i + 1) / d ≤ i / d + 1 := by
  suffices h : (i+1)/d < i/d+2 by omega
  apply (Nat.div_lt_iff_lt_mul dp).mpr
  have rem:=Nat.mod_lt i dp
  have eq:=Nat.div_add_mod' i d
  rw [Nat.add_mul]
  omega

lemma gap (b P J h : ℕ) (jp : 0<J) (pp : 0<P) :
    time b P J h+1≤time b P J (h+1) ∧ time b P J (h+1)≤time b P J h+5 := by
  have lo:=Nat.div_le_div_right (c:=2*J) (show h≤h+1 by omega)
  have lo':=Nat.div_le_div_right (c:=2*P) lo
  have hi:=divStep (i:=h) (by omega : 0<2*J)
  have hi':=(Nat.div_le_div_right (c:=2*P) hi).trans (divStep (i:=h/(2*J)) (by omega))
  unfold time
  omega

lemma origin (b P J : ℕ) : time b P J 0=b+1 := by simp [time]

private lemma digit (a b d : ℕ) (hb : b<d) : (a*d+b)/d=a := by
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hb,Nat.zero_add]

lemma endDate (b K P J : ℕ) (pp : 0<P) (jp : 0<J) :
    time b P J (count K P J)=horizon b K P J := by
  have a:=digit (K*(2*P)) 0 (2*J) (by omega)
  have d:=digit K 0 (2*P) (by omega)
  simp only [Nat.add_zero] at a d
  dsimp only [time,count,horizon,length,width,pairs,stride]
  rw [a,d]
  ring

lemma indexed (b K P J e s i : ℕ) (ep : e<K) (sp : s<2*P) (ip : i<2*J) :
    let h:=(e*(2*P)+s)*(2*J)+i
    let k:Fin K:=⟨K-1-e,by omega⟩
    let r:Fin (2*P):=⟨2*P-1-s,by omega⟩
    h<count K P J ∧ time b P J h=Model.edge (P:=P) J b k (r.val+1)+i := by
  intro h k r
  have a:=digit (e*(2*P)+s) i (2*J) ip
  have d:=digit e s (2*P) sp
  have es:=Nat.mul_le_mul_right (2*P) (show e+1≤K by omega)
  rw [Nat.add_mul,Nat.one_mul] at es
  have h0 : e*(2*P)+s+1≤K*(2*P) := by omega
  have bound:=Nat.mul_le_mul_right (2*J) h0
  rw [Nat.add_mul,Nat.one_mul] at bound
  constructor
  · dsimp only [h,count];omega
  · dsimp only [time,h,Model.edge,offset,width,pairs,stride,k,r]
    rw [a,d,show K-1-(K-1-e)=e by omega,show 2*P-(2*P-1-s+1)=s by omega]
    ring

lemma active {K P J : ℕ} (N : ℤ) (b h : ℕ) (ht : h<count K P J)
    (pp : 0<P) (jp : 0<J) :
    ∃ (t : Fin (horizon b K P J)) (k : Fin K) (s : Fin (2*P)) (j : Fin J) (side : Bool),
      t.val=time b P J h ∧ visitAt N b t=.aux k s j side := by
  let e:=h/(2*J)/(2*P)
  let g:=h/(2*J)%(2*P)
  let i:=h%(2*J)
  have gsmall : g<2*P:=Nat.mod_lt _ (by omega)
  have ismall : i<2*J:=Nat.mod_lt _ (by omega)
  have e1:=Nat.div_add_mod' h (2*J)
  have e2:=Nat.div_add_mod' (h/(2*J)) (2*P)
  have split : (e*(2*P)+g)*(2*J)+i=h := by rw [show e*(2*P)+g=h/(2*J) from e2];exact e1
  have ep:e<K := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*P)).mpr
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<2*J)).mpr ht
  have kpos:0<K:=(Nat.zero_le e).trans_lt ep
  let k:Fin K:=⟨K-1-e,(Nat.sub_le _ _).trans_lt (by omega)⟩
  let s:Fin (2*P):=⟨2*P-1-g,by omega⟩
  let j:Fin J:=⟨J-1-i/2,by omega⟩
  have pos:= (indexed b K P J e g i ep gsmall ismall).2
  rw [split] at pos
  change time b P J h=Model.edge (P:=P) J b k (s.val+1)+i at pos
  have dates:=Model.sweepDates b k s j
  by_cases ev : i%2=0
  · refine ⟨date b k s (microSlot j false),k,s,j,false,?_,locateMicro ..⟩
    rw [dates.1,pos];dsimp only [Model.sweepTime,j];omega
  · refine ⟨date b k s (microSlot j true),k,s,j,true,?_,locateMicro ..⟩
    rw [←dates.2.1,dates.1,pos];dsimp only [Model.sweepTime,j];omega

end

end LongTails.Proofs.SeparableLogisticPairExtension.Dates

namespace LongTails.Proofs.SeparableLogisticPairExtension.Dates

open SeparableLogisticNestedPair SeparableLogisticNestedPair.ExpandedClock
open SeparableLogisticMixedPivots (lower)
noncomputable section

variable {K P J : ℕ} {w : Model K P J} {τ t : ℝ}

def cumulative (w : Model K P J) (N : ℤ) (b j : ℕ) :=
  ∑i,w.coefficients N b j i

def total (w : Model K P J) (N : ℤ) (b j : ℕ) :=
  ∑i,w.amount (w.calendarMark N b j i)

lemma cumulative_step (w : Model K P J) (N : ℤ) (b j : ℕ) :
    cumulative w N b (j+1)=cumulative w N b j+total w N b j := by
  simp [cumulative,total,Model.coefficients,Finset.sum_add_distrib]

lemma window (W : Model.Windows w τ t) (N : ℤ) (b j : ℕ) :
    0≤total w N b j ∧ total w N b j≤5 := by
  have unit (i : Fin 5) : w.amount (w.calendarMark N b j i)∈Set.Icc (0:ℝ) 1 := by
    cases w.calendarMark N b j i with
    | half => norm_num [Model.amount,Set.mem_Icc]
    | sat hot => cases hot <;> norm_num [Model.amount,Set.mem_Icc]
    | gate p =>
      have low:=Model.all_weights W p
      have pos:=mul_pos W.bp W.positive
      exact ⟨(by change 0≤w.weight p;linarith only [low.1,pos]),low.2.trans (by norm_num)⟩
  refine ⟨Finset.sum_nonneg (fun i _=>(unit i).1),?_⟩
  calc
    _ ≤ ∑ _ : Fin 5, (1:ℝ) := Finset.sum_le_sum fun i _=>(unit i).2
    _ = 5 := by norm_num


lemma atStart (W : Model.Windows w τ t) (N : ℤ) (b h : ℕ) (ht : h<count K P J)
    (pp : 0<P) (jp : 0<J) :
    w.b*lower w.δ P/8192≤total w N b (time b P J h) := by
  obtain ⟨z,k,s,j,side,eq,v⟩:=active N b h ht pp jp
  rw [←eq]
  dsimp only [total,Model.calendarMark]
  rw [dite_eq_left z.isLt,v]
  have low:=(Model.aux_weight W k s j side).1
  cases side <;> simpa [mark,Model.amount,Fin.sum_univ_succ] using low

lemma duration (W : Model.Windows w τ t) (N : ℤ) (b i d : ℕ) :
    cumulative w N b i≤cumulative w N b (i+d) ∧
      cumulative w N b (i+d)≤cumulative w N b i+5*d := by
  induction d with
  | zero=>simp
  | succ d ih=>
    rw [Nat.add_succ,cumulative_step,Nat.cast_succ]
    have h:=window W N b (i+d)
    constructor <;> linarith only [ih.1,ih.2,h.1,h.2]

lemma payment (W : Model.Windows w τ t) (N : ℤ) (b h : ℕ) (ht : h<count K P J)
    (pp : 0<P) (jp : 0<J) :
    let a:=time b P J h
    let z:=time b P J (h+1)
    w.b*lower w.δ P/8192≤cumulative w N b z-cumulative w N b a ∧
      cumulative w N b z-cumulative w N b a≤25 := by
  intro a z
  obtain ⟨lo,hi⟩:=gap b P J h jp pp
  change a+1≤z at lo
  change z≤a+5 at hi
  have d0:=duration W N b (a+1) (z-(a+1))
  rw [Nat.add_sub_of_le lo,cumulative_step] at d0
  have d1:=duration W N b a (z-a)
  rw [Nat.add_sub_of_le (by omega : a≤z)] at d1
  have small : (z-a:ℕ)≤5:=by omega
  have realSmall : ((z-a:ℕ):ℝ)≤5:=by exact_mod_cast small
  have cost:=atStart W N b h ht pp jp
  change _≤total w N b a at cost
  constructor <;> linarith only [d0.1,d1.2,cost,realSmall]

end
end LongTails.Proofs.SeparableLogisticPairExtension.Dates
