import LongTails.Proofs.SeparableLogisticIsotonic.PilotPairedMoments
import LongTails.Proofs.SeparableLogisticIsotonic.PilotReserveTerminal
import LongTails.Proofs.SeparableLogisticIsotonic.PilotRetainedPrefix

namespace LogisticRenewal.PilotFrontier.Frozen
open MixedPilot Weighted
noncomputable section

lemma wordMoments (L : List Block) :
    firstMoment (word L)=blockMass L ∧ secondMoment (word L)=blockEnergy L := by
  induction L with
  | nil => simp [word,firstMoment,secondMoment,blockMass,blockEnergy]
  | cons A L ih =>
    have ⟨am,ae⟩ := recipeTotals A.tree
    change firstMoment (word L++A.tree.word)=A.tree.mass+blockMass L ∧
      secondMoment (word L++A.tree.word)=A.tree.energy+blockEnergy L
    have madd (l r : List (ℝ×ℝ)) : firstMoment (l++r)=firstMoment l+firstMoment r := by simp [firstMoment]
    have eadd (l r : List (ℝ×ℝ)) : secondMoment (l++r)=secondMoment l+secondMoment r := by simp [secondMoment]
    rw [madd,eadd,am,ae,ih.1,ih.2];constructor <;> ring

lemma rentSquare (L : List Block) : (blockMass L)^2≤rent L*blockEnergy L := by
  have cap (l : List Block) : MixedPilot.rentCap (blockMass l) (blockEnergy l) (rent l) := by
    induction l with
    | nil => exact emptyRent
    | cons A l ih =>
      have b := moreRent A ih
      change MixedPilot.rentCap (A.tree.mass+blockMass l) (A.tree.energy+blockEnergy l) (rent l+A.rent)
      simpa only [add_comm (blockMass l),add_comm (blockEnergy l)] using b
  cases L with
  | nil => simp [rent,blockMass,blockEnergy]
  | cons A l =>
    let E := blockEnergy (A::l)
    let M := blockMass (A::l)
    have ep : 0<E := add_pos_of_pos_of_nonneg A.energy_pos
      (List.sum_nonneg (fun x hx=>by obtain ⟨B,_,rfl⟩:=List.mem_map.mp hx;exact B.energy_pos.le))
    have v := cap (A::l) (M/E)
    have e : M/E*E=M := div_mul_cancel₀ _ ep.ne'
    change 2*(M/E)*M-(M/E)^2*E≤_ at v
    change M^2≤_*E
    nlinarith only [mul_le_mul_of_nonneg_right v ep.le,congrArg (fun x:ℝ=>x^2) e,congrArg (fun x:ℝ=>x*M) e]

lemma massBounds (L : List Pair) (width : corridor L) :
    31*blockMass (originals L)≤32*blockMass (actuals L) ∧
    4*blockMass (actuals L)≤5*blockMass (originals L) := by
  induction L with
  | nil => simp [actuals,originals,blockMass]
  | cons A L ih =>
    obtain ⟨l,h⟩ := ih (fun B hb=>width B (List.mem_cons_of_mem _ hb))
    obtain ⟨lo,hi⟩ := width A (List.mem_cons_self ..)
    unfold Pair.delta at lo hi
    change 31*(A.original.tree.mass+blockMass (originals L))≤32*(A.actual.tree.mass+blockMass (actuals L)) ∧
      4*(A.actual.tree.mass+blockMass (actuals L))≤5*(A.original.tree.mass+blockMass (originals L))
    constructor <;> linarith only [lo,hi,l,h]

lemma receive (L : List Pair) {S a h q H U T b init : ℝ} {t : ℕ}
    (m : blockMass (originals L)=S) (sp : 0<S) (ap : 0<a) (hp : 0<H) (ha : H≤a)
    (width : corridor L) (under : ∀X∈L,X.original.tree.height≤h)
    (qp : 0<q) (hard : q*h≤S+2*a) (square : S^2≤q*blockEnergy (originals L))
    (bp : 0<b) (dose : Dose S (2*a) h q b) (small : 32*b≤a)
    (debit : -(a*(a-H))≤2*T) (credit : T≤a*(a-H))
    (ord : ordered (actuals L)) (old : funded (actuals L) U)
    (cash : rent (actuals L)≤q) (room : q+12≤U)
    (ip : 0 < init) (start : ∀X∈L,init≤X.original.tree.height)
    (sum : mass init (t+1)=b) :
    ∃ (B : Block) (y d : ℝ), (2*a-H)*y=T+H*b ∧ 0<d ∧ d≤1 ∧
      B.tree.word=word (actuals L)++Motif.word (raw init) (fun _=>1) 0 (t+1)++[(a+y,d)] ∧
      B.tree.mass=blockMass (actuals L)+b+(a+y) ∧
      B.tree.energy=blockEnergy (actuals L)+a^2+2*a*y ∧ B.tree.fee≤U := by
  let P := blockMass (actuals L)
  let E := blockEnergy (actuals L)
  let V := work init (t+1)
  let k := V/b^2
  have denom := sq_pos_of_pos bp
  have kv : k*b^2=V := div_mul_cancel₀ _ denom.ne'
  have pows := prices ip (k:=t+1) (n:=t+1) le_rfl (Nat.zero_lt_succ t)
  have density := (totals init (t+1)).2
  rw [sum] at pows density
  have kmin : 1/4≤k := (le_div_iff₀ denom).mpr (by dsimp only [V];nlinarith only [density,mul_nonneg bp.le ip.le,denom.le])
  have kmax : k≤1 := (div_le_one denom).mpr pows.2.2.1
  obtain ⟨ml,mu⟩ := massBounds L width
  rw [m] at ml mu
  have below (X : Block) (hx : X∈actuals L) : X.tree.height≤h := by
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
    exact B.height_eq ▸ under B hB
  have seed (X : Block) (hx : X∈actuals L) : init≤X.tree.height := by
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hx
    exact B.height_eq ▸ start B hB
  have pn : 0≤P := by dsimp only [P];linarith only [ml,sp]
  have en : 0≤E := List.sum_nonneg (fun x hx=>by obtain ⟨B,_,rfl⟩:=List.mem_map.mp hx;exact B.energy_pos.le)
  have sq : P^2≤q*E := (rentSquare _).trans (mul_le_mul_of_nonneg_right cash en)
  have slack := prefixRich L width under qp sp.le ap.le m hard square
  obtain ⟨y,d,lo,_,dp,du,energy,f,above,closing,tariff⟩ := reservePilot sp ap hp ha qp bp kmin kmax pn
    (by dsimp only [P];linarith only [mu,sp]) (totalsBelow _ below) sq slack debit credit dose small
  rw [kv] at energy above closing tariff
  obtain ⟨B,w,mb,eb,fee⟩ := finishSnapshot (actuals L) t ip seed ord old
    (by linarith only [room,cash]) (by linarith only [room]) below (wordMoments _).1
    (wordMoments _).2 sum (rfl : work init (t+1)=V) (by linarith only [lo,ap]) dp du above tariff closing
  exact ⟨B,y,d,by nlinarith only [f],dp,du,w,mb,by linarith only [eb,energy],fee⟩

end
end LogisticRenewal.PilotFrontier.Frozen
