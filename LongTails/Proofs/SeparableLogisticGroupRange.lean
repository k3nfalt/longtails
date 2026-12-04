import LongTails.Algorithms.SeparableLogisticPrecisionRates
import LongTails.Proofs.SeparableLogisticGroupBudget
import LongTails.Proofs.SeparableLogisticGroupPair

namespace LongTails.Proofs.SeparableLogisticGroupRange

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticPrecisionRates (groupRange)
open LongTails.Algorithms.SeparableLogisticGroupRate

lemma index {c : ℝ} (cp : 6<c) :
    let k:=⌊c⌋₊-1
    let r:=k-2
    3≤r ∧ r+1=k-1 ∧ (r:ℝ)+2=k ∧ (k:ℝ)+1≤c ∧ c≤(k:ℝ)+2 := by
  intro k r
  have pos : 6≤⌊c⌋₊ := (Nat.le_floor_iff (by linarith only [cp])).mpr (by norm_num;linarith only [cp])
  have id : k+1=⌊c⌋₊ := Nat.sub_add_cancel (by omega)
  have i2 : r+2=k := Nat.sub_add_cancel (by dsimp only [k];omega)
  have cz:=Nat.floor_le (by linarith only [cp] : 0≤c)
  have hi:=Nat.lt_floor_add_one c
  rw [←id,Nat.cast_add,Nat.cast_one] at cz hi
  exact ⟨by omega,by omega,by exact_mod_cast i2,cz,by linarith only [hi]⟩

lemma upper {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (range : groupRange p)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let k:=⌊c⌋₊-1
    let C:=(k:ℝ)+n^2/((n-k)^2-k)
    let L:=Real.log (2/p.ε)
    let X:=L/Real.log (4/max p.ε (c-C))
    let N:=⌈16*c*n+(2^25*L)^(k-2)+(2^25*X)^(k-1)⌉₊
    0<combined p (k-2) ∧ ∀ (s : (gd p (combined p (k-2))).Seed) (ξ : (j : ℕ) → O.Seed j),
      loss D.val (execute O (gd p (combined p (k-2))) (fun _=>N) s ξ)≤p.ε := by
  intro n c k C L X N
  obtain ⟨cp,large,acc⟩:=range
  obtain ⟨r3,suc,eq,base,top⟩:=index cp
  change ((k-2:ℕ):ℝ)+2=k at eq
  change 3≤k-2 at r3
  change k-2+1=k-1 at suc
  have z:=SeparableLogisticGroupBudget.upper D hγ hε (acc.le.trans (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two]))
    (k-2) (by omega) (by rw [eq];exact large) (by linarith only [cp]) (by rw [eq];exact top) O hO
  dsimp only at z
  rw [eq,suc] at z
  exact z

lemma lower {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (range : groupRange p) (η : ℝ) (hη : 0<η) (j : ℕ) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let k:=⌊c⌋₊-1
    let C:=(k:ℝ)+n^2/((n-k)^2-k)
    let L:=Real.log (2/p.ε)
    let X:=L/Real.log (4/max p.ε (c-C))
    let v:=2^18*k*(1+Real.log (4*k))
    j≤⌊c*n/2^44+(L/v)^(k-2)+(X/v)^(k-1)⌋₊ →
      ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  intro n c k C L X v limit
  obtain ⟨cp,large,acc⟩:=range
  obtain ⟨r3,suc,eq,base,top⟩:=index cp
  change ((k-2:ℕ):ℝ)+2=k at eq
  change 3≤k-2 at r3
  change k-2+1=k-1 at suc
  have z:=SeparableLogisticGroupPair.hard D hγ hε he (k-2) r3 (by rw [eq];exact large)
    (acc.le.trans (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two])) (by rw [eq];exact base) (by rw [eq];exact top) η hη j
  dsimp only at z;rw [eq,suc] at z
  let a:=2^17*(k:ℝ)*(1+Real.log (4*k))
  have aeq : v=2*a := by dsimp only [v,a];ring
  have kn : (2:ℝ)≤k := by linarith only [eq,Nat.cast_nonneg (α:=ℝ) (k-2)]
  have kp : 0<(k:ℝ) := by linarith only [kn]
  have lg : 0≤Real.log (4*k) := Real.log_nonneg (by linarith only [kn])
  have ap : 0<a := by dsimp only [a];positivity
  have eu : p.ε≤1 := by linarith only [he,Real.log_le_sub_one_of_pos zero_lt_two]
  have lp : 0≤L := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith only [eu]))
  obtain ⟨qp,qu,_,_⟩:=SeparableLogisticGroupLogs.shifts kn large hε eu top
  let q:=max p.ε (c-C)
  change 0<q at qp
  change q≤1 at qu
  have xp : 0≤X := div_nonneg lp (Real.log_nonneg ((le_div_iff₀ qp).mpr (by linarith only [qu])))
  have price:=SeparableLogisticGroupPair.combine (c:=c) (n:=n) lp xp ap (k-2) (by omega)
  rw [←aeq,suc] at price
  exact z (limit.trans price)

end LongTails.Proofs.SeparableLogisticGroupRange
