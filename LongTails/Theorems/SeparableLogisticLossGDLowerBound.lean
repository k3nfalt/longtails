import LongTails.Proofs.SeparableLogisticReflectingPairs.Execution
import LongTails.Proofs.SeparableLogisticAdjacentPairs.Plan
import LongTails.Proofs.SeparableLogisticExactCalendar.Budget
import LongTails.Proofs.SeparableLogisticSparseCycle.Budget
import LongTails.Proofs.SeparableLogisticSeededStart.Budget
import LongTails.Proofs.SeparableLogisticAlternatingStart.Budget
import LongTails.Proofs.SeparableLogisticDimer.Result
import LongTails.Proofs.SeparableLogisticPairedClock.Budget
import LongTails.Proofs.SeparableLogisticTower.Padding
import LongTails.Proofs.SeparableLogisticOneLink.Precision
import LongTails.Proofs.SeparableLogisticPairExtension.Precision
import LongTails.Proofs.SeparableLogisticNestedLifts.Precision
import LongTails.Proofs.SeparableLogisticNestedPair.PaddedPrecision
import LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentHardness
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.ShallowExecution
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.EmpiricalExecution
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeComparison
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTreeDiscount
import LongTails.Proofs.SeparableLogisticIsotonic.VirtualPopulation
import LongTails.Proofs.SeparableLogisticIsotonic.PairedPrices
import LongTails.Proofs.SeparableLogisticFourContactLower
import LongTails.Proofs.SeparableLogisticFourSeedHard
import LongTails.Proofs.SeparableLogisticGroupRange
import LongTails.Proofs.SeparableLogisticFifthWideRange
import LongTails.Proofs.SeparableLogisticFourthWideRange
import LongTails.Proofs.SeparableLogisticFaceRange
import LongTails.Proofs.SeparableLogisticFourthCriticalRange
import LongTails.Proofs.SeparableLogisticFourthRange
import LongTails.Proofs.SeparableLogisticPaddedHighWindow
import LongTails.Proofs.SeparableLogisticThreeSamplePadding
import LongTails.Proofs.SeparableLogisticThreeSampleBudget
import LongTails.Proofs.SeparableLogisticSquareHorizon
import LongTails.Proofs.SeparableLogisticFeasibleRegime
import LongTails.Proofs.SeparableLogisticBoundaryLower
import LongTails.Proofs.SeparableLogisticPracticalLower
import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticFirstWitness
import LongTails.Proofs.SeparableLogisticMinority
import LongTails.Proofs.SeparableLogisticAngles
import LongTails.Proofs.SeparableLogisticLowerExecution
import LongTails.Proofs.SeparableLogisticFiniteBudget
import LongTails.Proofs.SeparableLogisticPaddedPolynomial
import LongTails.Proofs.SeparableLogisticFineProfile
import LongTails.Proofs.SeparableLogisticRepeatedBudget
import LongTails.Proofs.SeparableLogisticBalancedHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticLowerExecution

open LongTails.Algorithms.SeparableLogisticPrecisionRates (firstRange nextRange polynomialRange cubicRange groupRange)

namespace OracleTemplate.SeparableLogisticLossGDLowerBound

set_option maxHeartbeats 600000 in
open scoped Classical in
noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := (p.R/p.γ)^2
  let L := Real.log (2/p.ε)
  let k := ⌊c⌋₊-1
  let C₂ := 2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2)
  let C₃ := 3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)
  let C₄ := 4+(p.n:ℝ)^2/(((p.n:ℝ)-4)^2-4)
  let T :=
    let L := Real.log (1/p.ε)
    let C₀ := if (p.n:ℕ)≤2 then 9 else 2+2/((p.n:ℝ)-2)
    let E := if 2≤(p.n:ℕ) ∧ C₀≤c ∧ (p.n:ℝ)*p.ε≤Real.log 2 then 1 else 0
    let H := 1/Real.sqrt p.ε
    let L₀ := 1+Real.log H
    let H₀ := max (p.n:ℝ) H
    let g₀ := p.γ/(2*p.R)
    let Z := H₀/(128*Real.log (16*H₀))
    let X := max 1 Z
    let G := X^(min 1 (g₀*Real.sqrt (Real.log X))/2^30)
    let S := L-2*Real.log c-Real.log L
    let J := if 4≤(p.n:ℕ) ∧ 37/4+1/10^6≤c ∧ 16385≤L ∧ 322≤S then
      ⌊c^2*min L (256*S)/2^83⌋₊
    else if 4≤(p.n:ℕ) then
      ⌊min 1 (2*(Real.log 2-p.ε))*c*min c H/Real.exp (10^34)⌋₊ else 0
    let d : ℝ := if (p.n:ℕ)=3 then 1 else 2
    let u := c/d
    let h := H/d
    let K := if 3≤(p.n:ℕ) ∧ 33/4+1/10^6≤u ∧ 3≤h then
      let A := min u h
      let D := 10^10*Real.exp (2*10^31)
      let C := if h^2≤10^45*u then (if 10^200≤h then (10:ℝ)^97 else (10:ℝ)^215)
        else if u*Real.exp 100≤A^2 ∧ D≤Real.log A then (10:ℝ)^102 else Real.exp (10*D)
      ⌊c*min H (c*(1+Real.log (max 1 (H/c))))/(d^2*C)⌋₊ else 0
    max (max (max E J) K) <| if (p.n:ℕ)=3 ∧ 33/4+1/10^6≤c ∧ 16384≤L ∧ 2*Real.log c+Real.log L+320≤L then ⌊c^2*min L (256*S)/2^80⌋₊
    else if 128*L₀≤(p.n:ℝ) ∧ (p.n:ℝ)≤H ∧ 2^76*L₀^3≤c then ⌊c*H/2^18000⌋₊
    else if H₀≤(p.n:ℝ)*G then
      let β := max 0 (1-2/c)
      let M := min (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)
      ⌊max 0 (c-2)*(Real.log 2-p.ε)*M/2^40⌋₊
    else if (p.n:ℕ)=3 ∧ 33/4<c ∧ c≤33/4+1/10^6 then
      let d := c-33/4
      ⌊Real.log (2/p.ε)/(6400*Real.log (1/d))⌋₊
    else if (p.n:ℕ)=2 then
      ⌊(Real.log 2-p.ε)*c*(1+Real.log (min c (1/p.ε)))/2^34⌋₊
    else if 7*p.R ≤ 10*p.γ then
      let β := 1-2*(p.γ/p.R)^2
      ⌊β*min (p.n : ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)/2^17⌋₊
    else
      let g := p.γ/p.R
      let A := if 512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512 ∧ g ≤ 7/10 then
          ⌊c*min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)/2^35⌋₊
        else if 2 ≤ (p.n : ℕ) ∧ g ≤ 1/8 then
          ⌊(Real.log 2-p.ε)*(p.R/p.γ)^2/2^20⌋₊
        else if 2 ≤ (p.n : ℕ) ∧ (p.n : ℝ)*p.ε < Real.log 2 ∧ 2*(g)^2 ≤ 1 then
          ⌊((p.n : ℝ)-1)*(1-2*(g)^2)/2⌋₊ else 0
      let F := (Finset.range ((p.n:ℕ)-2)).sup fun i =>
        let r := i+2
        let full := (p.n:ℕ)=(r+1)*⌊(p.n:ℝ)/((r:ℝ)+1)⌋₊
        let C := if full then c else c-1
        let e := if full then p.ε else 2*p.ε
        let A := if 24*(r:ℝ)^2 ≤ C then
          let m := max 1 ⌊Real.log (1/(2*((r:ℝ)+1)*e))/(400*r*Real.log (2^22*r*C))⌋₊
          (m-1)^(r-1)
          else 0
        let k := (p.n:ℕ)-r
        let b := k*(c-1)-2*r
        let s := 2*r*k/(b+Real.sqrt (b^2-4*r^2*c))
        let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
        let B := if 2*r*(p.R/p.γ) ≤ b ∧ s<1 then
          let d := r-1
          let a := (1-s)/((r:ℝ)-1)
          let V := Q/(1024*max (r:ℝ) (max (c/r) (1/a)))
          let m := max 1 ⌊min (V^(1/(d:ℝ))/2) (Real.log V/(2*d*Real.log (1/a)))⌋₊
          (m-1)^(r-1)
          else 0
        let J := ⌈Real.sqrt (1+(r:ℝ)/k^2)/2⌉₊
        let u := 2*(J:ℝ)+1
        let C := (r:ℝ)+(u-2)*(k*u+r)^2/(2*r)
        let W := if C<c then
          let s := (1+C/c)/2
          let V := Q/(1024*max (c/r) ((p.n:ℝ)*u^2/(1-s)))
          let m := max 1 ⌊Real.log V/(4*(r-1:ℕ)*Real.log (((r:ℝ)-1)/(1-s)))⌋₊
          (m-1)^(r-1)
          else 0
        max A (max B W)
      let full := (p.n:ℕ)=10*⌊(p.n:ℝ)/10⌋₊
      let a := if full then g else g/Real.sqrt (1-g^2)
      let e := if full then p.ε else 2*p.ε
      let P := if 10 ≤ (p.n:ℕ) ∧ g ≤ 1/2 ∧ a ≤ 1/2^128 ∧ e ≤ a^17/65536 then ⌊1/(256*a^2)⌋₊^4 else 0
      let C := Real.exp (min ((p.n:ℝ)/128) (c/(81*2^78))-1)
      let Y := min H C
      let L := 1+Real.log Y
      let X := 2^40*g*L*Real.sqrt L
      let Z := min C (min (Y^2) (Y*Real.exp (3*max 0 (X-4)/2)))
      let L' := 1+Real.log Z
      let X' := 2^40*g*L'*Real.sqrt L'
      let Q := if (p.n:ℝ) ≤ Y then
        ⌊c*min (Y^2/Z) (Z/Real.exp (3*max 0 (X'-4)))/2^18000⌋₊ else 0
      let B := if 2<(p.n:ℕ) ∧ g ≤ 1/2 ∧ p.ε ≤ 1/8 then
        ⌊c*(1+Real.log (min c (1/p.ε)))/2^40⌋₊ else 0
      max B (max Q (max P (max A F)))
  let Λ := Real.log (1/(2*(p.n:ℝ)*p.ε))
  let x := Real.log Λ
  let q := Real.log x
  let V := if 1<Λ ∧ 64≤q ∧ 128≤c ∧ 2^16*c*x≤Λ ∧ max (10*c) (20*x)≤(p.n:ℝ) then
    let v := max 1 (c/(x*q))
    let d := ⌊c-4-v⌋₊
    let K := ⌈Real.log (16*c/v)⌉₊+12
    max ⌊(p.n:ℝ)*c/2^143⌋₊ ⌊(Real.exp 1*(Λ-64*c*x)/((d:ℝ)*K))^d/(3*Real.sqrt (d:ℝ))⌋₊
    else 0
  let E := p.ε*(1+Real.log c)
  let F := if (p.n:ℕ)=5 then
      let v := min c ((1/(10^160*c^2*E))^(1/(3:ℝ)))
      if 10^100≤v then ⌊c*v^2/10^22⌋₊ else 0
    else if 5<(p.n:ℕ) ∧ p.ε≤1/4 then
      let v := min (c/2) ((c/(10^152*E))^(1/(6:ℝ)))
      if 10^100≤v then ⌊v^3/10^22⌋₊ else 0
    else 0
  let A := if (p.n:ℕ)=5 ∧ 10^110≤c ∧ 10^190*c^3*E≤1 then
      ⌊min (c^3/10^31) (Real.sqrt (c/E)/10^102)⌋₊ else 0
  let G := if (p.n:ℕ)=7 ∧ 10^300≤c then ⌊min (c^4/10^625) (1/(10^8*c^11*E))⌋₊
    else if 7<(p.n:ℕ) ∧ p.ε≤1/4 then
      let v := min (c/2) ((c/E)^(1/(16:ℝ)))
      if 10^300≤v then ⌊v^4/10^625⌋₊ else 0
    else 0
  let D := (Finset.range (p.n:ℕ)).sup fun j =>
    let s := j+1
    let m := 5+2*s
    let h := 4+2*s
    let K : ℝ := 10^(100*s*(s+5)+25)
    if m=(p.n:ℕ) ∧ 10^(400*s)≤c then
      ⌊min (c^(s+3)/K) (1/(10^12*(m:ℝ)*h*c^(h-1)*E))⌋₊
    else
      let v := min (c-1) ((c/E)^(1/((3*s+7:ℕ):ℝ)))
      if m<(p.n:ℕ) ∧ p.ε≤1/4 ∧ 10^(400*s)≤v then ⌊v^(s+3)/K⌋₊ else 0
  let S := Real.log (1/((p.n:ℝ)*p.ε))/12
  let P := (Finset.range ⌊(((p.n:ℕ)-1:ℕ):ℝ)/((2:ℕ):ℝ)⌋₊).sup fun j =>
    let m := j+1
    let r := 2*m
    let N := (p.n:ℕ)-r
    let E := 2*S-(r:ℝ)*Real.log c-Real.log 256
    if max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((p.n:ℝ)+r)/(N:ℝ))^2≤c ∧ 0≤E then
      let ρ := -Real.log (1-(3*(r:ℝ)-2)/c)
      let b := ⌊E/ρ⌋₊
      let K := ⌈Real.log c/ρ⌉₊
      let d := r-1
      min (⌊Real.exp S⌋₊-4) ⌊(LongTails.Theorems.SeparableLogisticPairedClock.binom (b+d) d:ℝ)/(K:ℝ)^(m-1)⌋₊
    else 0
  let u := min (p.n:ℝ) c
  let D₂ :=
    if 1024≤u ∧ 2048*(1+Real.log (256*c))≤S then
      let k := ⌊min u (S/(1+max 0 (Real.log (c/S))))/128⌋₊
      let j := ⌊c*S/(256*(k:ℝ))⌋₊
      let d := k-1
      min (⌊Real.exp S⌋₊-4) (LongTails.Theorems.SeparableLogisticPairedClock.binom (j+d) d)
    else 0
  let Z := (Finset.range ⌊(((p.n:ℕ)-1:ℕ):ℝ)/((2:ℕ):ℝ)⌋₊).sup fun j =>
    let m := j+1
    let r := 2*m
    let N := (p.n:ℕ)-r
    if max 64 (3*(r:ℝ)-1)≤c ∧ 1+(((p.n:ℝ)+r)/(N:ℝ))^2≤c then
      let E := (p.n:ℝ)*p.ε
      let f := (1-1/c)/c
      let q := (1-1/c)*(1-(3*(r:ℝ)-2)/c)
      let ρ := -Real.log q
      let K := ⌈Real.log (1/f)/ρ⌉₊
      let d := r-1
      (Finset.range (⌊Real.log (1/E)/ρ⌋₊+1)).sup fun b =>
        let δ := q^b*f^d/(128*c)
        min ⌊(LongTails.Theorems.SeparableLogisticPairedClock.binom (b+d) d:ℝ)/(K:ℝ)^(m-1)⌋₊
          ⌊δ/(32768*E*Real.log (64*(p.n:ℝ)*c^2/δ))⌋₊
    else 0
  let Q :=
    let E := (p.n:ℝ)*p.ε
    let h := ⌈2*(p.n:ℝ)/Real.sqrt c⌉₊
    let d := ⌊(((p.n:ℕ)-h:ℕ):ℝ)/((2:ℕ):ℝ)⌋₊-1
    let b := ⌊c/(p.n:ℝ)⌋₊
    let k := min d ⌊(Real.log (1/E)-32*Real.log (2*(p.n:ℝ)*c))/(2*Real.log b+64)⌋₊
    let A := if 64≤b ∧ 0<k then b^k else 0
    let F := if 0<d ∧ 16*(p.n:ℝ)≤c ∧ E≤1/8192 then
      let r := 2*(d+1)
      let δ := Real.sqrt E
      let u := min (1/4) (δ^(1/(d:ℝ)))
      let e := (3*(r:ℝ)*(c-1)+1)/c^2
      let v := 1+Real.sqrt (e/u)
      ⌊1/(32768*δ*max (c*r*v^(2*d)) (Real.log (64*(p.n:ℝ)*c^2/δ)))⌋₊
      else 0
    max A F
  let J :=
    let a := c-(p.n:ℝ)
    let h := ⌈max (512-a) ((Real.sqrt (a^2+24576*(p.n:ℝ))-a)/2)/3⌉₊
    let r := (p.n:ℕ)-3*h
    let t := ⌊(S-Real.log (1024*(max (p.n:ℝ) c)^2))/(4*(1+Real.log (32*c/(c-r))))⌋₊
    let k := min (r-1) t
    if 2≤r ∧ 0<t then LongTails.Theorems.SeparableLogisticPairedClock.binom (t+k) k else 0
  let Y :=
    let h := ⌈1024*(p.n:ℝ)/(c-(p.n:ℝ))⌉₊
    let r := (p.n:ℕ)-3*h
    let d := r-1
    if (p.n:ℝ)+256≤c ∧ 2≤r then
      (max 1 ⌊(S-Real.log (1024*c))/(2*(d:ℝ)*Real.log (100*(r:ℝ)*((r:ℝ)-1)))⌋₊-1)^d
    else 0
  let H :=
    let b := min (p.n:ℕ) ⌊c⌋₊-1
    if 10000≤b ∧ p.ε≤1/4 then
      let r := b-14*⌈Real.sqrt (b:ℝ)/2⌉₊
      let d := r-1
      (max 1 ⌊Real.log (1/(2^97*(b:ℝ)*p.ε))/(24*(d:ℝ)*Real.log (100*(r:ℝ)*((r:ℝ)-1)))⌋₊-1)^d
    else 0
  let D₉ := if (p.n:ℕ)=9 ∧ 10^500≤c then ⌊min (c^5/10^1425) (1/(10^8*c^19*E))⌋₊
    else if 9<(p.n:ℕ) ∧ p.ε≤1/4 then
      let v := min (c/2) ((c/E)^(1/(25:ℝ)))
      if 10^500≤v then ⌊v^5/10^1425⌋₊ else 0
    else 0
  let B :=
    max T <| max (max P (max D₂ (max H (max Y (max J (max Z Q)))))) <| max V <| max (max (max D D₉) (max A (max F G))) <| if 4≤(p.n:ℕ) ∧ 3≤c ∧ c≤16/5 ∧ (p.n:ℝ)*p.ε<Real.log 2 then ⌊((p.n:ℝ)+L/Real.log (4/max p.ε (c-C₂)))/65536⌋₊
    else if 10^6≤(p.n:ℝ) ∧ 16/5≤c ∧ c≤C₃+min (1/(100*(p.n:ℝ))) ((p.n:ℝ)*p.ε/2^22) ∧ (p.n:ℝ)*p.ε<Real.log 2 then ⌊((p.n:ℝ)+L)/2^19⌋₊
    else if 10^6≤(p.n:ℝ) ∧ 16/5≤c ∧ c≤5 ∧ (p.n:ℝ)*p.ε<Real.log 2 then ⌊((p.n:ℝ)+L+(L/Real.log (4/max p.ε (c-C₃)))^2)/2^40⌋₊
    else if 10^6≤(p.n:ℝ) ∧ 5≤c ∧ c≤6 ∧ (p.n:ℝ)*p.ε<Real.log 2 then ⌊((p.n:ℝ)+L^2+(L/Real.log (4/max p.ε (c-C₄)))^3)/2^64⌋₊
    else if 6<c ∧ 2^30*(k:ℝ)^4≤p.n ∧ (p.n:ℝ)*p.ε<Real.log 2 then
      let C := (k:ℝ)+(p.n:ℝ)^2/(((p.n:ℝ)-k)^2-k)
      let X := L/Real.log (4/max p.ε (c-C))
      let v := 2^18*(k:ℝ)*(1+Real.log (4*k))
      ⌊c*p.n/2^44+(L/v)^(k-2)+(X/v)^(k-1)⌋₊
    else if (p.n:ℕ)=4 ∧ 8≤c ∧ c≤10 then
      let X := L/Real.log (4/max p.ε (c-9))
      let a := min ((c-7)/64) (1/32)
      max ⌊(L+X^2)/2^30⌋₊ ⌊Real.log (1/p.ε)/(2000*Real.log (1/a))⌋₊
    else if (p.n:ℕ)=4 ∧ 7<c ∧ c≤9 then ⌊Real.log (1/p.ε)/(2000*Real.log (64/(c-7)))⌋₊
    else 0
  let z := Real.log (p.n:ℝ)
  let W := fun A v : ℝ => (Finset.range (⌊A*v⌋₊+1)).sup (fun k => if LongTails.Theorems.SeparableLogisticContact.admissible A v k then k else 0)
  let s := fun k : ℕ => (2:ℝ)^k*(p.n:ℝ)
  let K := fun v : ℝ => ⌈v/((p.n:ℝ)*p.ε)⌉₊
  let j := fun v : ℝ => (Finset.range (K v+1)).inf' ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ (K v))⟩
    (fun k => if v≤s k*p.ε*(W (131072*s k) v:ℝ) then k else K v)
  let h := fun v : ℝ => s (j v)
  let M := max (z^2) (c/2)
  let w := 1+max 0 (Real.log (z/Real.sqrt c))/4
  let d := ⌈2^18*max 1 (z^2/(2*c*w))⌉₊
  let u := c-100*z/w
  let t := s ⌊Real.log ((p.n:ℝ)/(M*z))/Real.log 2⌋₊
  let P := fun v : ℝ => min (v/(h v*p.ε)) (W (131072*t) v:ℝ)
  let S := max (P c/2^(3*d)) (if c≤z^2 ∧ 2^31*z≤u then P u else 0)
  max B (if 10^10≤z ∧ 2^31*z≤c ∧ c≤2*z^4 then
    let L := -Real.log p.ε
    let r := fun x : ℝ => max (max (2^110) (2*(x/2)^(1/600:ℝ))) ((c/2^82)^(1/894:ℝ))
    let v := min z (L/3)
    let Q := if 10^10≤v ∧ 2^33*v≤c ∧ c≤2*v^4 ∧ 2*z≤L ∧ L≤6*z then
      let K : ℕ := if 3*z≤L then 24 else 169
      if v^2≤c then ⌊c/(2^(786432+K)*v^4868*h c*p.ε)⌋₊ else
        let w := 1+max 0 (Real.log (v/Real.sqrt c))/4
        let D₀ := min (1024*v/w) (4096*c^(2/3:ℝ))
        let D₁ := min D₀ (2^62*c^(6/11:ℝ))
        let D := min D₁ (2^96*Real.sqrt c)
        let m := ⌈2048*v*D/c⌉₊
        let X := fun u : ℝ => u/(h u*p.ε)
        let Y := fun t : ℝ => X (c-t)
        let B := ⌊max (X c/2^(3*m)) (max (Y D) (max (Y D₁) (Y D₀))/8)/(2^K*v^4868)⌋₊
        if (r v)^550≤v then max B ⌊Y (2^97*(r v)^440)/(2^(K+3)*v^4868)⌋₊ else B
      else
        let Z := -Real.log p.ε/4
        let k := ⌈Real.log (32*Z/z)/Real.log 2⌉₊
        if 6*z<4*Z ∧ 2^34*((2:ℝ)^k)^2*Z≤c ∧ 2^50*(10:ℝ)^k*Real.log Z≤z then
          let s : ℕ := 2^k
          let J := ⌈6*Z⌉₊
          let g := ⌈256*(J:ℝ)*(s:ℝ)*(39+4*Real.sqrt c+4*J)/c⌉₊
          let a := fun k : ℕ => (2:ℝ)^(3*k)*h c
          let A := if c≤Z^2 then
            let w := 1+max 0 (Real.log (Z/Real.sqrt c))/4
            let F := min (128*Z/w) (1024*c^(2/3:ℝ))
            let G := min F (2^60*c^(6/11:ℝ))
            let d := min G (2^94*Real.sqrt c)
            let m := ⌈256*(J:ℝ)*((s:ℝ)*d)/c⌉₊
            let H := fun f : ℝ => h (c-s*f)
            min (a (min g m)) (min (H d) (min (H G) (H F))) else a g
          let H := if (r Z)^550≤Z then min A (h (c-(s:ℝ)*(2^95*(r Z)^440))) else A
          ⌊1/(2^(s+20)*Z^(200*10^k+8*(s-1):ℕ)*H*p.ε)⌋₊
        else 0
    max ⌊S/(2^143*M^5*z)⌋₊ Q else 0)

set_option exponentiation.threshold 8192 in
theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  have bound:=hb (0:Fin 1)
  unfold budget at bound
  dsimp only at bound
  rcases le_max_iff.mp bound with bound|central
  case inr =>
    rw [show (10:ℝ)^10=10000000000 by norm_num,show (2:ℝ)^31=2147483648 by norm_num,show (2:ℝ)^18=262144 by norm_num] at central
    let z:=Real.log (p.n:ℝ)
    let c:=(p.R/p.γ)^2
    by_cases reg : 10000000000≤z ∧ 2147483648*z≤c ∧ c≤2*z^4
    · obtain ⟨I⟩:=hp.1.2.2
      obtain ⟨rp,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
      rw [ite_eq_left (show 10000000000≤z ∧ 2147483648*z≤c ∧ c≤2*z^4 from reg)] at central
      rcases le_max_iff.mp central with central|deep
      · have miss:=LongTails.Proofs.SeparableLogisticIsotonic.PairedPrices.hard (T:=b (0:Fin 1)) hp.1.1 hp.2 rp hp.1.2.1 hη hp.1.2.2 reg central
        obtain ⟨D,avoid⟩:=miss
        exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (avoid _ le_rfl)⟩
      · rw [show (2:ℝ)^33=8589934592 by norm_num] at deep
        let v:=min z (-Real.log p.ε/3)
        by_cases win:10000000000≤v ∧ 8589934592*v≤c ∧ c≤2*v^4 ∧ 2*z≤ -Real.log p.ε ∧ -Real.log p.ε≤6*z
        · rw [ite_eq_left win] at deep
          obtain ⟨m,X,run⟩:=LongTails.Proofs.SeparableLogisticIsotonic.VirtualPopulation.window (v:=v) (z:=z) (T:=b (0:Fin 1))
            rfl rfl win.1 win.2.1 win.2.2.1 win.2.2.2.1 win.2.2.2.2 rfl hp.1.1 hp.2 rp hp.1.2.1 hp.1.2.2 hη
          by_cases rich:v^2≤c
          · rw [ite_eq_left rich] at deep
            obtain ⟨D,avoid⟩:=run X le_rfl (LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers.duration X rich) deep
            exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (avoid _ le_rfl)⟩
          · rw [ite_eq_right rich] at deep
            let r := LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.amplitude v c
            have oldOrNew {t old fresh : ℕ} (h : t≤(if r^550≤v then max old fresh else old)) :
                t≤old ∨ (r^550≤v ∧ t≤fresh) := by
              split at h
              next active => exact (le_max_iff.mp h).imp_right (And.intro active)
              next _ => exact Or.inl h
            rcases oldOrNew deep with paid|⟨eligible,paid⟩
            · have avoid:=LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.hard X win.2.1 (le_of_not_ge rich) run
              dsimp only at avoid
              have non:0≤c:=sq_nonneg _
              rw [←LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.power non] at paid
              have fee : LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.spare v c =
                  min (LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.pilotSpare v c) (2^96*Real.sqrt c) :=
                LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.spare_form ..
              have older : LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.pilotSpare v c =
                  min (min (1024*v/LongTails.Proofs.SeparableLogisticIsotonic.RadixReserve.width v c)
                    (4096*(LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.pitch c)^2)) (2^62*c^(6/11:ℝ)) :=
                (min_assoc ..).symm
              obtain ⟨D,fail⟩:=avoid (by
                simp only [LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.passes,fee,older]
                exact paid)
              exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (fail _ le_rfl)⟩
            · obtain ⟨ab,width,price⟩ := LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.radiusScale
                (P:=c) (show 0≤v by linarith only [win.1]) (sq_nonneg _)
              have run := LogisticRenewal.PilotLedger.Snapshot.shallowHard (T:=b (0:Fin 1)) rfl rfl win
                ab eligible width price rfl hp.1.1 hp.2 rp hp.1.2.1 hp.1.2.2 hη
              obtain ⟨D,fail⟩ := run (by
                dsimp only
                rw [div_div]
                have mult : (4:ℝ)*2^95=2^97 := by norm_num
                rw [←mul_assoc,mult]
                have sum (k:ℕ) : (8:ℝ)*(2^k*v^4868)=2^(k+3)*v^4868 := by rw [pow_add];ring
                rw [sum]
                exact paid)
              exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (fail _ le_rfl)⟩
        · rw [ite_eq_right win] at deep
          let Z:= -Real.log p.ε/4
          let k:=⌈Real.log (32*Z/z)/Real.log 2⌉₊
          by_cases more:6*z<4*Z ∧ 2^34*((2:ℝ)^k)^2*Z≤c ∧ 2^50*(10:ℝ)^k*Real.log Z≤z
          · rw [ite_eq_left more] at deep
            have zp:0<z:=by linarith only [reg.1]
            have cover:=LongTails.Proofs.SeparableLogisticIsotonic.CutWidth.dyadic_cover
              (show 1≤32*Z/z by rw [le_div_iff₀ zp];linarith only [more.1,zp])
            have width:32*Z≤(2:ℝ)^k*z:=(div_le_iff₀ zp).mp cover.1
            have large:17179869184*((2:ℝ)^k)^2*Z≤c:=by convert more.2.1 using 1;norm_num
            have slack:0≤((2:ℝ)^k)^2*Z:=mul_nonneg (sq_nonneg _) (by linarith only [more.1,zp])
            have X:LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.Window (p.n:ℝ) c p.ε z Z k:=
              ⟨reg.1,by exact_mod_cast p.n.pos,rfl,hp.1.1,by dsimp [Z];ring,more.1.le,width,
                by convert more.2.2 using 1;norm_num,by linarith only [large,slack],reg.2.2⟩
            have miss:=LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.realizedHard X large rfl hp.2 rp hp.1.2.1 hη (T:=b (0:Fin 1))
            have castEq:LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.roundsUsed Z c k=
                ⌈256*(⌈6*Z⌉₊:ℝ)*((2^k:ℕ):ℝ)*(39+4*Real.sqrt c+4*⌈6*Z⌉₊)/c⌉₊:=by
              simp only [LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.roundsUsed,
                LongTails.Proofs.SeparableLogisticIsotonic.CalendarPrice.levels,Nat.cast_pow,Nat.cast_ofNat]
            obtain ⟨D,fail⟩:=miss (by
              unfold LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.corrected
                LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.amplitude
                LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.effective
                LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.subPrice
                LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.rampTariff
                LongTails.Proofs.SeparableLogisticIsotonic.RadixReserve.width
              unfold LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.discountedRounds
              have fee : LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.tariff Z c =
                  min (LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.pilotTariff Z c) (2^94*Real.sqrt c) :=
                LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.tariff_form ..
              have older : LongTails.Proofs.SeparableLogisticIsotonic.CalendarDepth.pilotTariff Z c =
                  min (min (128*Z/LongTails.Proofs.SeparableLogisticIsotonic.RadixReserve.width Z c)
                    (1024*(LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.pitch c)^2)) (2^60*c^(6/11:ℝ)) :=
                (min_assoc ..).symm
              rw [fee,older]
              rw [castEq,LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch.power (sq_nonneg (p.R/p.γ))]
              have coef:((2^k:ℕ):ℝ)=(2:ℝ)^k:=by push_cast;rfl
              rw [←coef]
              exact deep)
            exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (fail _ le_rfl)⟩
          · rw [ite_eq_right more] at deep
            refine ⟨I,exactOracle I,fun _ _ _=>rfl,misses I η b ?_⟩
            rw [Nat.eq_zero_of_le_zero deep,Function.iterate_zero_apply,LongTails.Proofs.SeparableLogisticExecution.loss_zero (p:=p) I.val]
            exact hp.2
    · rw [ite_eq_right (show ¬(10000000000≤z ∧ 2147483648*z≤c ∧ c≤2*z^4) from reg)] at central
      obtain ⟨D⟩:=hp.1.2.2
      refine ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b ?_⟩
      rw [Nat.eq_zero_of_le_zero central,Function.iterate_zero_apply,LongTails.Proofs.SeparableLogisticExecution.loss_zero (p:=p) D.val];exact hp.2
  rcases le_max_iff.mp bound with bound|fresh
  case inr =>
    rcases le_max_iff.mp fresh with pairs|fresh
    case inl =>
      obtain ⟨I⟩:=hp.1.2.2
      obtain ⟨rp,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
      rcases le_max_iff.mp pairs with old | dimer
      · obtain ⟨D,fail⟩:=LongTails.Proofs.SeparableLogisticPairedClock.selected I rp hp.1.2.1 hp.1.1 hp.2
          (T:=b (0:Fin 1)) old η hη
        exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b fail⟩
      · rcases le_max_iff.mp dimer with previous|alternating
        · obtain ⟨D,fail⟩:=LongTails.Proofs.SeparableLogisticDimer.selected I rp hp.1.2.1 hp.1.1 hp.2 η hη (T:=b (0:Fin 1)) previous
          exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b fail⟩
        · rcases le_max_iff.mp alternating with twin|seeded
          · obtain ⟨D,fail⟩:=LongTails.Proofs.SeparableLogisticAlternatingStart.selected I rp hp.1.2.1 hp.1.1 hp.2 η hη (T:=b (0:Fin 1)) twin
            exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b fail⟩
          · rcases le_max_iff.mp seeded with seeded|sparse
            · have showBudget:=LongTails.Proofs.SeparableLogisticSeededStart.shown
                (by exact_mod_cast p.n.pos : 0 < (p.n:ℝ)) (sq_pos_of_pos (div_pos rp hp.1.2.1)) hp.1.1
              have small:=seeded.trans (le_of_eq showBudget)
              obtain ⟨D,fail⟩:=LongTails.Proofs.SeparableLogisticSeededStart.stripHard rp hp.1.2.1 hp.1.1 hp.2 I η hη
              exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (fail _ small)⟩
            · rcases le_max_iff.mp sparse with ringBound|paid
              · obtain ⟨D,fail⟩:=LongTails.Proofs.SeparableLogisticSparseCycle.hardness rp hp.1.2.1 hp.1.1 hp.2 I η hη
                exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (fail _ ringBound)⟩
              · rcases le_max_iff.mp paid with paid|adjacent
                · obtain ⟨D,fail⟩:=LongTails.Proofs.SeparableLogisticExactCalendar.Paired.selected I rp hp.1.2.1 hp.1.1 hp.2
                    (T:=b (0:Fin 1)) (by
                      simpa only [LongTails.Proofs.SeparableLogisticExactCalendar.Paired.offer,
                        LongTails.Proofs.SeparableLogisticExactCalendar.Paired.rate,LongTails.Theorems.SeparableLogisticPairedClock.binom,
                        ← Nat.cast_pow,Nat.floor_div_natCast,Nat.floor_natCast] using paid) η hη
                  exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b fail⟩
                · rcases le_max_iff.mp adjacent with adjacent|reflected
                  · obtain ⟨D,fail⟩:=LongTails.Proofs.SeparableLogisticAdjacentPairs.selected I rp hp.1.2.1 hp.1.1 hp.2
                      (T:=b (0:Fin 1)) (by
                        simpa only [LongTails.Proofs.SeparableLogisticAdjacentPairs.offer,
                          LongTails.Proofs.SeparableLogisticAdjacentPairs.Tariff.rankAt,
                          LongTails.Proofs.SeparableLogisticAdjacentPairs.Tariff.credit,
                          Nat.floor_div_natCast,Nat.floor_natCast] using adjacent) η hη
                    exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b fail⟩
                  · obtain ⟨D,fail⟩:=LongTails.Proofs.SeparableLogisticReflectingPairs.selected I rp hp.1.2.1 hp.1.1 hp.2
                      (T:=b (0:Fin 1)) (by
                        simpa only [LongTails.Proofs.SeparableLogisticReflectingPairs.offer,
                          LongTails.Proofs.SeparableLogisticReflectingPairs.count,LongTails.Proofs.SeparableLogisticReflectingPairs.gain,
                          LongTails.Proofs.SeparableLogisticReflectingPairs.PriorityStock.ratio,
                          LongTails.Proofs.SeparableLogisticReflectingPairs.lossRate_formula,←pow_mul,
                          Nat.floor_div_natCast,Nat.floor_natCast] using reflected) η hη
                    exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (fail _ le_rfl)⟩
    rcases le_max_iff.mp fresh with bank|fresh
    case inl =>
      let Λ:=Real.log (1/(2*(p.n:ℝ)*p.ε))
      let c:=(p.R/p.γ)^2
      let x:=Real.log Λ
      let q:=Real.log x
      obtain ⟨I⟩:=hp.1.2.2
      obtain ⟨rp,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
      by_cases gate:1<Λ ∧ 64≤q ∧ 128≤c ∧ 2^16*c*x≤Λ ∧ max (10*c) (20*x)≤(p.n:ℝ)
      · rw [ite_eq_left gate] at bank
        have adm:LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate.ThermalInputs Λ c:=
          ⟨zero_lt_one.trans gate.1,Real.log_pos gate.1,gate.2.1,gate.2.2.1,gate.2.2.2.1⟩
        obtain ⟨samples,many⟩:=max_le_iff.mp gate.2.2.2.2
        obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate.hardOfRoom I rp hp.1.2.1 hp.1.1 hp.2 rfl adm samples many hη (b (0:Fin 1))
          (bank.trans (max_le_max_left _ (LongTails.Proofs.SeparableLogisticIsotonic.HighPrecision.TournamentEstimate.adjustedClock adm)))
        exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b miss⟩
      · rw [ite_eq_right gate] at bank
        refine ⟨I,exactOracle I,fun _ _ _=>rfl,misses I η b ?_⟩
        rw [Nat.eq_zero_of_le_zero bank,Function.iterate_zero_apply,LongTails.Proofs.SeparableLogisticExecution.loss_zero (p:=p) I.val]
        exact hp.2
    rcases le_max_iff.mp fresh with nested|fresh
    case inl =>
      obtain ⟨I⟩:=hp.1.2.2
      obtain ⟨rp,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
      let T:=b (0:Fin 1)
      by_cases tp:0<T
      · rcases le_max_iff.mp nested with nine|rest
        · rcases le_max_iff.mp nine with tower|nine
          · obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticPairExtension.Tower.budget rp hp.1.2.1 hp.1.1 hp.2 η hη T tp tower
            exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b miss⟩
          · obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticPairExtension.Nine.precision rp hp.1.2.1 hp.1.1 η hη T tp nine
            exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b miss⟩
        · rcases le_max_iff.mp rest with single|nested
          · obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticNestedPair.OneLinkFamily.precision
              rp hp.1.2.1 hp.1.1 hp.2 η hη T tp single
            exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (miss T le_rfl)⟩
          · rcases le_max_iff.mp nested with five|seven
            · obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticNestedPair.atPrecision rp hp.1.2.1 hp.1.1 hp.2 η hη T tp five
              exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b miss⟩
            · obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticPairExtension.precision rp hp.1.2.1 hp.1.1 η hη T tp seven
              exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b miss⟩
      · refine ⟨I,exactOracle I,fun _ _ _=>rfl,misses I η b ?_⟩
        rw [show b (0:Fin 1)=0 from Nat.eq_zero_of_not_pos tp,Function.iterate_zero_apply,LongTails.Proofs.SeparableLogisticExecution.loss_zero (p:=p) I.val]
        exact hp.2
    by_cases region : firstRange p
    · obtain ⟨I⟩:=hp.1.2.2
      obtain ⟨hn,hc,cu,acc⟩:=region
      obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticFaceRange.lower I hp.1.2.1 hp.1.1 hp.2 hn hc cu acc η hη
      apply Exists.intro D
      refine ⟨exactOracle D,fun _ _ _=>rfl,misses D η b (miss _ ?_)⟩
      rw [ite_eq_left (And.intro hn (And.intro hc (And.intro cu acc)))] at fresh
      exact fresh
    by_cases next : nextRange p
    · obtain ⟨I⟩:=hp.1.2.2
      obtain ⟨hn,hc,cap,acc⟩:=next
      have np : (128:ℝ)≤p.n := by linarith only [hn]
      have den : (p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)≤2 := by
        have high:=mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (p.n:ℕ) : (0:ℝ)≤p.n)
        apply (div_le_iff₀ (by nlinarith only [high,hn])).mpr
        nlinarith only [high,hn]
      have small : 1/(100*(p.n:ℝ))≤1 := (div_le_one (by positivity)).mpr (by linarith only [hn])
      have cu : (p.R/p.γ)^2≤10 := by
        linarith only [cap,den,min_le_left (1/(100*(p.n:ℝ))) ((p.n:ℝ)*p.ε/2^22),small]
      obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticFourthRange.lower I hp.1.2.1 hp.1.1 hp.2 np hc cu acc η hη
      refine ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (miss _ ?_)⟩
      unfold firstRange at region
      dsimp only at region
      rw [ite_eq_right region,ite_eq_left (And.intro hn (And.intro hc (And.intro cap acc)))] at fresh
      exact fresh
    unfold firstRange at region
    unfold nextRange at next
    dsimp only at region next
    rw [ite_eq_right region,ite_eq_right next] at fresh
    by_cases wide : polynomialRange p
    · obtain ⟨I⟩:=hp.1.2.2
      obtain ⟨hn,hc,cap,acc⟩:=wide
      obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticFourthWideRange.lower I hp.1.2.1 hp.1.1 hp.2 hn hc cap acc η hη
      refine ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (miss _ ?_)⟩
      rw [ite_eq_left (And.intro hn (And.intro hc (And.intro cap acc)))] at fresh
      exact fresh
    unfold polynomialRange at wide
    dsimp only at wide
    rw [ite_eq_right wide] at fresh
    by_cases cubic : cubicRange p
    · obtain ⟨I⟩:=hp.1.2.2
      obtain ⟨hn,hc,cap,acc⟩:=cubic
      obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticFifthPolynomialPair.lower I hp.1.2.1 hp.1.1 hp.2 hn hc cap acc η hη
      refine ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (miss _ ?_)⟩
      rw [ite_eq_left (And.intro hn (And.intro hc (And.intro cap acc)))] at fresh
      exact fresh
    unfold cubicRange at cubic
    dsimp only at cubic
    rw [ite_eq_right cubic] at fresh
    by_cases group : groupRange p
    · obtain ⟨I⟩:=hp.1.2.2
      have hit:=LongTails.Proofs.SeparableLogisticGroupRange.lower I hp.1.2.1 hp.1.1 hp.2 group η hη (b (0:Fin 1))
      unfold groupRange at group
      dsimp only at group
      rw [ite_eq_left group] at fresh
      obtain ⟨D,miss⟩:=hit fresh
      exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b miss⟩
    unfold groupRange at group
    dsimp only at group
    rw [ite_eq_right group] at fresh
    by_cases near : (p.n:ℕ)=4 ∧ 8≤(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤10
    · rw [ite_eq_left near] at fresh
      obtain ⟨P⟩:=hp.1.2.2
      obtain ⟨hR,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hp.1.2.1
      obtain curve|line:=le_max_iff.mp fresh
      · obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticFourContactLower.hard P hR hp.1.2.1 hp.1.1 hp.2
          near.1 near.2.1 near.2.2 η hη _ curve
        exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b miss⟩
      · obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticFourSeedHard.capped P hR hp.1.2.1 hp.1.1 hp.2
          near.1 (by linarith only [near.2.1]) near.2.2 η hη
        exact ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (miss _ line)⟩
    rw [ite_eq_right near] at fresh
    by_cases four : (p.n:ℕ)=4 ∧ 7<(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤9
    · rw [ite_eq_left four] at fresh
      obtain ⟨I⟩:=hp.1.2.2
      obtain ⟨hR,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
      obtain ⟨D,miss⟩:=LongTails.Proofs.SeparableLogisticFourSeedHard.hard I hR hp.1.2.1 hp.1.1 hp.2
        four.1 four.2.1 four.2.2 η hη
      refine ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b (miss _ ?_)⟩
      rwa [show (1:ℝ)/(((p.R/p.γ)^2-7)/64)=64/((p.R/p.γ)^2-7) by rw [div_div_eq_mul_div];norm_num]
    rw [ite_eq_right four] at fresh
    obtain ⟨D⟩:=hp.1.2.2
    refine ⟨D,exactOracle D,fun _ _ _=>rfl,misses D η b ?_⟩
    rw [Nat.le_zero.mp fresh,Function.iterate_zero_apply]
    exact hp.2.trans_eq (LongTails.Proofs.SeparableLogisticExecution.loss_zero (p:=p) D.val).symm
  by_cases hfirst : b (0 : Fin 1)≤LongTails.Proofs.SeparableLogisticFirstWitness.count p
  · obtain ⟨I⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticFirstWitness.at_budget I hR hp.1.2.1 hp.2 η hη _ hfirst
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  by_cases pad : b (0 : Fin 1)≤LongTails.Proofs.SeparableLogisticThreeSamplePadding.count p
  · obtain ⟨P⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hp.1.2.1
    have pos : 0<b (0 : Fin 1) := (Nat.zero_le _).trans_lt (not_le.mp hfirst)
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticThreeSamplePadding.at_budget P hR hp.1.2.1 hp.1.1 hp.2 hη pos pad
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  by_cases seam : b (0 : Fin 1)≤LongTails.Proofs.SeparableLogisticPaddedHighWindow.count p
  · obtain ⟨I⟩ := hp.1.2.2
    obtain ⟨rp,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticPaddedHighWindow.hard I rp hp.1.2.1 hp.1.1 hp.2 hη _ seam
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  have horig := (le_max_iff.mp bound).resolve_left
    (fun h => pad ((le_max_iff.mp ((le_max_iff.mp h).resolve_right seam)).resolve_left hfirst))
  by_cases triple : LongTails.Algorithms.SeparableLogisticThreeSampleRate.regime p
  · have range : (p.n:ℕ)=3 ∧ 33/4+1/10^6≤((p.R/p.γ)^2) ∧ 16384≤Real.log (1/p.ε) ∧ 2*Real.log ((p.R/p.γ)^2)+Real.log (Real.log (1/p.ε))+320≤Real.log (1/p.ε) := triple
    rw [ite_eq_left range] at horig
    obtain ⟨I⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
    obtain ⟨D,h⟩ := LongTails.Proofs.SeparableLogisticThreeSampleBudget.hard I hR hp.1.2.1 hp.1.1 hp.2 triple.1 triple.2.1 triple.2.2.1 triple.2.2.2 hη _ horig
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b h⟩
  have neg : ¬((p.n:ℕ)=3 ∧ 33/4+1/10^6≤((p.R/p.γ)^2) ∧ 16384≤Real.log (1/p.ε) ∧ 2*Real.log ((p.R/p.γ)^2)+Real.log (Real.log (1/p.ε))+320≤Real.log (1/p.ε)) := triple
  rw [ite_eq_right neg] at horig
  by_cases square : LongTails.Algorithms.SeparableLogisticDistributionRate.squareRange p
  · dsimp only [LongTails.Algorithms.SeparableLogisticDistributionRate.squareRange] at square
    rw [ite_eq_left square] at horig
    obtain ⟨I⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticSquareHorizon.hard I hR hp.1.2.1 hp.1.1 hp.2 square hη _ horig
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  dsimp only [LongTails.Algorithms.SeparableLogisticDistributionRate.squareRange] at square
  rw [ite_eq_right square] at horig
  have rangeEq := LongTails.Proofs.SeparableLogisticFeasibleRegime.range_formula p
  dsimp only at rangeEq
  by_cases hot : LongTails.Algorithms.SeparableLogisticDistributionRate.sampleRange p
  · rw [ite_eq_left (rangeEq.mp hot)] at horig
    obtain ⟨I⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
    have hn := LongTails.Proofs.SeparableLogisticFeasibleRegime.two_of_range hp.1.1 hp.2 hot
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticPracticalLower.hard I hR hp.1.2.1
      hp.1.1 hp.2 hn hη _ horig
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  rw [ite_eq_right (fun h => hot (rangeEq.mpr h))] at horig
  by_cases hbnd : (p.n:ℕ)=3 ∧ 33/4<(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤33/4+1/10^6
  · rw [ite_eq_left hbnd] at horig
    obtain ⟨I⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticBoundaryLower.hard I hbnd.1 hR hp.1.2.1 hp.1.1 hp.2
      ((p.R/p.γ)^2-33/4) (by ring) (sub_pos.mpr hbnd.2.1) (by linarith only [hbnd.2.2]) η hη _ horig
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  rw [ite_eq_right hbnd] at horig
  by_cases hn₂ : (p.n:ℕ)=2
  · obtain ⟨I⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
    have h := horig
    simp only [ite_eq_left hn₂] at h
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticPlanarBudget.hard I hn₂ hR hp.1.2.1 hp.1.1 hp.2 η hη _ h
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  by_cases hc : 7*p.R ≤ 10*p.γ
  · obtain ⟨I⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
    have h := horig
    simp only [ite_eq_right hn₂,ite_eq_left hc] at h
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticMinority.critical_at_budget I hp.1.1 hp.2 hp.1.2.1 hR
      hη hc _ h
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  let F := LongTails.Proofs.SeparableLogisticRepeatedBudget.count p
  by_cases ht : b (0 : Fin 1) ≤ F
  · obtain ⟨P⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled P hp.1.2.1
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticRepeatedBudget.hard P hR hp.1.2.1 hp.1.1 hp.2 η hη _ ht
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  · have hh := horig
    simp only [ite_eq_right hn₂,ite_eq_right hc] at hh
    obtain hb'|hh := le_max_iff.mp hh
    · split at hb'
      next h₁ =>
        obtain ⟨I⟩ := hp.1.2.2
        obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
        obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticPaddedBounds.planar h₁.1 hR hp.1.2.1
          h₁.2.1 hp.1.1 h₁.2.2 η hη _ hb'
        exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
      next _ => exact (ht (hb'.trans (Nat.zero_le _))).elim
    obtain h|hh := le_max_iff.mp hh
    · split at h
      next hn =>
        obtain ⟨I⟩ := hp.1.2.2
        obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
        have hg := div_pos hp.1.2.1 hR
        have hγR : p.γ/p.R ≤ 1 := by
          rw [div_le_one hR]
          let i : Fin p.n := 0
          have hr := (LongTails.Proofs.SeparableLogisticComparator.norm_signed_le I.val i).trans_eq I.property.2
          have hm := (LongTails.Proofs.SeparableLogisticAngles.pair_margin I i i).trans (norm_add_le _ _)
          linarith only [hr,hm]
        have hc : (p.R/p.γ)^2=1/(p.γ/p.R)^2 := by field_simp
        rw [hc] at hn h
        obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticBalancedHorizon.proxy I hg hγR hR
          (by field_simp) hη (H := 1/Real.sqrt p.ε)
          (by rw [div_pow,one_pow,Real.sq_sqrt hp.1.1.le]; field_simp [hp.1.1.ne'])
          (by positivity [hp.1.1]) (b (0 : Fin 1)) hn h
        exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
      next _ => exact (ht (h.trans (Nat.zero_le _))).elim
    obtain h|h := le_max_iff.mp hh
    · obtain ⟨I⟩ := hp.1.2.2
      obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
      obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticPaddedPolynomial.hard I hR hp.1.2.1
        hp.1.1 hp.2 η hη _ h
      exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
    · obtain h|h := le_max_iff.mp h
      · obtain ⟨I⟩ := hp.1.2.2
        obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
        by_cases hm : 512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512 ∧ p.γ/p.R ≤ 7/10
        · rw [ite_eq_left hm] at h
          by_cases hs : p.γ/p.R ≤ 1/8
          · obtain ⟨D,hD⟩ := instance_at_budget p hp.1.1 hp.2 hp.1.2.1 hp.1.2.2 η hη (b (0 : Fin 1))
              (by
                rw [ite_eq_left ⟨hm.1,hm.2.1,hs⟩]
                exact h.trans (profile_floor (by positivity) hp.1.1 hm.2.1 hR hp.1.2.1))
            exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
          · obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticMinority.at_budget I hm.1 hp.1.1 hp.2
              hp.1.2.1 hR (le_of_not_ge hs) hm.2.2 hη _ h
            exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
        · rw [ite_eq_right hm] at h
          obtain ⟨D,hD⟩ := instance_at_budget p hp.1.1 hp.2 hp.1.2.1 hp.1.2.2 η hη (b (0 : Fin 1))
            (by
              rw [ite_eq_right (show ¬(512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512 ∧ p.γ/p.R ≤ 1/8) from
                fun w => hm ⟨w.1,w.2.1,by linarith only [w.2.2]⟩)]
              convert h using 1; norm_num)
          exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
      · apply (ht _).elim
        simpa only [F,LongTails.Proofs.SeparableLogisticRepeatedBudget.count,LongTails.Proofs.SeparableLogisticRepeatedBudget.term,LongTails.Proofs.SeparableLogisticHotBudget.term,LongTails.Proofs.SeparableLogisticPaddedDepth.depth,show (2:ℝ)^22=4194304 by norm_num, show ∀ a : ℕ,max 1 a-1=a-1 from fun _ => by omega] using h

end OracleTemplate.SeparableLogisticLossGDLowerBound
