import LongTails.Proofs.SeparableLogisticIntervals.Public
import LongTails.Proofs.SeparableLogisticThreeRow.Execution
import LongTails.Proofs.SeparableLogisticIsotonic.CentralUpper
import LongTails.Proofs.SeparableLogisticFourContactChoice
import LongTails.Proofs.SeparableLogisticSingleHelperExecution
import LongTails.Proofs.SeparableLogisticGroupRange
import LongTails.Proofs.SeparableLogisticFifthWideRange
import LongTails.Proofs.SeparableLogisticFourthWideRange
import LongTails.Proofs.SeparableLogisticFaceRange
import LongTails.Proofs.SeparableLogisticFourthCriticalRange
import LongTails.Proofs.SeparableLogisticLowerExecution
import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticUniformHitting
import LongTails.Proofs.SeparableLogisticGainBudget
import LongTails.Proofs.SeparableLogisticBinomialRegime

open MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticUniformRates
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticUniformHitting

open LongTails.Algorithms.SeparableLogisticPrecisionRates (firstRange nextRange polynomialRange cubicRange groupRange centeredRange singleRange fourRange)

namespace OracleTemplate.SeparableLogisticLossGD

open scoped Classical in
noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := (p.R/p.γ)^2
  let L := Real.log (2/p.ε)
  let k := ⌊c⌋₊-1
  let C₂ := 2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2)
  let C₃ := 3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)
  let C₄ := 4+(p.n:ℝ)^2/(((p.n:ℝ)-4)^2-4)
  let T :=
    let Δ := Real.log 2-p.ε
    let C := if (p.n:ℕ)≤2 then 9 else 2+2/((p.n:ℝ)-2)
    let H := 1/Real.sqrt p.ε
    let L₀ := 1+Real.log H
    let H₀ := max (p.n:ℝ) H
    let g₀ := p.γ/(2*p.R)
    let Z := H₀/(128*Real.log (16*H₀))
    let X := max 1 Z
    let G := X^(min 1 (g₀*Real.sqrt (Real.log X))/2^30)
    if (p.n:ℕ)=3 ∧ 33/4+1/10^6≤c ∧ 3≤H then ⌈c*min (2144*H) (2^62*c*(1+Real.log (max 1 (H/c))))⌉₊
    else if c<C then 1
    else if 4≤(p.n:ℕ) ∧ (p.n:ℝ)≤H ∧ H≤c then ⌈2144*c*H⌉₊
    else if 128*L₀≤(p.n:ℝ) ∧ (p.n:ℝ)≤H ∧ 2^76*L₀^3≤c then ⌈2144*c*H⌉₊
    else if H₀≤(p.n:ℝ)*G then
      let β := max 0 (1-2/c)
      let M := min (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)
      let T := 128+⌈2^30*(max 0 (c-2)*Δ*M)⌉₊
      if (p.n:ℕ)=3 ∧ c≤33/4 then min (10^8) T else T
    else if (p.n:ℕ)=3 ∧ 33/4<c ∧ c≤33/4+1/10^6 then
      let d := c-33/4
      2+10^8*(4+⌊24*Real.log (2/p.ε)/Real.log (1/d)⌋₊)
    else if Δ ≤ 1/32 then ⌈1024*c*Δ⌉₊
    else if (p.n:ℕ)=2 then ⌈65536*Δ*c*(1+Real.log (min c (1/p.ε)))⌉₊+1
    else if 7*p.R ≤ 10*p.γ then
      let β := 1-2*(p.γ/p.R)^2
      ⌈2^24*β*min (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)⌉₊+6
    else if 3-1/(512*(p.n:ℝ)) ≤ 9*(p.γ/p.R)^2 then
      ⌈10000*min (p.n:ℝ) (Real.log (2/p.ε)/p.ε)⌉₊+3
    else
      let N := (p.n:ℝ)
      let L := Real.log (16*c*max N (1/p.ε))
      let d := Real.log (1+1/(8*c))
      let J := ⌊Real.log (min (16*c) (max 2 (2/(N*p.ε))))/d⌋₊+1
      let K := ⌊L/d⌋₊+2
      let u := max g₀ (g₀^(2/3:ℝ)/1024)
      let Y := max 1 (Z/N)
      let V := max (Y^(Real.log (1+u/32)/Real.log 4)) G
      let r := ⌊c-1/(512*N*c)⌋₊-2
      let J₀ := ⌊Real.log (16*c)/Real.log 2⌋₊+1
      let K₀ := ⌊L/Real.log 2⌋₊+1
      let T := ⌈16*N*c⌉₊+2*J₀*(∑ i : Fin (r+1),LongTails.Theorems.SeparableLogisticLossGD.binom K₀ i)+2
      let S := min T (min (⌈32*N*c⌉₊+2*J*K^((p.n:ℕ)-2))
        (min ⌈2144*c*Real.log (2/p.ε)/p.ε⌉₊ ⌈40000*c*(N+H₀/V)⌉₊))
      if (p.n:ℕ)=3 ∧ c≤33/4 then min (10^8) S else S
  let q := max 2 (3-4/c)+1/100
  let B :=
    if 4≤(p.n:ℕ) ∧ (p.n:ℕ)≤21 ∧
      c≤max (3+8/(2*(p.n:ℝ)-3)) (1+(99/25+2*(p.n:ℝ)*q-((p.n:ℝ)-2)^2)/q^2) then min T (2^24*(p.n:ℕ)+4)
    else if 4≤(p.n:ℕ) ∧ 3≤c ∧ c≤16/5 ∧ (p.n:ℝ)*p.ε<Real.log 2 then min T (⌈2^33*((p.n:ℝ)+L/Real.log (4/max p.ε (c-C₂)))⌉₊)
    else if 10^6≤(p.n:ℝ) ∧ 16/5≤c ∧ c≤C₃+min (1/(100*(p.n:ℝ))) ((p.n:ℝ)*p.ε/2^22) ∧ (p.n:ℝ)*p.ε<Real.log 2 then min T (⌈64*((p.n:ℝ)+L)⌉₊)
    else if 10^6≤(p.n:ℝ) ∧ 16/5≤c ∧ c≤5 ∧ (p.n:ℝ)*p.ε<Real.log 2 then min T (⌈2^19*((p.n:ℝ)+L+(L/Real.log (4/max p.ε (c-C₃)))^2)⌉₊)
    else if 10^6≤(p.n:ℝ) ∧ 5≤c ∧ c≤6 ∧ (p.n:ℝ)*p.ε<Real.log 2 then min T (⌈2^38*((p.n:ℝ)+L^2+(L/Real.log (4/max p.ε (c-C₄)))^3)⌉₊)
    else if 6<c ∧ 2^30*(k:ℝ)^4≤p.n ∧ (p.n:ℝ)*p.ε<Real.log 2 then
      let C := (k:ℝ)+(p.n:ℝ)^2/(((p.n:ℝ)-k)^2-k)
      let X := L/Real.log (4/max p.ε (c-C))
      min T ⌈16*c*p.n+(2^25*L)^(k-2)+(2^25*X)^(k-1)⌉₊
    else if (p.n:ℕ)=4 ∧ 8≤c ∧ c≤10 then
      let X := L/Real.log (4/max p.ε (c-9))
      let Q := ⌈2^54*(L+X^2)⌉₊
      min T (if c<9 then min ⌈2^44*L/(9-c)⌉₊ Q else Q)
    else if (p.n:ℕ)=4 ∧ c<9 then min T ⌈2^44*L/(9-c)⌉₊
    else T
  let W := fun A : ℝ => (Finset.range (⌊A*c⌋₊+1)).sup (fun k => if LongTails.Theorems.SeparableLogisticContact.admissible A c k then k else 0)
  let s := fun k : ℕ => (2:ℝ)^k*(p.n:ℝ)
  let K := ⌈c/((p.n:ℝ)*p.ε)⌉₊
  let j := (Finset.range (K+1)).inf' ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
    (fun k => if c≤s k*p.ε*(W (131072*s k):ℝ) then k else K)
  let h := s j
  let E :=
    if 4≤(p.n:ℕ) then
      let l := 1+Real.log (8192*(p.n:ℝ)*c^3/p.ε)
      min B (⌈2^20*c^2*((p.n:ℝ)+Real.log (16*c))*l^2⌉₊*(1+⌈16*c*l⌉₊)^((p.n:ℕ)-4))
    else B
  let J := ⌈Real.log (16*c*max (p.n:ℝ) (1/p.ε))/Real.log 2⌉₊
  let N : ℕ := p.n
  let Z := ⌈16*(p.n:ℝ)*c⌉₊+LongTails.Theorems.SeparableLogisticIntervals.binom (N+J) N*
    LongTails.Theorems.SeparableLogisticIntervals.binom (N+⌈2700*c⌉₊) N+1
  min E (min ⌈2^35*(1+(p.n:ℝ)*c+c/(h*p.ε))⌉₊ Z)

set_option maxHeartbeats 500000 in
theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  classical
  let fallback (p:Params):=min (horizon p) (LongTails.Algorithms.SeparableLogisticPrecisionRates.target p)
  have hcount (p : Params) (D : Instance p) (hR : 0<p.R) (hγ : 0 < p.γ) (m:ℕ) (limited:m≤LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p) (old:m≤fallback p)
      (central:m≤LongTails.Algorithms.SeparableLogisticContactStep.count p)
      (extra:4≤(p.n:ℕ) → m≤LongTails.Algorithms.SeparableLogisticThreeRowRate.proposed p) : m≤budget p (0:Fin 1) := by
    unfold budget
    dsimp only
    rw [show (2:ℝ)^35=34359738368 by norm_num]
    apply le_min _ (le_min central limited)
    apply LongTails.Proofs.SeparableLogisticIsotonic.CentralUpper.choose_old extra
    apply old.trans
    dsimp only [fallback]
    unfold LongTails.Algorithms.SeparableLogisticPrecisionRates.target
    dsimp only
    unfold firstRange nextRange polynomialRange cubicRange groupRange centeredRange singleRange fourRange
    dsimp only
    by_cases small : centeredRange p
    all_goals dsimp only [centeredRange] at small
    all_goals first
      | rw [ite_eq_left small,ite_eq_left small];apply min_le_min_right
      | rw [ite_eq_right small,ite_eq_right small]
        by_cases f : 4≤(p.n:ℕ) ∧ 3≤(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤16/5 ∧ (p.n:ℝ)*p.ε<Real.log 2
        all_goals first
          | rw [ite_eq_left f,ite_eq_left f]
            apply min_le_min_right
          | rw [ite_eq_right f,ite_eq_right f]
            by_cases g : 10^6≤(p.n:ℝ) ∧ 16/5≤(p.R/p.γ)^2 ∧
              (p.R/p.γ)^2≤3+(p.n:ℝ)^2/(((p.n:ℝ)-3)^2-3)+min (1/(100*(p.n:ℝ))) ((p.n:ℝ)*p.ε/2^22) ∧ (p.n:ℝ)*p.ε<Real.log 2
            all_goals first
              | rw [ite_eq_left g,ite_eq_left g]
                apply min_le_min_right
              | rw [ite_eq_right g,ite_eq_right g]
                by_cases wide : 10^6≤(p.n:ℝ) ∧ 16/5≤(p.R/p.γ)^2 ∧
                  (p.R/p.γ)^2≤5 ∧ (p.n:ℝ)*p.ε<Real.log 2
                all_goals first
                  | rw [ite_eq_left wide,ite_eq_left wide]
                    apply min_le_min_right
                  | rw [ite_eq_right wide,ite_eq_right wide]
                    by_cases cubic : 10^6≤(p.n:ℝ) ∧ 5≤(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤6 ∧ (p.n:ℝ)*p.ε<Real.log 2
                    all_goals first
                      | rw [ite_eq_left cubic,ite_eq_left cubic];apply min_le_min_right
                      | rw [ite_eq_right cubic,ite_eq_right cubic]
                        by_cases large : 6<(p.R/p.γ)^2 ∧ 2^30*((⌊(p.R/p.γ)^2⌋₊-1:ℕ):ℝ)^4≤p.n ∧ (p.n:ℝ)*p.ε<Real.log 2
                        all_goals first
                          | rw [ite_eq_left large,ite_eq_left large];apply min_le_min_right
                          | rw [ite_eq_right large,ite_eq_right large]
                            by_cases four : (p.n:ℕ)=4 ∧ 8≤(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤10
                            all_goals first
                              | rw [ite_eq_left four,ite_eq_left four];apply min_le_min_right
                              | rw [ite_eq_right four,ite_eq_right four]
                                by_cases single : (p.n:ℕ)=4 ∧ (p.R/p.γ)^2<9
                                all_goals first
                                  | rw [ite_eq_left single,ite_eq_left single];apply min_le_min_right
                                  | simp only [ite_eq_right single,min_self]
    all_goals
      unfold horizon
      dsimp only
      by_cases thermal : LongTails.Algorithms.SeparableLogisticThermalRate.regime p
      · simp only [ite_eq_left thermal,ite_eq_left (show (p.n:ℕ)=3 ∧ 33/4+1/10^6≤(p.R/p.γ)^2 ∧ 3≤1/Real.sqrt p.ε from thermal)]
        exact le_rfl
      have cold : ¬((p.n:ℕ)=3 ∧ 33/4+1/10^6≤(p.R/p.γ)^2 ∧ 3≤1/Real.sqrt p.ε) := thermal
      simp only [ite_eq_right thermal,ite_eq_right cold]
      rw [← show LongTails.Algorithms.SeparableLogisticFirstRate.limit p =
        (if (p.n:ℕ)≤2 then 9 else 2+2/((p.n:ℝ)-2)) from rfl]
      by_cases ha : (p.R/p.γ)^2<LongTails.Algorithms.SeparableLogisticFirstRate.limit p
      · simp only [ite_eq_left ha,Nat.le_refl]
      simp only [ite_eq_right ha]
      let H:=1/Real.sqrt p.ε
      let c:=(p.R/p.γ)^2
      by_cases window : 4≤(p.n:ℕ) ∧ (p.n:ℝ)≤H ∧ H≤c
      · have sq : squareStep p:=⟨window.2.1,Or.inr ⟨window.1,window.2.2⟩⟩
        dsimp only [H,c] at window
        simp only [ite_eq_left sq,ite_eq_left window,Nat.le_refl]
      dsimp only [H,c] at window
      simp only [ite_eq_right window]
      by_cases many : 128*(1+Real.log H)≤(p.n:ℝ) ∧ (p.n:ℝ)≤H ∧ 2^76*(1+Real.log H)^3≤c
      · have sq : squareStep p:=⟨many.2.1,Or.inl ⟨many.1,many.2.2⟩⟩
        dsimp only [H,c] at many
        simp only [ite_eq_left sq,ite_eq_left many,Nat.le_refl]
      have no : ¬squareStep p:=by
        rintro ⟨nh,alt⟩
        rcases alt with ⟨a,b⟩ | ⟨a,b⟩
        · exact many ⟨a,nh,b⟩
        · exact window ⟨a,nh,b⟩
      dsimp only [H,c] at many
      simp only [ite_eq_right no,ite_eq_right many]
      have rangeEq := LongTails.Proofs.SeparableLogisticFeasibleRegime.range_formula p
      dsimp only at rangeEq
      by_cases practical : LongTails.Algorithms.SeparableLogisticDistributionRate.sampleRange p
      · simp only [ite_eq_left practical,ite_eq_left (rangeEq.mp practical)]; exact le_rfl
      simp only [ite_eq_right practical,ite_eq_right (fun h => practical (rangeEq.mpr h))]
      by_cases boundary : (p.n:ℕ)=3 ∧ 33/4<(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤33/4+1/10^6
      · simp only [ite_eq_left boundary]; exact le_rfl
      simp only [ite_eq_right boundary]
      split_ifs with hcoarse hn hangle hg htri <;> try exact le_rfl
      all_goals try apply min_le_min_left
      all_goals
        apply min_le_min
        · unfold LongTails.Algorithms.SeparableLogisticBinomialRate.count
          dsimp only
          rw [LongTails.Proofs.SeparableLogisticBinomialRegime.formula]
          exact le_rfl
        apply min_le_min
        · apply LongTails.Proofs.SeparableLogisticUniformExecution.overhead (by exact_mod_cast p.n.pos)
          rw [div_pow,le_div_iff₀ (sq_pos_of_pos hγ)]
          nlinarith only [lt_of_not_ge (LongTails.Proofs.SeparableLogisticFirstScore.outside hγ ha),sq_nonneg p.γ]
        · refine min_le_min ?_ (LongTails.Proofs.SeparableLogisticGainBudget.suffices_count D hγ hR)
          unfold generalCount
          dsimp only
          split_ifs
          all_goals
            apply (min_le_left _ _).trans
            apply Nat.ceil_mono
            rw [mul_div_assoc]
            apply mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  let η:=( LongTails.Algorithms.SeparableLogisticPrecisionRates.rate )
  have previous (p : Params) (hp : spec.valid p) (D : Instance p) (old:¬LongTails.Algorithms.SeparableLogisticContactStep.useContact p)
      (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
      0<η p ∧ ∀ (s : (gd p (η p)).Seed) (ξ : (k : ℕ) → O.Seed k),
        loss D.val (execute O (gd p (η p)) (fun _=>LongTails.Algorithms.SeparableLogisticThreeRowRate.oldCount p) s ξ)≤p.ε := by
    obtain ⟨⟨hε,hγ,_⟩,he⟩:=hp
    obtain ⟨hR,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hγ
    let T:=LongTails.Algorithms.SeparableLogisticPrecisionRates.target p
    have cost:=le_min (le_refl (fallback p)) (le_of_not_gt old)
    change min (horizon p) T≤LongTails.Algorithms.SeparableLogisticThreeRowRate.oldCount p at cost
    by_cases old : horizon p≤T
    · have r : η p=uniformRate p := ite_eq_left old
      rw [min_eq_left old] at cost
      rw [r]
      refine ⟨(hit D hR hγ hε he).1,fun s ξ=>?_⟩
      rw [execute_stopped p D (uniformRate p) O hO]
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost (hit D hR hγ hε he).2
    rw [min_eq_right (le_of_not_ge old)] at cost
    by_cases small : centeredRange p
    · have suff:=LongTails.Proofs.SeparableLogisticFirstFaceSmallExecution.success_extended D hγ hε (Or.inr small) O hO
      have rateEq : η p=LongTails.Algorithms.SeparableLogisticPrecisionRates.Few.scale p*(p.n:ℝ)/p.R^2 := by
        unfold η LongTails.Algorithms.SeparableLogisticPrecisionRates.rate
        rw [ite_eq_right old,ite_eq_left small]
      unfold T LongTails.Algorithms.SeparableLogisticPrecisionRates.target at cost
      dsimp only at cost
      rw [ite_eq_left small] at cost
      rw [rateEq];refine ⟨suff.1,fun s ξ=>?_⟩
      have reach:=suff.2 s ξ
      rw [execute_stopped p D _ O hO] at reach ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost reach
    by_cases first : firstRange p
    · obtain ⟨hn,hc,cu,acc⟩:=first
      have key : firstRange p:=⟨hn,hc,cu,acc⟩
      have suff:=LongTails.Proofs.SeparableLogisticFaceRange.upper D hγ hε hn hc cu
        (acc.le.trans (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two])) O hO
      have r : η p=LongTails.Algorithms.SeparableLogisticPrecisionRates.First.rate p := by
        unfold η LongTails.Algorithms.SeparableLogisticPrecisionRates.rate
        rw [ite_eq_right old,ite_eq_right small,ite_eq_left key]
      have h : T=LongTails.Proofs.SeparableLogisticModerateFaceCommon.budget p := by
        unfold T LongTails.Algorithms.SeparableLogisticPrecisionRates.target
        dsimp only
        rw [ite_eq_right small,ite_eq_left key]
        rfl
      rw [h] at cost
      rw [r]
      refine ⟨suff.1,fun s ξ=>?_⟩
      have hit:=suff.2 s ξ
      rw [execute_stopped p D _ O hO] at hit ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost hit
    by_cases next : nextRange p
    · obtain ⟨hn,hc,cap,acc⟩:=next
      have key : nextRange p:=⟨hn,hc,cap,acc⟩
      have suff:=LongTails.Proofs.SeparableLogisticFourthCriticalRange.upper D hγ hε he hn cap
        (acc.le.trans (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two])) O hO
      have r : η p=LongTails.Algorithms.SeparableLogisticFourthCriticalRate.rate p := by
        unfold η LongTails.Algorithms.SeparableLogisticPrecisionRates.rate
        rw [ite_eq_right old,ite_eq_right small,ite_eq_right first,ite_eq_left key]
      have h : T=⌈64*((p.n:ℝ)+Real.log (2/p.ε))⌉₊ := by
        unfold T LongTails.Algorithms.SeparableLogisticPrecisionRates.target
        dsimp only
        rw [ite_eq_right small,ite_eq_right first,ite_eq_left key]
      rw [h] at cost
      rw [r]
      refine ⟨suff.1,fun s ξ=>?_⟩
      have hit:=suff.2 s ξ
      rw [execute_stopped p D _ O hO] at hit ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost hit
    by_cases wide : polynomialRange p
    · obtain ⟨hn,hc,cap,acc⟩:=wide
      have suff:=LongTails.Proofs.SeparableLogisticFourthWideRange.upper D hγ hε hn cap
        (acc.le.trans (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two])) O hO
      have r : η p=LongTails.Algorithms.SeparableLogisticFourthPulseRate.combined p := by
        unfold η LongTails.Algorithms.SeparableLogisticPrecisionRates.rate
        rw [ite_eq_right old,ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_left (show polynomialRange p from ⟨hn,hc,cap,acc⟩)]
      unfold T LongTails.Algorithms.SeparableLogisticPrecisionRates.target at cost
      dsimp only at cost
      rw [ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_left (show polynomialRange p from ⟨hn,hc,cap,acc⟩)] at cost
      rw [r]
      refine ⟨suff.1,fun s ξ=>?_⟩
      have hit:=suff.2 s ξ
      rw [execute_stopped p D _ O hO] at hit ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost hit
    by_cases cubic : cubicRange p
    · obtain ⟨hn,hc,cap,acc⟩:=cubic
      have suff:=LongTails.Proofs.SeparableLogisticFifthWideRange.upper D hγ hε hn cap
        (acc.le.trans (by linarith only [Real.log_le_sub_one_of_pos zero_lt_two])) O hO
      have r : η p=LongTails.Algorithms.SeparableLogisticFifthPulseRate.combined p := by
        unfold η LongTails.Algorithms.SeparableLogisticPrecisionRates.rate
        rw [ite_eq_right old,ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_right wide,ite_eq_left (show cubicRange p from ⟨hn,hc,cap,acc⟩)]
      unfold T LongTails.Algorithms.SeparableLogisticPrecisionRates.target at cost
      dsimp only at cost
      rw [ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_right wide,ite_eq_left (show cubicRange p from ⟨hn,hc,cap,acc⟩)] at cost
      rw [r]
      refine ⟨suff.1,fun s ξ=>?_⟩
      have hit:=suff.2 s ξ
      rw [execute_stopped p D _ O hO] at hit ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost hit
    by_cases group : groupRange p
    · have suff:=LongTails.Proofs.SeparableLogisticGroupRange.upper D hγ hε group O hO
      have rateEq : η p=LongTails.Algorithms.SeparableLogisticGroupRate.combined p ((⌊(p.R/p.γ)^2⌋₊-1)-2) := by
        unfold η LongTails.Algorithms.SeparableLogisticPrecisionRates.rate
        rw [ite_eq_right old,ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_right wide,ite_eq_right cubic,ite_eq_left group]
      unfold T LongTails.Algorithms.SeparableLogisticPrecisionRates.target at cost
      dsimp only at cost
      rw [ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_right wide,ite_eq_right cubic,ite_eq_left group] at cost
      rw [rateEq];refine ⟨suff.1,fun s ξ=>?_⟩
      have reach:=suff.2 s ξ
      rw [execute_stopped p D _ O hO] at reach ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost reach
    by_cases four : fourRange p
    · have suff:=LongTails.Proofs.SeparableLogisticFourContactChoice.success D hγ hε he four.1 four.2.2 O hO
      have rateEq : η p=LongTails.Algorithms.SeparableLogisticFourContactChoice.rate p := by
        unfold η LongTails.Algorithms.SeparableLogisticPrecisionRates.rate
        rw [ite_eq_right old,ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_right wide,ite_eq_right cubic,ite_eq_right group,ite_eq_left four]
      unfold T LongTails.Algorithms.SeparableLogisticPrecisionRates.target at cost
      dsimp only at cost
      rw [ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_right wide,ite_eq_right cubic,ite_eq_right group,ite_eq_left four] at cost
      rw [rateEq];refine ⟨suff.1,fun s ξ=>?_⟩
      have reach:=suff.2 s ξ
      rw [execute_stopped p D _ O hO] at reach ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost reach
    by_cases single : singleRange p
    · have suff:=LongTails.Proofs.SeparableLogisticSingleHelperExecution.success D hγ hε he single.1 single.2 O hO
      have rateEq : η p=LongTails.Algorithms.SeparableLogisticSingleHelperRate.rate p := by
        unfold η LongTails.Algorithms.SeparableLogisticPrecisionRates.rate
        rw [ite_eq_right old,ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_right wide,ite_eq_right cubic,ite_eq_right group,ite_eq_right four]
      unfold T LongTails.Algorithms.SeparableLogisticPrecisionRates.target at cost
      dsimp only at cost
      rw [ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_right wide,ite_eq_right cubic,ite_eq_right group,ite_eq_right four,ite_eq_left single] at cost
      rw [rateEq];refine ⟨suff.1,fun s ξ=>?_⟩
      have reach:=suff.2 s ξ
      rw [execute_stopped p D _ O hO] at reach ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost reach
    have h : T=horizon p := by
      unfold T LongTails.Algorithms.SeparableLogisticPrecisionRates.target
      dsimp only
      rw [ite_eq_right small,ite_eq_right first,ite_eq_right next,ite_eq_right wide,ite_eq_right cubic,ite_eq_right group,ite_eq_right four,ite_eq_right single]
    exact (old h.ge).elim
  let rate:=LongTails.Algorithms.SeparableLogisticContactStep.rate
  have success (p : Params) (hp : spec.valid p) (D : Instance p)
      (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
      0<rate p ∧ ∀ (s : (gd p (rate p)).Seed) (ξ : (k : ℕ) → O.Seed k),
        loss D.val (execute O (gd p (rate p)) (fun _=>LongTails.Algorithms.SeparableLogisticThreeRowRate.oldCount p) s ξ)≤p.ε := by
    by_cases useNew : LongTails.Algorithms.SeparableLogisticContactStep.useContact p
    · have eq : rate p=LongTails.Algorithms.SeparableLogisticContactStep.choice p.n ((p.R/p.γ)^2) p.ε/p.R^2:=ite_eq_left useNew
      rw [eq]
      obtain ⟨rp,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hp.1.2.1
      have c1:1≤(p.R/p.γ)^2:=by
        have obs:‖signed D.val (0:Fin p.n)‖≤p.R:=(LongTails.Proofs.SeparableLogisticComparator.norm_signed_le D.val 0).trans_eq D.property.2
        have pair:=(LongTails.Proofs.SeparableLogisticAngles.pair_margin D 0 0).trans (norm_add_le _ _)
        exact one_le_pow₀ ((one_le_div hp.1.2.1).mpr (by linarith only [pair,obs]))
      have ok:=LongTails.Proofs.SeparableLogisticIsotonic.CentralUpper.planned D hp.1.2.1 hp.1.1 c1 O hO
      have cap:=le_min (le_of_lt useNew) (le_refl (LongTails.Algorithms.SeparableLogisticContactStep.count p))
      refine ⟨ok.1,fun s ξ=>?_⟩
      have earlier:=ok.2 s ξ
      rw [execute_stopped p D _ O hO] at earlier ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cap earlier
    · have eq : rate p=η p:=ite_eq_right useNew
      rw [eq];exact previous p hp D useNew O hO
  let chosen:=LongTails.Algorithms.SeparableLogisticThreeRowRate.chosen
  have legacyHit (p : Params) (hp : spec.valid p)
      (takeOld:LongTails.Algorithms.SeparableLogisticIntervalChoice.previous p≤LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p) (D : Instance p)
      (O : Oracle (Point p) (Point p × Bool)) (law : spec.admissible p D O) :
      0<chosen p ∧ ∀ (s : (gd p (chosen p)).Seed) (ξ : (k : ℕ) → O.Seed k),
        loss D.val (execute O (gd p (chosen p)) (fun _=>budget p (0:Fin 1)) s ξ)≤p.ε := by
    obtain ⟨rp,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hp.1.2.1
    by_cases use : LongTails.Algorithms.SeparableLogisticThreeRowRate.take p
    · have cmp:=use.2.le
      change _≤min (fallback p) (LongTails.Algorithms.SeparableLogisticContactStep.count p) at cmp
      rw [LongTails.Algorithms.SeparableLogisticIntervalChoice.previous,ite_eq_left use] at takeOld
      have cap:=hcount p D rp hp.1.2.1 _ takeOld (cmp.trans (min_le_left ..)) (cmp.trans (min_le_right ..)) (fun _=>le_rfl)
      have eq : chosen p=LongTails.Algorithms.SeparableLogisticThreeRowRate.stepSize p:=ite_eq_left use
      rw [eq]
      have ok:=LogisticThreeRow.Cost.sufficient D hp.1.1 hp.1.2.1 hp.2 use.1 O law
      refine ⟨ok.1,fun s ξ=>?_⟩
      have hit:=ok.2 s ξ
      rw [execute_stopped p D _ O law] at hit ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cap hit
    · have eq : chosen p=rate p:=ite_eq_right use
      rw [eq]
      rw [LongTails.Algorithms.SeparableLogisticIntervalChoice.previous,ite_eq_right use] at takeOld
      have cap:=hcount p D rp hp.1.2.1 _ takeOld (min_le_left (fallback p) _) (min_le_right ..)
        (fun hn=>le_of_not_gt fun lt=>use ⟨hn,lt⟩)
      have ok:=success p hp D O law
      refine ⟨ok.1,fun s ξ=>?_⟩
      have hit:=ok.2 s ξ
      rw [execute_stopped p D _ O law] at hit ⊢
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cap hit
  let selected := LongTails.Algorithms.SeparableLogisticIntervalChoice.chosen
  have finalHit (p : Params) (hp : spec.valid p) (D : Instance p)
      (O : Oracle (Point p) (Point p × Bool)) (law : spec.admissible p D O) :
      0<selected p ∧ ∀ (s : (gd p (selected p)).Seed) (ξ : (k : ℕ) → O.Seed k),
        loss D.val (execute O (gd p (selected p)) (fun _=>budget p (0:Fin 1)) s ξ)≤p.ε := by
    by_cases take : LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p < LongTails.Algorithms.SeparableLogisticIntervalChoice.previous p
    · have eq : selected p=LongTails.Algorithms.SeparableLogisticIntervalChoice.stepSize p:=ite_eq_left take
      rw [eq]
      obtain ⟨rp,_⟩:=LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hp.1.2.1
      have limits:=LongTails.Proofs.SeparableLogisticIntervals.previous_le p
      have old : LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p≤min (fallback p) (LongTails.Algorithms.SeparableLogisticContactStep.count p):=
        take.le.trans limits.1
      have cap:=hcount p D rp hp.1.2.1 _ le_rfl (old.trans (min_le_left ..)) (old.trans (min_le_right ..))
        (fun hn=>take.le.trans (limits.2 hn))
      have cost:=(LongTails.Proofs.SeparableLogisticIntervals.cap_suffices D hp.1.2.1 hp.1.1).trans cap
      have ok:=LongTails.Proofs.SeparableLogisticIntervals.executed D hp.1.2.1 hp.1.1 O law
      refine ⟨ok.1,fun s ξ=>?_⟩
      let t:=LongTails.Algorithms.SeparableLogisticIntervalChoice.stepSize p
      let T:=LongTails.Algorithms.SeparableLogisticIntervalChoice.limit p.n (p.γ/(2*p.R)) (min (1/2) ((p.n:ℝ)*p.ε/2))
      have hit:loss D.val (execute O (gd p t) (fun _=>T) s ξ)≤p.ε:=ok.2 s ξ
      rw [execute_stopped p D t O law T s ξ] at hit
      rw [execute_stopped p D (LongTails.Algorithms.SeparableLogisticIntervalChoice.stepSize p) O law _ s ξ]
      exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ cost hit
    · have eq : selected p=chosen p:=ite_eq_right take
      rw [eq];exact legacyHit p hp (le_of_not_gt take) D O law
  refine ⟨LongTails.Algorithms.SeparableLogisticIntervalChoice.algorithm,?_,?_⟩
  · intro p hp D O hO
    apply Filter.Eventually.of_forall
    intro s
    exact (finalHit p hp D O hO).2 s.1 s.2
  · intro p hp
    obtain ⟨D⟩:=hp.1.2.2
    exact ⟨selected p,(finalHit p hp D (LongTails.Proofs.SeparableLogisticLowerExecution.exactOracle D) (fun _ _ _=>rfl)).1,rfl⟩

end OracleTemplate.SeparableLogisticLossGD
