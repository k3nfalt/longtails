import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticUniformHitting
import LongTails.Proofs.SeparableLogisticGainBudget
import LongTails.Proofs.SeparableLogisticBinomialRegime

open MeasureTheory
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticUniformRates
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticUniformHitting

namespace OracleTemplate.SeparableLogisticLossGD

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := (p.R/p.γ)^2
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

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  have hcount (p : Params) (D : Instance p) (hR : 0<p.R) (hγ : 0 < p.γ) : horizon p ≤ budget p (0:Fin 1) := by
    unfold budget horizon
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
  refine ⟨uniformAlgorithm,?_,?_⟩
  · intro p hp D O hO
    obtain ⟨⟨hε,hγ,_⟩,he⟩ := hp
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hγ
    apply Filter.Eventually.of_forall
    intro s
    change loss D.val (execute O (gd p (uniformRate p)) (fun _ => budget p (0:Fin 1)) s.1 s.2) ≤ p.ε
    apply (congrArg (loss D.val) (execute_stopped p D (uniformRate p) O hO
      (budget p (0:Fin 1)) s.1 s.2)).le.trans
    exact LongTails.Proofs.SeparableLogisticAccuracyRange.stopped_later _ _ (hcount p D hR hγ) (hit D hR hγ hε he).2
  · intro p hp
    obtain ⟨⟨hε,hγ,⟨D⟩⟩,he⟩ := hp
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled D hγ
    exact ⟨uniformRate p,(hit D hR hγ hε he).1,rfl⟩

end OracleTemplate.SeparableLogisticLossGD
