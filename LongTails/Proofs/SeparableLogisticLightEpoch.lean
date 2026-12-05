import LongTails.Proofs.SeparableLogisticRunSum
import LongTails.Proofs.SeparableLogisticLightWindow

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticLightEpoch

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticPairLeak SeparableLogisticPairSteps SeparableLogisticRunSum
open SeparableLogisticLightWindow

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g : ℝ} {z : Rows x g} {B θ τ lam m₀ C : ℝ} {p q : ι} {e f : ℕ} {I : Finset ι}

omit [DecidableEq ι] in
lemma mass_add (z : Rows x g) (B : ℝ) (s t u : ℕ) (k : ι) :
    mass z B s t k+mass z B t u k=mass z B s u k := by
  dsimp only [mass];ring

lemma spill_add (z : Rows x g) (I : Finset ι) (B : ℝ) (s t u : ℕ) :
    spill z I B s t+spill z I B t u=spill z I B s u := by
  dsimp only [spill]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => mass_add z B s t u k

lemma spill_nonneg (z : Rows x g) (hg : 0≤g) (I : Finset ι) (B : ℝ) {s t : ℕ} (st : s≤t) :
    0≤spill z I B s t :=
  Finset.sum_nonneg fun k _ => mass_nonneg z hg B st k

omit [DecidableEq ι] in
lemma inside_nonneg (z : Rows x g) (hg : 0≤g) (I : Finset ι) (B : ℝ) {s t : ℕ} (st : s≤t) :
    0 ≤ inside z I B s t :=
  Finset.sum_nonneg fun k _ => mass_nonneg z hg B st k

omit [DecidableEq ι] in
lemma size_nonneg (d : Dual z I C) : 0≤C :=
  (Finset.sum_nonneg fun i _ => d.nonneg i).trans d.size

lemma weak (d : Dual z I C) (hg : 0≤g) (C1 : 1≤C) (ef : e≤f)
    (touch : ∀ i∈I,∃ a,e≤a ∧ a≤f ∧ z.score B a i≤τ)
    (floor : 2*m₀≤z.used B (f+1)-z.used B f) (τs : 0≤τ) (τm : τ≤m₀)
    (sp : spill z I B e (f+1)≤m₀) :
    (d.pot B e+m₀)*(1+1/(4*C))≤d.pot B (f+1)+m₀+C*spill z I B e (f+1) := by
  have cov := d.cover hg B ef τs touch
  have clk := d.clock hg B (show e≤f+1 by omega)
  have par := parts z I B e (f+1)
  have m0 : 0≤m₀ := τs.trans τm
  set V := z.used B (f+1)-z.used B e with hV
  have V2 : 2*m₀≤V := by
    have := z.used_mono hg B ef
    linarith only [this,floor,hV]
  have pe : d.pot B e+m₀≤C*V := by
    have : d.pot B e≤C*(V-m₀) := cov.trans (mul_le_mul_of_nonneg_left (by linarith only [floor,τm,hV]) (size_nonneg d))
    nlinarith only [this,C1,m0]
  have Cp : 0<C := by linarith only [C1]
  have frac : (d.pot B e+m₀)*(1/(4*C))≤V/4 := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith only [pe]
  linarith only [frac,clk,par,sp,V2,m0]

lemma step_used (z : Rows x g) (i j : ι) (ij : i≠j) (B : ℝ) (t : ℕ) :
    z.used B (t+1)-z.used B t=mass z B t (t+1) i+mass z B t (t+1) j+leak z i j B t (t+1) := by
  rw [← total_mass z B t (t+1),split i j ij];rfl

lemma pair_inside (z : Rows x g) (hg : 0≤g) (B : ℝ) {s t : ℕ} (st : s≤t) (ij : p≠q) (hp : p∈I)
    (hq : q∈I) : mass z B s t p+mass z B s t q ≤ inside z I B s t := by
  have sub : ({p,q} : Finset ι)⊆I := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact hp
    · rw [Finset.mem_singleton.mp hk];exact hq
  have := Finset.sum_le_sum_of_subset_of_nonneg sub (f:=fun k => mass z B s t k)
    fun k _ _ => mass_nonneg z hg B st k
  rwa [Finset.sum_pair ij] at this

lemma strong (R : Run z B θ τ lam m₀ p q e f) (d : Dual z I C) (C1 : 1≤C) {k : ℕ}
    (len : e+k+3=f) (δ : gap z p q≤2/5) (hp : p∈I) (hq : q∈I)
    (rest : ∀ i∈I,i≠p → i≠q → z.score B f i≤τ) (sp : spill z I B e f≤m₀) :
    (d.pot B e+m₀)*(1+min ((k:ℝ)+3) (2/(5*gap z p q))/(24*C))≤
      d.pot B f+m₀+C*spill z I B e f := by
  have hg := R.margin
  have T := R.tiny
  obtain rfl : f=e+k+1+2 := by omega
  have hot : (∃ a,e+k+1≤a ∧ a≤e+k+1+2 ∧ z.score B a p≤τ) ∧
      ∃ a,e+k+1≤a ∧ a≤e+k+1+2 ∧ z.score B a q≤τ := by
    by_cases cold : weight x B (e+k+1+1) q<θ
    · have hq' := (R.before (u:=e+k+1) (by omega) (by omega) cold).1
      have hp' : θ≤weight x B (e+k+1+1) p := by
        rcases R.some (t:=e+k+1+1) (by omega) (by omega) with h|h
        · exact h
        · exact absurd h (not_le.mpr cold)
      exact ⟨⟨_,by omega,by omega,R.warm _ _ hp'⟩,⟨_,le_rfl,by omega,R.warm _ _ hq'⟩⟩
    · have hq' := not_lt.mp cold
      have other : weight x B (e+k+1+1) p<θ := by
        by_contra! both
        exact R.single (t:=e+k+1) (by omega) (by omega) ⟨both,hq'⟩
      have hp' := (R.symm.before (u:=e+k+1) (by omega) (by omega) other).1
      exact ⟨⟨_,le_rfl,by omega,R.warm _ _ hp'⟩,⟨_,by omega,by omega,R.warm _ _ hq'⟩⟩
  have touch : ∀ i∈I,∃ a,e+k+1≤a ∧ a≤e+k+1+2 ∧ z.score B a i≤τ := by
    intro i hi
    by_cases ip : i=p
    · rw [ip];exact hot.1
    by_cases iq : i=q
    · rw [iq];exact hot.2
    exact ⟨_,by omega,le_rfl,rest i hi ip iq⟩
  have cov := d.cover hg B (show e+k+1≤e+k+1+2 by omega) R.level touch
  have u1 := step_used z p q R.distinct B (e+k+1)
  have u2 := step_used z p q R.distinct B (e+k+1+1)
  have q1 := R.quiet (e+k+1) (by omega) (by omega)
  have q2 := R.quiet (e+k+1+1) (by omega) (by omega)
  have f1 := R.floor (e+k+1) (by omega) (by omega)
  have f2 := R.floor (e+k+1+1) (by omega) (by omega)
  have S := Run.sum R (k:=k+1) (by omega) δ
  simp only [Nat.add_assoc] at u1 u2 q1 q2 f1 f2 S cov
  set W := mass z B (e+(k+1)) (e+(k+(1+1))) p+mass z B (e+(k+1)) (e+(k+(1+1))) q+
    (mass z B (e+(k+(1+1))) (e+(k+(1+(1+1)))) p+mass z B (e+(k+(1+1))) (e+(k+(1+(1+1)))) q) with hW
  have clk1 := d.clock hg B (show e≤e+(k+1) by omega)
  have clk2 := d.clock hg B (show e≤e+(k+(1+(1+1))) by omega)
  have in1 := inside_nonneg z hg I B (show e≤e+(k+1) by omega)
  have in2 := pair_inside (I:=I) z hg B (show e≤e+(k+(1+(1+1))) by omega) R.distinct hp hq
  have sa := spill_add z I B e (e+(k+1)) (e+(k+(1+(1+1))))
  have sn := spill_nonneg z hg I B (show e+(k+1)≤e+(k+(1+(1+1))) by omega)
  have s0 := spill_nonneg z hg I B (show e≤e+(k+1) by omega)
  simp only [Nat.add_assoc] at sp ⊢
  set σ := spill z I B e (e+(k+(1+(1+1)))) with hσ
  have Cp : 0<C := by linarith only [C1]
  have W4 : 4*m₀≤W := by linarith only [f1,f2,hW]
  have pe : d.pot B e+m₀≤2*C*W := by
    have c1 : d.pot B (e+(k+1))≤C*(τ+W+2*lam) :=
      cov.trans (mul_le_mul_of_nonneg_left (by linarith only [u1,u2,q1,q2,hW]) Cp.le)
    have c2 : C*(τ+W+2*lam)≤C*(W+m₀) :=
      mul_le_mul_of_nonneg_left (by linarith only [T.1,T.2,R.noise,R.level]) Cp.le
    have c3 := mul_le_mul_of_nonneg_left (show spill z I B e (e+(k+1))≤m₀ by linarith only [sa,sn,sp]) Cp.le
    nlinarith only [c1,c2,c3,clk1,in1,C1,W4,R.base,mul_le_mul_of_nonneg_right C1 R.base.le,
      mul_le_mul_of_nonneg_left W4 Cp.le]
  set M := min ((k:ℝ)+3) (2/(5*gap z p q)) with hM
  have M3 : M≤3*min (((k+1:ℕ):ℝ)+1) (2/(5*gap z p q)) := by
    have N0 : 0≤2/(5*gap z p q) := by have := R.open_;positivity
    rcases le_total (((k+1:ℕ):ℝ)+1) (2/(5*gap z p q)) with h|h
    · rw [min_eq_left h]
      refine (min_le_left _ _).trans ?_
      push_cast;linarith only [(Nat.cast_nonneg k : (0:ℝ)≤k)]
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith only [N0])
  have M0 : 0≤M := le_min (by positivity) (by have := R.open_;positivity)
  have W0 : 0≤W := by linarith only [W4,R.base]
  have frac : (d.pot B e+m₀)*(M/(24*C))≤W*M/12 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right pe M0]
  have SM := mul_le_mul_of_nonneg_left M3 W0
  nlinarith only [frac,SM,S,clk2,in2,hσ]

end LongTails.Proofs.SeparableLogisticLightEpoch
