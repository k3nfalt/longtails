import LongTails.Proofs.SeparableLogisticPairLeak
import LongTails.Proofs.SeparableLogisticDualWeights

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticLightWindow

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticPairLeak

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g : ℝ}

structure Dual (z : Rows x g) (I : Finset ι) (C : ℝ) where
  v : ι → ℝ
  nonneg : ∀ i,0≤v i
  outside : ∀ i,i∉I → v i=0
  size : ∑ i,v i≤C
  support : ∀ i∈I,1≤∑ j,v j*⟪z.e j,z.e i⟫

variable {z : Rows x g} {I : Finset ι} {C : ℝ}

noncomputable def Dual.pot (d : Dual z I C) (B : ℝ) (t : ℕ) := ∑ i,d.v i*z.score B t i

noncomputable def inside (z : Rows x g) (I : Finset ι) (B : ℝ) (s t : ℕ) := ∑ k∈I,mass z B s t k

noncomputable def spill (z : Rows x g) (I : Finset ι) (B : ℝ) (s t : ℕ) := ∑ k∈Iᶜ,mass z B s t k

lemma parts (z : Rows x g) (I : Finset ι) (B : ℝ) (s t : ℕ) :
    inside z I B s t+spill z I B s t=z.used B t-z.used B s := by
  rw [← total_mass z B s t]
  exact Finset.sum_add_sum_compl I _

lemma Dual.clock (d : Dual z I C) (hg : 0≤g) (B : ℝ) {s t : ℕ} (st : s≤t) :
    inside z I B s t-C*spill z I B s t≤d.pot B t-d.pot B s := by
  have C0 : 0≤C := (Finset.sum_nonneg fun i _ => d.nonneg i).trans d.size
  have e : d.pot B t-d.pot B s=∑ k,mass z B s t k*∑ i,d.v i*⟪z.e i,z.e k⟫ := by
    dsimp only [Dual.pot]
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub,score_change z B s t,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm];ring
  rw [e,← Finset.sum_add_sum_compl I]
  have a : inside z I B s t≤∑ k∈I,mass z B s t k*∑ i,d.v i*⟪z.e i,z.e k⟫ :=
    Finset.sum_le_sum fun k hk => le_mul_of_one_le_right (mass_nonneg z hg B st k) (d.support k hk)
  have b : -(C*spill z I B s t)≤∑ k∈Iᶜ,mass z B s t k*∑ i,d.v i*⟪z.e i,z.e k⟫ := by
    dsimp only [spill]
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have low : -C≤∑ i,d.v i*⟪z.e i,z.e k⟫ := by
      have each : ∀ i∈Finset.univ,-d.v i≤d.v i*⟪z.e i,z.e k⟫ := fun i _ => by
        nlinarith only [d.nonneg i,(abs_le.mp (corr z i k)).1]
      have := Finset.sum_le_sum each
      rw [Finset.sum_neg_distrib] at this
      linarith only [this,d.size]
    nlinarith only [low,mass_nonneg z hg B st k]
  linarith only [a,b]

lemma Dual.cover (d : Dual z I C) (hg : 0≤g) (B : ℝ) {s t : ℕ} {τ : ℝ} (st : s≤t) (τ0 : 0≤τ)
    (touch : ∀ i∈I,∃ a,s≤a ∧ a≤t ∧ z.score B a i≤τ) :
    d.pot B s≤C*(τ+(z.used B t-z.used B s)) := by
  have u0 : 0≤τ+(z.used B t-z.used B s) := by linarith only [τ0,z.used_mono hg B st]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right d.size u0)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i∈I
  · exact mul_le_mul_of_nonneg_left (z.touched_by hg B i (touch i hi)) (d.nonneg i)
  · rw [d.outside i hi,zero_mul,zero_mul]

lemma landing (z : Rows x g) (hg : 0≤g) (B τ : ℝ) {s t : ℕ} (st : s≤t) (i j : ι)
    (opposite : ⟪z.e i,z.e j⟫≤-1/2) (light : -τ≤z.score B t j) :
    mass z B s t i≤2*(z.score B s j+τ+∑ k∈Finset.univ.erase i,mass z B s t k) := by
  have move := score_change z B s t j
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at move
  have mi := mass_nonneg z hg B st i
  have others : ∑ k∈Finset.univ.erase i,mass z B s t k*⟪z.e k,z.e j⟫≤
      ∑ k∈Finset.univ.erase i,mass z B s t k :=
    Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (mass_nonneg z hg B st k)
      (abs_le.mp (corr z k j)).2
  nlinarith only [move,others,light,opposite,mi]

lemma dual (z : Rows x g) (I : Finset ι) (ne : I.Nonempty) (u : E) (hg : 0<g) (hu : ‖u‖≤1)
    (sep : ∀ i,g≤⟪u,z.e i⟫) : Nonempty (Dual z I (1/g^2)) := by
  have : Nonempty I := ne.to_subtype
  obtain ⟨w,wn,ws,supp⟩ := SeparableLogisticDualWeights.exists_weights (fun k : I => z.e k) u hg hu
    (fun k => sep k)
  let v : ι → ℝ := fun i => if h : i∈I then w ⟨i,h⟩ else 0
  have ext (f : ι → ℝ) : ∑ i,v i*f i=∑ k : I,w k*f k := by
    rw [← Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by simp [v,hi]),
      ← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun k _ => by simp [v,k.2]
  refine ⟨⟨v,fun i => ?_,fun i hi => by simp [v,hi],?_,fun i hi => ?_⟩⟩
  · dsimp only [v];split_ifs with h
    · exact wn _
    · exact le_rfl
  · have := ext fun _ => 1
    simp only [mul_one] at this
    rw [this];exact ws
  · rw [ext fun j => ⟪z.e j,z.e i⟫];exact supp ⟨i,hi⟩

end LongTails.Proofs.SeparableLogisticLightWindow
