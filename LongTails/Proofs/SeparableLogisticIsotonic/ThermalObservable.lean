import LongTails.Proofs.SeparableLogisticIsotonic.ThermalPrefixes
namespace LogisticRenewal.Thermal
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Information LongTails.Proofs.SeparableLogisticTrajectory
open scoped RealInnerProductSpace
variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma paid (q : ℕ→ℝ) (qn : ∀i,0≤q i) (N : ℕ) (good : ℕ→Prop)
    [DecidablePred good] (bad : ∀i<N,¬good i→1/2≤q i) :
    (N:ℝ) ≤ Nat.count good N+2*∑i∈Finset.range N,q i :=by
  have step (f : Finset ℕ) (sub : f⊆Finset.range N) :
      (f.card:ℝ) ≤ ((f.filter good).card:ℝ)+2*∑i∈f,q i :=by
    induction f using Finset.induction_on with
    | empty => simp
    | @insert i f new ih =>
      have fi:=Finset.insert_subset_iff.mp sub
      have bound:=ih fi.2
      rw [Finset.card_insert_of_notMem new,Finset.filter_insert,Finset.sum_insert new,Nat.cast_add,Nat.cast_one]
      split
      · rw [Finset.card_insert_of_notMem (fun mem=>new (Finset.mem_filter.mp mem).1),Nat.cast_add,Nat.cast_one]
        linarith only [qn i,bound]
      · rename_i fail;linarith only [bad i (Finset.mem_range.mp fi.1) fail,bound]
  simpa [Nat.count_eq_card_filter_range] using step (Finset.range N) (fun _ p=>p)

lemma ode (x : ι→E) (unit : ∀i,‖x i‖≤1) (z : E) (margin : ∀i,1≤⟪z,x i⟫)
    {B b : ℝ} (bp : 0<B) (bl : 65536≤b) (N : ℕ)
    (low : ∀i<N,1/16 ≤ B*m x B i) (high : ∀i<N,2*(B*m x B i)≤b) :
    ∃J : ℕ,∃k : ℕ→ℕ, ∃s : ℕ→ℝ, (∀j,0<k j ∧ 8≤s j ∧ s j≤2*b) ∧
    (N:ℝ)≤65536*((J:ℝ)+1)+2*∑i∈Finset.range N,m x B i ∧
    (∀l≤J,∀h : ℕ→ℝ,(∀j,0<h j) → Antitone h →
      ∑j∈Finset.range l,k j*contact (warp (s j)/warp (h j)) ≤ ‖z‖^2) :=by
  classical
  let ok i:=O x B i≤2*m x B i
  have zero : ok 0:=by
    simp [ok,O,m,odds,weight,point]; ring_nf; rfl
  obtain ⟨J,u,start,space,finish,good,count⟩:=blocks ok (N:=N) zero
  obtain ⟨k,s,limits,_,charge⟩:=prefixes x unit z margin bp bl J u start space
    (fun i hi=>low i (hi.trans_le finish)) (fun i hi=>high i (hi.trans_le finish)) good
  refine ⟨J,k,s,limits,?_,charge⟩
  have bad i (il : i<N) (fail : ¬ok i) : 1/2≤m x B i:=le_of_not_ge (fun small=>fail (odds_bound x B i small))
  have p:=paid (m x B) (fun i=>(mp x B i).le) N ok bad
  have bycount : (Nat.count ok N : ℝ)≤65536*((J:ℝ)+1):=by exact_mod_cast count
  linarith only [bycount,p]
end
end LogisticRenewal.Thermal
