import LongTails.Proofs.SeparableLogisticTripleContacts

open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTripleStretch

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTripleContacts
open SeparableLogisticTriplePartition SeparableLogisticPairGrowth SeparableLogisticTrajectory
open SeparableLogisticCoverage

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g : ℝ}

structure Window (z : Rows x g) (B θ μ τ L U : ℝ) (T : ℕ) : Prop where
  gamma : 0<g
  mass : 0<μ
  threshold : 0≤τ
  reserve : τ≤μ/64
  drop : 128*θ≤2*g^2*μ
  logOne : 1≤L
  logCap : Real.log (1+2*U/μ)≤L
  pot : ∀ j,1≤j → j≤time T → 1/2≤z.potential B j
  light : 128*(∑ i,z.w i)*τ≤1
  scoreCap : ∀ j,j≤time T → ∀ i,z.score B j i≤U
  increment : ∀ s,s<T → μ≤z.used B (time (s+1))-z.used B (time s)
  low : ∀ j i,i∈touch x B θ j → z.score B j i≤τ
  dual : ∀ e : Fin 3≃ι,2*g^2≤angle z e
  multiple : ∀ s,s<T → clean z B s → ∀ i,¬seen x B θ s⊆{i}

variable {B θ μ τ L U : ℝ} {T : ℕ} {z : Rows x g}

omit [DecidableEq ι] in
lemma used_sub (z : Rows x g) (B : ℝ) {a b : ℕ} (h : a≤b) :
    z.used B b-z.used B a≤total x B b-total x B a := by
  simp only [Rows.used,total,←Finset.sum_sub_distrib,←sub_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (sub_nonneg.mpr (coeff_mono x B i h)) (z.len i).2

lemma cleared (C : Window z B θ μ τ L U T) {s k : ℕ} {e : Fin 3≃ι} (endCap : s+k≤T)
    (run : Run (label z B θ) s k (e 2)) {j : ℕ} (jk : j<k) :
    clean z B (s+j) ∧ (e 2∉seen x B θ (s+j)) ∧
      ∀ i : Fin 3,i≠2 → ∃ h,time (s+j)≤h ∧ h<time (s+j+1) ∧ e i∈touch x B θ h := by
  obtain ⟨ok,absent⟩ := of_label z B θ (run j jk)
  refine ⟨ok,absent,?_⟩
  intro i hi;apply (mem_seen ..).mp
  exact others e _ (C.multiple _ (by omega) ok) absent hi

lemma length (C : Window z B θ μ τ L U T) {s k : ℕ} {e : Fin 3≃ι} (endCap : s+k≤T)
    (run : Run (label z B θ) s k (e 2)) :
    angle z e*k≤8*L := by
  by_cases k0 : k=0
  · rw [k0,Nat.cast_zero,mul_zero];linarith only [C.logOne]
  have ag := C.dual e
  have dl : 0<angle z e := (by positivity [C.gamma] : 0<2*g^2).trans_le ag
  have du : angle z e≤2 := by dsimp only [angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]
  let A (j : ℕ) := pairScore z e B (time (s+j))
  have st : 0≤A 0 := by
    have q := (cleared C endCap run (show 0<k by omega)).1
    exact add_nonneg (q _ le_rfl (by unfold time;omega) _) (q _ le_rfl (by unfold time;omega) _)
  have top : A k≤2*U := by
    dsimp only [A,pairScore]
    have q := C.scoreCap _ (show time (s+k)≤time T by unfold time;omega)
    linarith only [q (e 0),q (e 1)]
  have grow (j : ℕ) (jk : j<k) : (1+angle z e/4)*(A j+μ)≤A (j+1)+μ := by
    have ⟨_,miss,two⟩ := cleared C endCap run jk
    have t0 : time (s+j+1)=time (s+j)+2 := by unfold time;omega
    have inc := C.increment (s+j) (by omega)
    rw [t0] at inc
    have st := pair_step z C.gamma.le e B θ μ τ (time (s+j)) C.mass.le C.reserve
      (fun i hi => by obtain ⟨h,a,b,c⟩ := two i hi;exact ⟨h,a,by omega,C.low h _ c⟩)
      (fun h a b c => miss ((mem_seen ..).mpr ⟨h,a,by omega,c⟩))
      (C.drop.trans (mul_le_mul_of_nonneg_right ag C.mass.le)) inc
    dsimp only [A];rw [←Nat.add_assoc,t0];exact st
  exact (run_length dl du C.mass A st top grow).trans (by linarith only [C.logCap])

end LongTails.Proofs.SeparableLogisticTripleStretch
