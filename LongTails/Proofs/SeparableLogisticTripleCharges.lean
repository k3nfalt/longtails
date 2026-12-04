import LongTails.Proofs.SeparableLogisticTripleStretch

open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticTripleCharges

open SeparableLogisticTripleScores SeparableLogisticTriplePair SeparableLogisticTripleContacts
open SeparableLogisticTriplePartition SeparableLogisticTripleStretch SeparableLogisticTrajectory
open SeparableLogisticCoverage

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g B θ μ τ L U : ℝ} {T : ℕ} {z : Rows x g}

lemma partialLength (C : Window z B θ μ τ L U T) {s k : ℕ} {e : Fin 3≃ι}
    (endCap : s+k≤T) (run : Run (label z B θ) s k (e 2)) :
    (k:ℝ)≤4*L/g^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos C.gamma)).mpr
  linarith only [SeparableLogisticTripleStretch.length C endCap run,
    mul_le_mul_of_nonneg_right (C.dual e) (Nat.cast_nonneg k (α:=ℝ))]

lemma allClean (C : Window z B θ μ τ L U T) {s k : ℕ} {e : Fin 3≃ι} (cap : s+k<T)
    (run : Run (label z B θ) s k (e 2)) (endClean : clean z B (s+k)) {t : ℕ}
    (ts : time s≤t) (te : t<time (s+k+1)) : ∀ i,0≤z.score B t i := by
  let j := (t-time s)/2
  have bounds : j≤k ∧ time (s+j)≤t ∧ t<time (s+j+1) := by
    dsimp only [j,time] at *;omega
  by_cases last : j=k
  · exact endClean t (last ▸ bounds.2.1) te
  · exact (cleared C cap.le run (show j<k by omega)).1 t bounds.2.1 bounds.2.2

lemma complete (C : Window z B θ μ τ L U T) {s k : ℕ} {e : Fin 3≃ι} (kp : 0<k)
    (cap : s+k<T) (run : Run (label z B θ) s k (e 2)) (endClean : clean z B (s+k))
    (last : e 2∈seen x B θ (s+k)) (ord : ⟪z.e (e 2),z.e (e 0)⟫≤⟪z.e (e 2),z.e (e 1)⟫) :
    ((k+1:ℕ):ℝ)≤128*(1/g^2)*(total x B (time (s+k+1))-total x B (time s))*L := by
  let t := time (s+k+1)
  let a := time s
  have u : a+2*k≤t := by dsimp only [t,a,time];omega
  have endCap : t≤time T := by dsimp only [t,time];omega
  have lastSeen := (mem_seen _ _ _ _ _).mp last
  have first := (cleared C cap.le run kp).2.2
  have cover (i : ι) : ∃ j,a≤j ∧ j≤t ∧ z.score B j i≤τ := by
    obtain ⟨r,rfl⟩ := e.surjective i
    by_cases eq : r=2
    · subst r
      obtain ⟨h,lo,hi,mem⟩ := lastSeen
      exact ⟨h,by dsimp only [a,time] at *;omega,hi.le,C.low _ _ mem⟩
    · obtain ⟨h,lo,hi,mem⟩ := first r eq
      exact ⟨h,by simpa [a] using lo,by dsimp only [t,time] at *;omega,C.low _ _ mem⟩
  have paid := SeparableLogisticTripleTour.complete z e B τ L (s:=a) C.gamma.le u C.threshold
    C.logOne C.light (fun j lo hi => C.pot _ (by dsimp only [a,time] at lo;omega) (hi.trans endCap))
    (fun j lo hi => allClean C cap run endClean lo hi) ord cover
    (by obtain ⟨h,lo,hi,mem⟩ := lastSeen;exact ⟨h,by dsimp only [a,time] at *;omega,hi,C.low _ _ mem⟩)
    (fun j jk => by
      have both := (cleared C cap.le run jk).2.2
      have admissible (i : Fin 3) (ne : i≠2) : ∃ h,a+2*j≤h ∧ h≤a+2*(j+1) ∧ z.score B h (e i)≤τ := by
        obtain ⟨h,lo,hi,mem⟩ := both i ne
        exact ⟨h,by dsimp only [a,time] at *;omega,by dsimp only [a,time] at *;omega,C.low _ _ mem⟩
      exact z.pair_cover C.gamma.le B _ _ (admissible 0 (by decide)) (admissible 1 (by decide)))
    (SeparableLogisticTripleStretch.length C cap.le run)
    ((by positivity [C.gamma] : 0<2*g^2).trans_le (C.dual _))
  have du := used_sub z B (show a≤t by omega)
  have l := mul_le_mul z.ws du (sub_nonneg.mpr (z.used_mono C.gamma.le B (by omega : a≤t)))
    (by positivity : 0≤1/g^2)
  have scaled := mul_le_mul_of_nonneg_right l (by linarith only [C.logOne] : 0≤128*L)
  nlinarith only [paid,scaled]

lemma missing_last (C : Window z B θ μ τ L U T) (base : Fin 3≃ι) {s : ℕ} {i : ι}
    (cap : s<T) (good : clean z B s) (other : label z B θ s ≠ some i) : i∈seen x B θ s := by
  classical
  cases eq : label z B θ s with
  | none => exact ((of_none z B θ eq).resolve_left (not_not.mpr good)) i
  | some j =>
    have ⟨e,id,_⟩ := orient z base j
    obtain ⟨_,miss⟩ := of_label z B θ eq
    have diff : i≠j := by intro same;subst i;exact other eq
    obtain ⟨a,rfl⟩ := e.surjective i
    exact others e _ (C.multiple s cap good) (id ▸ miss) (fun he => diff (he ▸ id))

end LongTails.Proofs.SeparableLogisticTripleCharges
