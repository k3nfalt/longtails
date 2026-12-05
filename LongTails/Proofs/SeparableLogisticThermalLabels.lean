import LongTails.Proofs.SeparableLogisticThermalPure
import LongTails.Proofs.SeparableLogisticTriplePartition

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalLabels

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair
open SeparableLogisticThermalRegion SeparableLogisticThermalPure

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι→E} {g B θ m : ℝ}

def clean (z : Rows x g) (B : ℝ) (s K : ℕ) := ∀ j<K,∀ i,0≤z.score B (s+j) i

def seen (x : ι→E) (B θ : ℝ) (s K : ℕ) (i : ι) := ∃ j<K,θ≤weight x B (s+j) i

noncomputable def label (z : Rows x g) (B θ : ℝ) (s K : ℕ) : Option ι := by
  classical
  exact if h : clean z B s K ∧ ∃ i,¬seen x B θ s K i then some (Classical.choose h.2) else none

lemma some_label (z : Rows x g) {s K : ℕ} {i : ι} (hit : label z B θ s K=some i) :
    clean z B s K ∧ ¬seen x B θ s K i := by
  classical
  unfold label at hit
  split at hit
  next h => exact ⟨h.1,Option.some.inj hit ▸ Classical.choose_spec h.2⟩
  next => contradiction

lemma no_label (z : Rows x g) {s K : ℕ} (none : label z B θ s K=none) :
    (¬clean z B s K) ∨ ∀ i,seen x B θ s K i := by
  classical
  unfold label at none
  split at none
  next => contradiction
  next h =>
    by_cases ok : clean z B s K
    · right;intro i;by_contra nc;exact h ⟨ok,i,nc⟩
    · exact Or.inl ok

lemma lengths (z : Rows x g) (base : Fin 3≃ι) (i : ι) :
    ∃ e : Fin 3≃ι,e 2=i ∧ z.l (e 1)≤z.l (e 0) := by
  classical
  let p := base.trans (Equiv.swap (base 2) i)
  have eq : p 2=i := Equiv.swap_apply_left ..
  by_cases ord : z.l (p 1)≤z.l (p 0)
  · exact ⟨p,eq,ord⟩
  · exact ⟨SeparableLogisticThermalCut.flip p,(SeparableLogisticThermalCut.flip_two p).trans eq,
      by simpa only [SeparableLogisticThermalCut.flip_zero,SeparableLogisticThermalCut.flip_one] using (not_le.mp ord).le⟩

lemma extract (z : Rows x g) (e : Fin 3≃ι) (gp : 0<g) (Bp : 0<B) (mp : 0<m) (ord : z.l (e 1)≤z.l (e 0))
    (dp : 0<angle z e) (threshold : 256*θ≤angle z e*(z.l (e 1)*m))
    (s K k : ℕ) (kp : 0<K) (active : ∀ j<K*k,m≤∑ i,weight x B (s+j) i)
    (run : ∀ j<k,label z B θ (s+K*j) K=some (e 2)) : Segment z e B m s (K*k) := by
  have each (j : ℕ) (hj : j<K*k) : clean z B (s+K*(j/K)) K ∧ ¬seen x B θ (s+K*(j/K)) K (e 2) :=
    some_label z (run _ ((Nat.div_lt_iff_lt_mul kp).mpr (by simpa only [Nat.mul_comm] using hj)))
  have clock (j : ℕ) : s+K*(j/K)+j%K=s+j := by have eq:=Nat.mod_add_div j K;omega
  refine ⟨gp,Bp,mp,ord,dp,?_,active,?_⟩
  · intro j hj i
    have q := (each j hj).1 (j%K) (Nat.mod_lt j kp) i
    rwa [clock] at q
  · intro j hj
    have missing := (each j hj).2
    have cold : weight x B (s+j) (e 2)≤θ := by
      by_contra! warm
      apply missing
      exact ⟨j%K,Nat.mod_lt j kp,by rw [clock];exact warm.le⟩
    linarith only [cold,threshold]

lemma unique (z : Rows x g) (e : Fin 3≃ι) {s K : ℕ} (S : Segment z e B m s K)
    (long : 1+8/(m*B*(z.l (e 1))^2)<(K:ℝ)) (thin : θ≤z.l (e 1)*m/16)
    {j : Fin 3} (ne : j≠2) : seen x B θ s K (e j) := by
  have bp := S.positive.trans_le (z.len (e 1)).1
  have du : angle z e≤2 := by dsimp only [angle];linarith only [(abs_le.mp (corr z (e 0) (e 1))).2]
  have low (e' : Fin 3≃ι) (a : z.l (e 1)≤z.l (e' 0)) (b : z.l (e 1)≤z.l (e' 1))
      (fixed : e' 2=e 2) : seen x B θ s K (e' 1) := by
    obtain ⟨h,hK,hit⟩ := SeparableLogisticThermalWindow.contact z e' S.temperature S.positive.le S.floor bp
      ⟨a,b⟩ s K (fun j hj => S.clean j hj _) S.active (by
        intro j hj;rw [fixed]
        nlinarith only [S.cold j hj,mul_le_mul_of_nonneg_right du (mul_pos bp S.floor).le,mul_pos bp S.floor]) long
    exact ⟨h,hK,thin.trans (hit.trans (mul_le_of_le_one_left (Real.sigmoid_nonneg _) (z.len _).2))⟩
  by_cases zero : j=0
  · subst j
    simpa only [SeparableLogisticThermalCut.flip_one] using low (SeparableLogisticThermalCut.flip e)
      (by simp) (by simpa using S.order) (by simp)
  · have one : j=1 := by omega
    subst j
    exact low e S.order le_rfl rfl

end LongTails.Proofs.SeparableLogisticThermalLabels
