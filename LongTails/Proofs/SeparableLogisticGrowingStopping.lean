import LongTails.Proofs.SeparableLogisticGrowingWindow
import LongTails.Proofs.SeparableLogisticFifthPath
import LongTails.Proofs.SeparableLogisticChainWindow

namespace LongTails.Proofs.SeparableLogisticGrowingStopping

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticTrajectory SeparableLogisticCriticalGeometry
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma select_at {n : ℕ} (x : Fin n → E) {B U δ : ℝ} (dp : 0<δ) (bp : 0≤B) (N J T : ℕ) (cap : total x B T≤U)
    (bound : 2*U+(3+J*N:ℕ)<T) (doubling : U<(1+δ)^J*((n:ℝ)/2)) :
    ∃ σ : ℕ → ℕ,StrictMono σ ∧ 1≤σ 0 ∧ σ N+1<T ∧ (∀ i≤N,∀ j,0≤⟪point x B (σ i),x j⟫) ∧
      total x B (σ N)-total x B (σ 0)≤δ*total x B (σ 0) := by
  let F:=3+J*N
  have enough : 2*total x B T+(F:ℝ)<T := by change 2*U+(F:ℝ)<T at bound;linarith only [cap,bound]
  obtain ⟨f,inc,endT,feas⟩:=SeparableLogisticFeasibleTimes.selected x bp T F enough
  let s:=fun j:ℕ=>1+j*N
  let S:=fun j:ℕ=>total x B (f (s j))
  have init : (n:ℝ)/2≤S 0 := by simpa [S,s] using SeparableLogisticChainRoot.first_mass x B (inc.id_le 1)
  have side : s J+2=F := by dsimp only [s,F];omega
  have last:= (total_mono x B ((inc.monotone (show s J≤F by omega)).trans endT)).trans cap
  obtain ⟨a,aj,slow⟩:=SeparableLogisticChainWindow.slow (S:=S) (δ:=δ) J dp.le init (last.trans_lt doubling)
  let σ:=fun i=>f (s a+i)
  have finish : s a+N=s (a+1) := by dsimp only [s];ring
  have back : s (a+1)≤s J := Nat.add_le_add_left (Nat.mul_le_mul_right _ aj) _
  have strict : StrictMono σ := fun _ _ h=>inc (Nat.add_lt_add_left h _)
  have late : s a+N+1<F := by omega
  have tail:=inc late
  have next:=inc (Nat.lt_succ_self (s a+N))
  have first : 1≤f (s a) := (Nat.le_add_right 1 (a*N)).trans (inc.id_le (s a))
  refine ⟨σ,strict,by simpa only [σ,Nat.add_zero] using first,?_,?_,?_⟩
  · exact lt_of_le_of_lt (Nat.succ_le_of_lt next) (tail.trans_le endT)
  · intro i hi j
    exact feas (s a+i) (by omega) j
  · simpa only [S,σ,Nat.add_zero,finish,one_mul] using slow

lemma select {n : ℕ} (x : Fin n → E) {B U : ℝ} (bp : 0≤B) (N J T : ℕ) (cap : total x B T≤U)
    (bound : 2*U+(3+J*N:ℕ)<T) (doubling : U<2^J*((n:ℝ)/2)) :
    ∃ σ : ℕ → ℕ,StrictMono σ ∧ 1≤σ 0 ∧ σ N+1<T ∧ (∀ i≤N,∀ j,0≤⟪point x B (σ i),x j⟫) ∧
      total x B (σ N)-total x B (σ 0)≤total x B (σ 0) := by
  simpa only [one_mul] using select_at (δ:=1) x (by norm_num) bp N J T cap bound (by norm_num;exact doubling)

end LongTails.Proofs.SeparableLogisticGrowingStopping
