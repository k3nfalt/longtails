import LongTails.Proofs.SeparableLogisticFourthInterval
import LongTails.Proofs.SeparableLogisticChainWindow

namespace LongTails.Proofs.SeparableLogisticFourthCount

open SeparableLogisticTrajectory SeparableLogisticFeasibleTimes
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma delayed {n : ℕ} (x : Fin n → E) {B m : ℝ} (bp : 0<B)
    {T K J : ℕ} (jp : 1≤J) (time : T=20*n+8*(K+J+1)+2) (cap : total x B T≤10*n)
    (positive : (0:ℝ)<n) (count : 10*(n:ℝ)<(3/2:ℝ)^K*m)
    (mass : ∀ s<T,m≤∑ i,weight x B s i)
    (growth : ∀ (σ : ℕ → ℕ) (t : ℕ),StrictMono σ → 1≤σ 0 → σ J≤t →
      (∀ j<J,∀ i,0≤⟪point x B (σ j),x i⟫) → t+1<T → (∀ i,0≤⟪point x B (σ 0),x i⟫) → (∀ i,0≤⟪point x B t,x i⟫) →
      m≤total x B t-total x B (σ 0) → 2*(total x B t-total x B (σ 0))≤total x B (σ 0) →
      total x B t-total x B (σ 0)<2*(∑ i,weight x B t i)) : False := by
  let L:=K+J+1
  let F:=1+8*L
  have many : 2*total x B T+(F:ℝ)<T := by
    rw [time] at cap ⊢
    dsimp only [F,L];push_cast;linarith only [cap]
  obtain ⟨σ,order,last,feas⟩:=selected x bp.le T F many
  let s:=fun j:ℕ=>1+j*L
  let S:=fun j=>total x B (σ j)
  have mono : Monotone S := fun _ _ h=>total_mono x B (order.monotone h)
  have h0 : (n:ℝ)/2≤S (s 0) := by
    simpa [s,S] using SeparableLogisticChainRoot.first_mass x B (order.id_le 1)
  have lastS : S (s 8)≤10*n := (total_mono x B last).trans cap
  obtain ⟨j,j8,slow⟩:=SeparableLogisticChainWindow.slow (S:=fun j=>S (s j)) (δ:=1/2) 8 (by norm_num) h0 (by
    norm_num;linarith only [lastS,positive])
  let b:=s j
  have shift : b+L=s (j+1) := by dsimp only [b,s];ring
  have stop : b+L≤F := by rw [shift];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ j8) _
  have ss : 1≤σ b := (show 1≤b by dsimp only [b,s];omega).trans (order.id_le _)
  have endT (a : ℕ) (h : a<L) : σ (b+a)<T :=
    (order (show b+a<b+L by omega)).trans_le ((order.monotone stop).trans last)
  have jump (a : ℕ) : S a+(∑ k,weight x B (σ a) k)≤S (a+1) := by
    dsimp only [S];rw [←total_succ];exact total_mono x B (order (Nat.lt_succ_self a))
  let A:=fun l=>S (b+(l+J))-S b
  have start : m≤A 0 := by
    have h:=mass (σ b) (by simpa only [Nat.add_zero] using endT 0 (by dsimp only [L];omega))
    have advance:=mono (show b+1≤b+(0+J) by omega)
    dsimp only [A];linarith only [h,jump b,advance]
  have monoA : Monotone A := fun i j h=>sub_le_sub_right (mono (by omega)) _
  have bounded (l : ℕ) (hl : l≤K) : (3/2:ℝ)^l*m≤A l := by
    induction l with
    | zero => simpa only [pow_zero,one_mul] using start
    | succ l ih =>
      let a:=b+(l+J)
      have late : σ a+1<T := by
        have later:=endT (l+J+1) (by dsimp only [L];omega)
        have next:=order (show a<b+(l+J+1) by dsimp only [a];omega)
        omega
      have cost := mono (show a≤b+L by dsimp only [a,L];omega)
      rw [shift] at cost
      have bound : 2*(S a-S b)≤S b := by dsimp only [b];linarith only [slow,cost]
      let τ:=fun i:ℕ=>σ (b+i)
      have strict : StrictMono τ := fun i j lt=>order (Nat.add_lt_add_left lt b)
      have fee := growth τ (σ a) strict (by simpa [τ] using ss)
        (order.monotone (show b+J≤a by dsimp only [a];omega))
        (fun j hj=>feas (b+j) (by dsimp only [L] at *;omega)) late
        (by simpa [τ] using feas b (show b≤F by omega))
        (feas a (by dsimp only [a,L] at *;omega)) (by simpa [τ,S] using start.trans (monoA (Nat.zero_le l)))
        (by simpa [τ,S] using bound)
      have inc := jump a
      change A l<2*(∑ k,weight x B (σ a) k) at fee
      rw [pow_succ',mul_assoc]
      apply (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num : (0:ℝ)≤3/2)).trans
      dsimp only [A,a] at fee inc ⊢
      rw [Nat.add_assoc b (l+J) 1,show l+J+1=l+1+J by omega] at inc
      linarith only [fee,inc]
  have limit:=bounded K le_rfl
  have top:=mono (show b+(K+J)≤s 8 from (show b+(K+J)≤b+L by dsimp only [L];omega).trans stop)
  have non : 0≤S b := Finset.sum_nonneg (fun k _=>coeff_nonneg _ _ _ _)
  dsimp only [A] at limit
  linarith only [count,limit,top,lastS,non]

lemma window_of_apart {n : ℕ} (x : Fin n → E) {B m : ℝ} (bp : 0<B)
    {T K : ℕ} (time : T=20*n+8*(K+3)+2) (cap : total x B T≤10*n)
    (positive : (0:ℝ)<n) (count : 10*(n:ℝ)<(3/2:ℝ)^K*m)
    (mass : ∀ s<T,m≤∑ i,weight x B s i)
    (growth : ∀ s t,1≤s → s+2≤t → t+1<T → (∀ i,0≤⟪point x B s,x i⟫) → (∀ i,0≤⟪point x B t,x i⟫) →
      m≤total x B t-total x B s → 2*(total x B t-total x B s)≤total x B s →
      total x B t-total x B s<2*(∑ i,weight x B t i)) : False := by
  apply delayed x bp (by norm_num : 1≤2) (by omega) cap positive count mass
  intro σ t order start apart _ late fs ft amount slow
  have gap := order (show 0<1 by omega)
  have gap' := order (show 1<2 by omega)
  exact growth (σ 0) t start (by omega) late fs ft amount slow

lemma window {n : ℕ} (x : Fin n → E) {B m : ℝ} (bp : 0<B)
    {T K : ℕ} (time : T=20*n+8*(K+3)+2) (cap : total x B T≤10*n)
    (positive : (0:ℝ)<n) (count : 10*(n:ℝ)<(3/2:ℝ)^K*m)
    (mass : ∀ s<T,m≤∑ i,weight x B s i)
    (growth : ∀ s t,1≤s → s≤t → t+1<T → (∀ i,0≤⟪point x B s,x i⟫) → (∀ i,0≤⟪point x B t,x i⟫) →
      m≤total x B t-total x B s → 2*(total x B t-total x B s)≤total x B s →
      total x B t-total x B s<2*(∑ i,weight x B t i)) : False := by
  apply window_of_apart x bp time cap positive count mass
  intro s t start apart
  exact growth s t start (by omega)

end LongTails.Proofs.SeparableLogisticFourthCount
