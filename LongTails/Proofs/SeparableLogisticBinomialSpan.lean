import LongTails.Proofs.SeparableLogisticGroupInterval
import LongTails.Proofs.SeparableLogisticBinomialWindows
import LongTails.Proofs.SeparableLogisticBinomialSelection
import LongTails.Proofs.SeparableLogisticNestedSelection

namespace LongTails.Proofs.SeparableLogisticBinomialSpan

open SeparableLogisticTrajectory SeparableLogisticCoverage SeparableLogisticNestedSelection
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma bound {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) (u : E) (hu : ‖u‖=1)
    {g c B θ κ e m τ U d : ℝ} (gp : 0<g) (gu : g≤1) (cg : c*g^2=1) (sep : ∀ i,g≤⟪u,x i⟫)
    (rn : 0<r) (bp : 0<B) (tp : 0<θ) (mp : 0<m) (mu : m≤1) (kp : 0<κ) (ku : κ≤1) (kg : κ≤g^2)
    (en : 0≤e) (tn : 0≤τ) (size : (n:ℝ)*θ≤κ*m/8) (dp : 0<d)
    (coal : 1/(B*θ)≤κ*m/4) (wake : 2/(B*θ)+(n:ℝ)*θ≤e*m) (heat : 2*(n:ℝ)≤B*m)
    (K J T : ℕ) (ledger : 2*(n:ℝ)*T/B≤e*m^2) (drift : (n:ℝ)*T*θ≤m*τ)
    (mass : ∀ t<T,m≤∑ i,weight x B t i) (totalU : total x B T≤U)
    (doubled : U<(3/2:ℝ)^K*m) (range : U<(1/(4*d))^J*m) :
    let k:ℝ:=r+2
    let C:=k+(n:ℝ)^2/(((n:ℝ)-k)^2-k)
    let h:=k*e+2*κ+2*r*(k+2)*τ
    let N:=2*max ((K+r).choose r) ((J+r+1).choose (r+1))
    2^30*k^4≤n → (n:ℝ)*(h+τ)≤1/4096 → c≤C+1/(128*n) → 512*(max 0 (c-C)+h+τ)≤d →
    (k+1)*(1/(B*θ)+(n:ℝ)*T*θ)≤d*m →
    ∀ σ : ℕ → ℕ,StrictMono σ → 1≤σ 0 → σ N+1<T → (∀ j≤N,∀ i,0≤⟪point x B (σ j),x i⟫) →
      2*(total x B (σ N)-total x B (σ 0))≤total x B (σ 0) → False := by
  intro k C h N large small near price thermal σ mono start late feas slow
  let S:=fun j=>total x B (σ j)
  let M:=fun j=>∑ i,weight x B (σ j) i
  have inc : Monotone S := fun _ _ h=>total_mono x B (mono.monotone h)
  have prefixPos : 0≤S 0 := Finset.sum_nonneg fun i _=>coeff_nonneg _ _ _ _
  have maxT i (iN : i≤N) : S i≤U := (total_mono x B ((mono.monotone iN).trans (by omega : σ N≤T))).trans totalU
  have rs : r-1+1=r := Nat.sub_add_cancel rn
  have sizeW : SeparableLogisticBinomialSelection.span (r-1) K≤N := by
    have a:=SeparableLogisticBinomialSelection.span_le (r-1) K
    rw [show K+(r-1)+1=K+r by omega,rs] at a
    exact a.trans (Nat.mul_le_mul_left 2 (le_max_left _ _))
  have step i : S i+M i≤S (i+1) := by
    have a:=total_mono x B (Nat.succ_le_of_lt (mono (Nat.lt_succ_self i)))
    rw [total_succ] at a;exact a
  obtain ⟨last,ll,pattern⟩:=SeparableLogisticBinomialSelection.select S M (r-1) inc step K 0
    (fun i _ hi=>mass _ (by have a:=mono.monotone (show i≤N by omega);omega))
    (by rw [Nat.zero_add];linarith only [maxT _ sizeW,prefixPos,doubled])
  rw [Nat.zero_add] at ll
  obtain ⟨t,t0,tr,edges,halves,light⟩:=pattern.times inc
  rw [rs] at tr edges
  let s:=fun i=>σ (t i)
  let H:=fun j : ℕ=>match j with | 0=>S 0 | l+1=>S (t (l+1))-S (t l)
  have fst : s 0=σ 0 := by simp [s,t0]
  have terminal : s r≤σ N := by dsimp only [s];rw [tr];exact mono.monotone (ll.le.trans sizeW)
  have good i (ir:i≤r) : t i≤N := by
    cases i with
    | zero => rw [t0];omega
    | succ i => exact (edges i (by omega)).2.2.trans (ll.le.trans sizeW)
  have halvesH j (jr:j<r) : 2*H (j+1)≤H j := by
    cases j with
    | zero =>
      change 2*(S (t 1)-S (t 0))≤S 0
      rw [t0];linarith only [slow,inc (good 1 (by omega))]
    | succ j => exact halves j (by omega)
  have lastH : 2*M (t r)≤H r := by
    obtain ⟨j,jr⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt rn)
    rw [jr] at tr light ⊢
    simpa only [Nat.succ_sub_one,H,tr] using light
  obtain ⟨G,card,norm,ang,cold⟩:=SeparableLogisticGroupInterval.stable x hx u hu gp cg sep rn bp tp mp mu kp ku en tn size coal wake heat s H T (σ N)
    (fst ▸ start) late terminal (by rw [fst])
    (fun j jr=>⟨mono.monotone (edges j jr).1.le,mono.monotone ((edges j jr).2.2.trans_eq tr.symm)⟩)
    (fun j _=>by rw [fst];exact mono.monotone (Nat.zero_le _)) (fun _ _=>rfl)
    (fun j jr=>(edges j jr).2.1) halvesH (fst ▸ slow) lastH ledger drift mass
    (fun j jr=>feas _ (good j jr)) large small near
  let rows:=fun j=>∑ i∈G,max 0 (-⟪x i,x j⟫)
  have non i : 0≤rows i := Finset.sum_nonneg fun j _=>le_max_left _ _
  have cost : (∑ j∈G,rows j)≤d := by dsimp only [rows];rw [Finset.sum_comm];exact ang.trans price
  have dot j (_:j∈G) i (ig:i∈G) (_:i≠j) : -rows j≤⟪x i,x j⟫ := by
    have z:=Finset.single_le_sum (s:=G) (f:=fun i=>max 0 (-⟪x i,x j⟫)) (fun a _=>le_max_left _ _) ig
    dsimp only [rows];linarith only [z,le_max_right 0 (-⟪x i,x j⟫)]
  have confined : SeparableLogisticCounting.confined (SeparableLogisticTouchWindows.block x B θ σ) G 0 N := by
    intro j jN i hi
    obtain ⟨t,win,touch⟩:=Finset.mem_biUnion.mp hi
    obtain ⟨lo,top⟩:=Finset.mem_Ico.mp win
    exact cold t (fst ▸ (mono.monotone (Nat.zero_le _)).trans lo) (top.trans_le (mono.monotone (by omega))) touch
  have fail:=SeparableLogisticBinomialWindows.count x hx bp tp dp mp σ mono N J T G (r:=r+1) card rows non cost dot norm
    (by omega) (fun j hj=>feas j hj.le) confined (fun _ _ ht=>mass _ (by omega))
    (by rw [card];push_cast;exact thermal) (by change S N-S 0<_;linarith only [maxT N le_rfl,prefixPos,range]) (by
      intro j jN a
      have hi:=mono.monotone (show j≤N by omega)
      apply SeparableLogisticCoverage.no_singleton x u a (σ j) hx hu (sep a) gp gu mp bp tp
      · rw [Fintype.card_fin];nlinarith only [size,mul_le_mul_of_nonneg_right kg mp.le]
      · nlinarith only [coal,mul_le_mul_of_nonneg_right kg mp.le]
      · exact feas j (by omega) a
      · exact mass _ (by omega)
      · exact mass _ (by omega))
  have big : 2*(J+r+1).choose (r+1)≤N := Nat.mul_le_mul_left 2 (le_max_right _ _)
  have pos : 0<(J+(r+1)).choose (r+1) := Nat.choose_pos (by omega)
  unfold SeparableLogisticBinomialCounting.wid at fail
  rw [show J+r+1=J+(r+1) by omega] at big
  omega

end LongTails.Proofs.SeparableLogisticBinomialSpan
