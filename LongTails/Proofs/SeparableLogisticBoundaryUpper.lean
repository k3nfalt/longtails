import LongTails.Proofs.SeparableLogisticTripleHitting
import LongTails.Proofs.SeparableLogisticBoundaryScales
import LongTails.Proofs.SeparableLogisticPairRun

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticBoundaryUpper

open LongTails.Setups.SeparableLogisticLossGD LongTails.Algorithms.SeparableLogisticTripleRate
open SeparableLogisticCornerBoxes SeparableLogisticTrajectory SeparableLogisticExecution SeparableLogisticCriticalGeometry

lemma hit {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε) (he : p.ε<Real.log 2)
    (hn : (p.n:ℕ)=3) (d : ℝ) (hc : (p.R/p.γ)^2=33/4+d) (hd : 0<d) (hl : d≤1/10^6) :
    0<boundaryRate p ∧ loss D.val ((stoppedStep D.val (boundaryRate p))^[boundaryCount p.ε d] 0)≤p.ε := by
  let x := row D.val
  let m := min (1/2:ℝ) ((p.n:ℝ)*p.ε/2)
  let F := 24*Real.log (2/p.ε)/Real.log (1/d)
  let N := ⌊F⌋₊+1
  let K := boundaryCount p.ε d
  let δ := min (m/10^9) d
  let θ := δ/((K:ℝ)+1)
  let B := max (2/m) (1/(θ*δ))
  let τ := (tol:ℝ)/2
  have kn : K=2+10^8*(N+3) := by dsimp only [K,N,F,boundaryCount]; omega
  have kp : 2<K := by omega
  have hn' : (p.n:ℝ)=3 := by exact_mod_cast hn
  have hm : 0<m := lt_min (by norm_num) (by positivity)
  have hm' : m≤1/2 := min_le_left _ _
  have hδ : 0<δ := lt_min (by positivity) hd
  have hδm : δ≤m/10^9 := min_le_left _ _
  have hδd : δ≤d := min_le_right _ _
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hden : 0<(K:ℝ)+1 := by positivity
  have rnd (t : ℕ) (ht : t≤K) : (t:ℝ)*θ≤δ := by
    dsimp only [θ]; rw [←mul_div_assoc,div_le_iff₀ hden]
    nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (t:ℝ)≤K) hδ.le,hδ]
  have one := rnd 1 (by omega)
  rw [Nat.cast_one,one_mul] at one
  have hp : 0<B := lt_of_lt_of_le (by positivity : 0<2/m) (le_max_left _ _)
  have hmB := (div_le_iff₀ hm).mp (show 2/m≤B from le_max_left _ _)
  have hsB := (div_le_iff₀ (mul_pos hθ hδ)).mp (show 1/(θ*δ)≤B from le_max_right _ _)
  have err : 1/(B*θ)≤δ := by rw [div_le_iff₀ (mul_pos hp hθ)]; linarith only [hsB]
  have dt : (p.R/p.γ)^2-33/4=d := by linarith only [hc]
  unfold boundaryRate
  rw [dt]
  change 0<B*(p.n:ℝ)/p.R^2 ∧ loss D.val ((stoppedStep D.val (B*(p.n:ℝ)/p.R^2))^[K] 0)≤p.ε
  refine ⟨by positivity,?_⟩
  by_contra! miss
  obtain ⟨hf,hu⟩ := SeparableLogisticTripleHitting.failed_prefix D hR hγ hε hn B K hmB miss
  have ht : τ=1/200000 := by norm_num [τ,tol]
  have ht' : τ≤(tol:ℝ) := by norm_num [τ,tol]
  have cap : total x B K≤256 := hu.trans (by linarith only [hc,hl])
  have mass : total x B (2+10^8*(N+3))<(10^8:ℕ)*τ := by rw [←kn,ht]; norm_num; linarith only [cap]
  obtain ⟨s,s₀,s₁,s₂⟩ := SeparableLogisticLowBlocks.block x B τ (10^8) (N+3) mass
  rw [←kn] at s₁
  let t := s+N+1
  have t₀ : 2≤t := by dsimp [t]; omega
  have t₁ : t+1<K := by dsimp [t]; omega
  have small (v : ℕ) (hs : s≤v) (hv : v≤t+1) : (∑ l,weight x B v l)≤τ :=
    s₂ v hs (by dsimp [t] at hv; omega)
  have s₃ := small t (by dsimp [t]; omega) (by omega)
  have s₄ := small (t+1) (by dsimp [t]; omega) le_rfl
  have hx := row_norm D hR
  obtain ⟨i,j,hi,hj,hji,ff,fg⟩ := SeparableLogisticLastTouch.corner x hx hp hθ hm
    (show 0<τ by rw [ht]; norm_num) (by rw [ht]; norm_num)
    (by rw [Fintype.card_fin,hn',ht]; linarith only [one,hδm,hm])
    (err.trans (by rw [ht]; linarith only [hδm,hm])) (err.trans (by rw [ht]; linarith only [hδd,hl]))
    t (hf t (by omega)) (hf (t+1) t₁) s₃
  have hij := SeparableLogisticTripleHitting.distinct D hR hγ (by linarith only [hc,hl]) (by rw [ht]; norm_num) hji
  obtain ⟨k,C⟩ := SeparableLogisticTriple.complete hij (by simpa only [Fintype.card_fin] using hn)
  obtain ⟨hX,hY,hxy,ki,kj,_,cold⟩ := SeparableLogisticCriticalTriple.endpoint x C t t₀ hp hθ hm hm' one
    (by norm_num [tol]; linarith only [hδd,hl]) (by linarith only [hδm,hm]) err (rnd t (by omega))
    (sq_pos_of_pos (div_pos hR hγ)) hc.le hd.le (by linarith only [hl]) (f:=τ)
    (by rw [ht]; norm_num) ht' (by rw [ht]; norm_num [tol]; linarith only [hc,hl])
    (SeparableLogisticCriticalData.cone D hR hγ C) hx ((real_inner_comm _ _).trans_le hji.le) fg ff hj hi
    (hf 1 (by omega)) (hf 2 kp) (s₃.trans ht') (s₄.trans ht')
  have H := SeparableLogisticPairRun.duration x C s N hp hθ hm err
    (by linarith only [hm,hδm]) (by linarith only [one,hm,hδm]) (by positivity : 0<100*d)
    (by linarith only [hl]) hX hY (by linarith only [hxy,hδd,hd]) ki kj
    (fun v _ hv => hf v (by change v≤t at hv; omega))
    (fun v hs hv => (small v hs (by change v≤t at hv; omega)).trans_lt (by rw [ht]; norm_num))
    (fun v hs hv => cold v (by omega) hv) (rnd (N+1) (by dsimp [t] at t₁; omega))
    ((total_mono x B (show s+N+1≤K by change t≤K; omega)).trans cap)
  have Z := SeparableLogisticBoundaryScales.upper hε he hd hl
  have m' : m=min (1/2:ℝ) (3*p.ε/2) := by dsimp only [m]; rw [hn']
  change (N:ℝ)≤Real.log (256/(m/2))/Real.log (1/(2*(100*d))) at H
  rw [m'] at H
  have bad : (N:ℝ)≤F := H.trans Z
  have finer := Nat.lt_floor_add_one F
  dsimp only [N] at bad
  rw [Nat.cast_add,Nat.cast_one] at bad
  exact finer.not_ge bad

end LongTails.Proofs.SeparableLogisticBoundaryUpper
