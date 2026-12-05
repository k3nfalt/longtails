import LongTails.Proofs.SeparableLogisticSparseTransition
import LongTails.Proofs.SeparableLogisticSparseWindow
import LongTails.Proofs.SeparableLogisticChainWindow

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticReferenceChain
open LongTails.Proofs.SeparableLogisticChainRoot
open LongTails.Proofs.SeparableLogisticFeasibleTimes

namespace LogisticUniformSparseChronology

lemma exhaustive_of_growth {p : Params} (D : Instance p) (hR : 0<p.R)
    {B θ m e d U : ℝ} (T K J : ℕ) (hB : 0<B) (hθ : 0<θ) (hm : 0<m)
    (he : 0<e) (eu : e≤1/128) (ed : e≤d) (hnm : m≤(p.n:ℝ)/2)
    (hT : 2*U+(1+J*(K+6):ℕ)<T)
    (htau : 1/(B*θ)≤e*m) (hghost : (p.n:ℝ)*θ≤e*m) (hwork : 2*(p.n:ℝ)*T/B≤e*m^2)
    (hJ : U<2^J*((p.n:ℝ)/2)) (hK : U<(1+1/(128*d))^K*m)
    (growth : ∀ t (P : Chain (row D.val) B m (1/(4*U)) e t 1)
      (Z : Chain (row D.val) B m (1/(4*U)) e t 2),
      4*(∑ i,weight (row D.val) B t i)≤P.H →
      (∀ i,0≤⟪point (row D.val) B t,row D.val i⟫) →
      m≤∑ i,weight (row D.val) B t i → m≤∑ i,weight (row D.val) B (t+1) i →
      Z.H<128*d*(∑ i,weight (row D.val) B t i))
    (hmass : ∀ t<T,m≤∑ i,weight (row D.val) B t i) (hU : total (row D.val) B T≤U) :
    False := by
  let x:=row D.val
  let L:=K+6
  let F:=1+J*L
  have hF : 2*total x B T+(F:ℝ)<T := by linarith only [hU,hT]
  obtain ⟨σ,hσ,hend,feas⟩:=selected x hB.le T F hF
  let b:=fun j : ℕ=>1+j*L
  let S:=fun i : ℕ=>total x B (σ i)
  have sm : Monotone S := fun i j hij=>total_mono x B (hσ.monotone hij)
  have first (j : ℕ) : 1≤σ (b j) := (by dsimp [b]; omega : 1≤b j).trans (hσ.id_le _)
  have h0 : (p.n:ℝ)/2≤S (b 0) := by simpa [S] using first_mass x B (first 0)
  have hsu : S (b J)≤U := (total_mono x B hend).trans hU
  obtain ⟨j,hj,slow⟩:=LongTails.Proofs.SeparableLogisticChainWindow.slow
    (S:=fun k=>S (b k)) (δ:=1) J (by norm_num) h0 (by norm_num;exact hsu.trans_lt hJ)
  let s0:=b j
  have bn : b j+L=b (j+1) := by dsimp [b]; ring
  have endF : s0+L≤F := bn ▸ Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
  have slow' : S (s0+L) - S s0≤S s0 := by rw [show s0+L=b (j+1) from bn];simpa [s0] using slow
  let A:=fun l : ℕ=>S (s0+(l+1))-S s0
  let a:=fun l : ℕ=>∑ i,weight x B (σ (s0+(l+1))) i
  have avmono : Monotone A := fun i j hij=>sub_le_sub_right (sm (by omega)) _
  have leF (l : ℕ) (hg : l≤K+6) : s0+l≤F := (Nat.add_le_add_left hg s0).trans endF
  have time (z : ℕ) (gz : z<K+6) : σ (s0+z)<T :=
    (hσ (show s0+z<s0+(K+6) by omega)).trans_le ((hσ.monotone endF).trans hend)
  have th (l : ℕ) (hl : l<K+4) : σ (s0+(l+1))+1<T := by
    have h1:=hσ (show s0+(l+1)<s0+(l+2) by omega)
    have h2:=time (l+2) (by omega)
    omega
  have many (k : ℕ) (ht : k<T) : (Fintype.card (Fin p.n):ℝ)*θ<∑ i,weight x B k i := by
    rw [Fintype.card_fin]
    nlinarith only [hghost,hmass k ht,mul_le_mul_of_nonneg_right eu hm.le,hm]
  have spos : 0<S s0 := hm.trans_le (hnm.trans (by simpa [s0,S] using first_mass x B (first j)))
  have tu (l : ℕ) (hl : l≤K+6) : S (s0+l)≤U := (total_mono x B ((hσ.monotone (leF l hl)).trans hend)).trans hU
  have croot (k : ℕ) (ht : 1≤k) (hmk : m≤total x B k) (kt : k<T) :
      1/(B*θ) ≤ total x B k/2 := by
    nlinarith only [htau,mul_le_mul_of_nonneg_right eu hm.le,hmk,hm]
  let t0:=σ s0
  have t0pos : 1≤t0:=first j
  have t0T : t0<T:=by simpa [t0] using time 0 (by omega)
  have base : m≤S s0 := hnm.trans (by simpa [s0,S] using first_mass x B t0pos)
  have t0U : S s0≤U:=by simpa using tu 0 (by omega)
  let root0:=root x t0pos hB hθ he.le (row_norm D hR) base (croot _ t0pos base t0T) t0U (many _ t0T)
  have initial : m≤A 0 := by
    have hgap:=hσ (show s0<s0+1 by omega)
    have hm0:=hmass _ t0T
    have grow:=total_mono x B (show σ s0+1≤σ (s0+1) by omega)
    rw [total_succ] at grow
    change m≤S (s0+1)-S s0
    dsimp only [S,t0] at grow hm0 ⊢
    linarith
  have jump (l : ℕ) : A l+a l≤A (l+1) := by
    have grow:=total_mono x B (show σ (s0+(l+1))+1≤σ (s0+(l+1+1)) from
      hσ (by omega))
    rw [total_succ] at grow
    change S (s0+(l+1))-S s0+a l≤S (s0+(l+1+1))-S s0
    dsimp only [a,S]
    linarith only [grow]
  have Acap : A (K+4)≤S s0 := by
    have z:=sm (show s0+(K+4+1)≤s0+L by dsimp only [L];omega)
    change S (s0+(K+4+1))-S s0≤S s0
    linarith only [z,slow']
  have budget := LogisticUniformSparseWindow.window_price A a spos hm (he.trans_le ed) K
    avmono initial Acap (by
      change S (s0+(K+4+1))-S s0≤U
      linarith only [tu (K+4+1) (by omega),spos]) (fun l=>Finset.sum_nonneg fun i _=>Real.sigmoid_nonneg _)
    (fun l _=>jump l)
  apply (not_le_of_gt hK) (budget ?_)
  intro l hl small
  let idx:=s0+(l+1)
  let t:=σ idx
  have tpos : 1≤t := t0pos.trans (hσ.monotone (by dsimp [idx];omega))
  have tm : t<T:=time (l+1) (by omega)
  have oldm : m≤total x B t := base.trans (sm (by dsimp [idx];omega))
  let P:=root x tpos hB hθ he.le (row_norm D hR) oldm (croot t tpos oldm tm) (tu (l+1) (by omega)) (many t tm)
  let Z:=extend x root0 hB hm he.le (row_norm D hR) (feas s0 (by simpa using leF 0 (by omega)))
    (hσ.monotone (show s0 ≤ idx by dsimp [idx];omega)) tm.le (initial.trans (avmono (Nat.zero_le _)))
    ((avmono (show l≤K+4 by omega)).trans Acap) (by simpa using hwork)
  have inc : 4*(∑ i,weight x B t i)≤P.H := small.trans (sm (show s0 ≤ idx by dsimp [idx];omega))
  exact (growth t P Z inc (feas idx (leF (l+1) (by omega))) (hmass t tm) (hmass (t+1) (th l hl))).le

lemma exhaustive {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0≤p.γ)
    {B θ m e d U : ℝ} (T K J : ℕ) (hB : 0<B) (hθ : 0<θ) (hm : 0<m)
    (he : 0<e) (eu : e≤1/128) (ed : e≤d) (hnm : m≤(p.n:ℝ)/2)
    (hT : 2*U+(1+J*(K+6):ℕ)<T)
    (htau : 1/(B*θ)≤e*m) (hghost : (p.n:ℝ)*θ≤e*m) (hwork : 2*(p.n:ℝ)*T/B≤e*m^2)
    (hJ : U<2^J*((p.n:ℝ)/2)) (hK : U<(1+1/(128*d))^K*m)
    (geom : 3-9*(p.γ/p.R)^2≤d) (geometry : 5≤16*(p.γ/p.R)^2)
    (hmass : ∀ t<T,m≤∑ i,weight (row D.val) B t i) (hU : total (row D.val) B T≤U) :
    False := by
  have up : 0<U := by
    have non : 0≤total (row D.val) B T := Finset.sum_nonneg fun i _=>coeff_nonneg _ _ _ _
    have ht : 1≤T := by
      by_contra! no
      have z : T=0 := by omega
      rw [z,Nat.cast_zero] at hT
      linarith only [hT,non,hU,show (0:ℝ)≤((1+J*(K+6):ℕ):ℝ) by positivity]
    have hh := first_mass (row D.val) B ht
    rw [Fintype.card_fin] at hh
    exact (show 0<(p.n:ℝ)/2 by positivity).trans_le (hh.trans hU)
  apply exhaustive_of_growth D hR T K J hB hθ hm he eu ed hnm hT htau hghost hwork hJ hK _ hmass hU
  intro t P Z inc feas f₀ f₁
  exact LogisticUniformSparseTransition.growth D hR hγ P Z hm hB hθ he.le eu hghost htau
    (by positivity) ed geom geometry inc feas f₀ f₁

end LogisticUniformSparseChronology
