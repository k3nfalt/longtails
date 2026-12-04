import LongTails.Algorithms.SeparableLogisticTripleRate
import LongTails.Proofs.SeparableLogisticCriticalTriple
import LongTails.Proofs.SeparableLogisticLowSteps

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticTripleHitting

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticTrajectory SeparableLogisticExecution
open SeparableLogisticCornerBoxes SeparableLogisticNormalization SeparableLogisticCriticalGeometry

lemma failed_prefix {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ)
    (hε : 0<p.ε) (hn : (p.n:ℕ)=3) (B : ℝ) (K : ℕ)
    (hmB : 2≤B*min (1/2) ((p.n:ℝ)*p.ε/2))
    (miss : p.ε<loss D.val ((stoppedStep D.val (B*(p.n:ℝ)/p.R^2))^[K] 0)) :
    let x := row D.val
    (∀ j,j<K → min (1/2) ((p.n:ℝ)*p.ε/2)≤∑ i,weight x B j i) ∧
      total x B K≤24*(p.R/p.γ)^2 := by
  let x := row D.val
  let n := (p.n:ℝ)
  let m := min (1/2) (n*p.ε/2)
  have hn' : n=3 := by dsimp only [n]; exact_mod_cast hn
  have hnp : 0<n := by linarith
  have hm : 0<m := lt_min (by norm_num) (by positivity)
  have hx := row_norm D hR
  have hr (i) : signed D.val i=p.R • x i := by simp [x,row,smul_smul,hR.ne']
  have hf (j : ℕ) (hj : j<K) : m≤∑ i,weight x B j i := by
    have hbad : p.ε<loss D.val ((step D.val (B*n/p.R^2))^[j] 0) := by
      by_contra! hh
      exact (not_lt_of_ge (stopped_reaches D.val _ hj.le hh)) miss
    rw [path_scaled D.val x hR.ne' hr] at hbad
    unfold loss at hbad
    simp_rw [score_scaled D.val x hR.ne' hr] at hbad
    rw [lt_div_iff₀ hnp] at hbad
    simpa [m,n] using mass_of_failure x B p.ε j (by simpa [mul_comm] using hbad)
  obtain ⟨u,hu,hsep⟩ := SeparableLogisticComparator.exists_separator D hγ
  have hg : 0<p.γ/(2*p.R) := by positivity
  have hs (i) : p.γ/(2*p.R)≤⟪u,x i⟫ := by
    dsimp only [x,row]; rw [real_inner_smul_right]
    convert mul_le_mul_of_nonneg_left (hsep i) (inv_pos.mpr hR).le using 1; ring
  have htot := total_bound x u B hg hu hs hx hm hmB K hf
  refine ⟨hf,htot.trans_eq ?_⟩
  rw [Fintype.card_fin,show (p.n:ℝ)=3 from hn']
  field_simp
  ring

lemma distinct {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ)
    {i j : Fin p.n} {τ : ℝ} (hc : (p.R/p.γ)^2≤9) (hτ : τ≤1/10)
    (hji : ⟪row D.val j,row D.val i⟫<τ) : i≠j := by
  let x := row D.val
  rintro rfl
  rw [real_inner_self_eq_norm_sq] at hji
  have hdis := cone_margin D hR (fun l => if l=i then (1:ℝ) else 0)
    (fun _ => by split <;> norm_num) (by simp)
  simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,one_mul,ite_smul,one_smul,zero_smul] at hdis
  have H : 1≤(p.R/p.γ)^2*‖x i‖^2 := by
    have hh := pow_le_pow_left₀ (div_pos hγ hR).le hdis 2
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hγ)]
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hR)] at hh
    linarith only [hh]
  have hh := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x i‖)
  linarith only [H,hh,hji,hτ]

lemma hit {p : Params} (D : Instance p) (hR : 0<p.R) (hγ : 0<p.γ) (hε : 0<p.ε)
    (hn : (p.n:ℕ)=3) (hc : (p.R/p.γ)^2≤33/4) :
    let η := LongTails.Algorithms.SeparableLogisticTripleRate.rate p
    0<η ∧ loss D.val ((stoppedStep D.val η)^[10^8] 0)≤p.ε := by
  let n := (p.n:ℝ)
  let m := min (1/2) (n*p.ε/2)
  let θ := m/10^19
  let δ := m/10^9
  let B := max (2/m) (1/(θ*δ))
  let x := row D.val
  have hn' : n=3 := by dsimp only [n]; exact_mod_cast hn
  have hm : 0<m := lt_min (by norm_num) (by positivity)
  have hm' : m≤1/2 := min_le_left _ _
  have ht : 0<θ := by dsimp [θ]; positivity
  have hd : 0<δ := by dsimp [δ]; positivity
  have hb : 0<B := lt_of_lt_of_le (by positivity : 0<2/m) (le_max_left _ _)
  have hBm := (div_le_iff₀ hm).mp (show 2/m≤B from le_max_left _ _)
  have hBd := (div_le_iff₀ (mul_pos ht hd)).mp (show 1/(θ*δ)≤B from le_max_right _ _)
  have he : 1/(B*θ)≤δ := by rw [div_le_iff₀ (mul_pos hb ht)]; linarith only [hBd]
  have hd' : δ≤(tol:ℝ) := by norm_num [δ,tol]; linarith only [hm']
  have hscale : (tol:ℝ)=1/10^5 := by norm_num [tol]
  have htδ : θ≤δ := by dsimp only [θ,δ]; linarith only [hm]
  have hδm : δ≤m/10000 := by dsimp only [δ]; linarith only [hm]
  have hx := row_norm D hR
  change 0<B*n/p.R^2 ∧ loss D.val ((stoppedStep D.val (B*n/p.R^2))^[10^8] 0)≤p.ε
  refine ⟨by positivity,?_⟩
  by_contra! miss
  obtain ⟨hf,hbound⟩ := failed_prefix D hR hγ hε hn B (10^8) hBm miss
  have hcap : total x B (10^8)≤198 := hbound.trans (by linarith only [hc])
  obtain ⟨t,t₀,t₁,s₀,s₁⟩ := SeparableLogisticLowSteps.consecutive x B hcap
  have hcur := hf t (by omega)
  have hnext := hf (t+1) (by omega)
  obtain ⟨i,j,hi,hj,hji,ff,fg⟩ := SeparableLogisticLastTouch.corner x hx hb ht hm
    (show 0<(tol:ℝ) by rw [hscale]; norm_num) (by rw [hscale]; norm_num)
    (by rw [Fintype.card_fin,show (p.n:ℝ)=3 from hn',hscale]; dsimp only [θ]; linarith only [hm])
    (he.trans (by dsimp only [δ]; rw [hscale]; linarith only [hm])) (he.trans hd') t hcur hnext s₀
  have cpos : 0<(p.R/p.γ)^2 := sq_pos_of_pos (div_pos hR hγ)
  have hneq := distinct D hR hγ (hc.trans (by norm_num)) (show (tol:ℝ)≤1/10 by norm_num [tol]) hji
  obtain ⟨k,C⟩ := SeparableLogisticTriple.complete hneq (by simpa only [Fintype.card_fin] using hn)
  have tmax : (t:ℝ)≤10^8 := by exact_mod_cast (show t≤10^8 by omega)
  have round : (t:ℝ)*θ≤δ := by
    have hh := mul_le_mul_of_nonneg_right tmax ht.le
    dsimp only [θ,δ] at hh ⊢; linarith only [hh,hm]
  exact SeparableLogisticCriticalTriple.impossible x C t t₀ hb ht hm hm' htδ hd' hδm he round
    cpos hc (SeparableLogisticCriticalData.cone D hR hγ C) hx ((real_inner_comm _ _).trans_le hji.le)
    fg ff hj hi (hf 1 (by decide)) (hf 2 (by decide)) hcur hnext (hf (t+2) t₁) s₀ s₁

end LongTails.Proofs.SeparableLogisticTripleHitting
