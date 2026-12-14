import LongTails.Proofs.SeparableLogisticVariablePadding
import LongTails.Proofs.SeparableLogisticEmpiricalEmbedding

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution SeparableLogisticGroupedData SeparableLogisticStable

variable {p q : Params} {J : ℕ} {η : ℝ}

lemma pad (rp : 0 < p.R) (gp : 0 < p.γ) (hr : q.R = p.R) (hn : (q.n:ℕ)+1 = (p.n:ℕ))
    (he : q.ε = p.ε/((q.n:ℝ)/(p.n:ℝ))) (D : Data q) (rD : radius D = p.R)
    (gD : 0 < margin D) (room : (p.R/margin D)^2 + 1 ≤ (p.R/p.γ)^2)
    (miss : ∀ t ≤ J, q.ε < loss D ((stoppedStep D (η*((q.n:ℝ)/(p.n:ℝ))))^[t] 0)) :
    ∃ I : Instance p, ∀ t ≤ J, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  let a := p.γ / margin D
  let g := Real.sqrt (1-a^2)
  have ap : 0 < a := div_pos gp gD
  have low : (p.γ / p.R)^2 ≤ 1-a^2 := by
    have hm := mul_le_mul_of_nonneg_right room (sq_nonneg (p.γ / p.R))
    rw [add_mul,one_mul,← mul_pow,← mul_pow] at hm
    rw [show p.R/margin D*(p.γ/p.R) = a by dsimp [a]; field_simp,
      show p.R/p.γ*(p.γ/p.R) = 1 by field_simp] at hm
    linarith only [hm]
  have sg := sq_pos_of_pos (div_pos gp rp)
  have tg : 0 < g := Real.sqrt_pos.mpr (sg.trans_le low)
  have gs : g^2 = 1-a^2 := Real.sq_sqrt (sg.le.trans low)
  have gl : p.γ/p.R ≤ g := (sq_le_sq₀ (div_pos gp rp).le tg.le).mp (low.trans_eq gs.symm)
  let outer := {p with R := p.γ/g}
  have out : 0 < outer.R := div_pos gp tg
  have le : outer.R ≤ q.R := by
    rw [hr]
    exact (div_le_iff₀ tg).mpr (by linarith only [(div_le_iff₀ rp).mp gl,mul_comm g p.R])
  let inner := {q with γ := margin D}
  let core : Instance inner := ⟨⟨D.x,D.positive⟩,rfl,rD.trans hr.symm⟩
  have lt : (inner.n:ℕ) < (outer.n:ℕ) := by change (q.n:ℕ) < (p.n:ℕ); omega
  let e : Fin inner.n ↪ Fin outer.n := Fin.castLEEmb lt.le
  let b : Fin outer.n := ⟨inner.n,lt⟩
  have ne (i : Fin inner.n) : e i ≠ b := fun eq => (Nat.ne_of_lt i.isLt) (congrArg Fin.val eq)
  let f : Fin inner.n × Fin 1 ⊕ Fin 1 ≃ Fin outer.n := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,mul_one]; exact hn)
  have h₁ : a*inner.γ=outer.γ := div_mul_cancel₀ _ gD.ne'
  have h₂ : g*outer.R=outer.γ := mul_div_cancel₀ _ tg.ne'
  have hm := SeparableLogisticOrthogonalPadding.margin_eq core e b ne f
    (by decide) (by decide) ap tg gD out (by linarith only [gs]) h₁ h₂
  have hrad := SeparableLogisticVariablePadding.radius core e b f (by decide) out le
  let raw := SeparableLogisticOrthogonalPadding.dataset core.val e b f
  refine ⟨⟨⟨raw.x,raw.positive⟩,hm,hrad.trans hr⟩,fun t ht => ?_⟩
  apply SeparableLogisticPaddedExecution.misses_core core e b ne f (by decide) η t
  · change p.ε ≤ (((1:ℕ):ℝ)*(q.n:ℝ)/(p.n:ℝ))*q.ε
    rw [Nat.cast_one,one_mul,he,mul_div_cancel₀ _ (by positivity : (q.n:ℝ)/(p.n:ℝ) ≠ 0)]
  · rw [Nat.cast_one,one_mul]
    exact miss t ht

variable {ι K : Type} [Fintype ι] [Fintype K]

lemma compress (rp : 0 < p.R) (c : ι → ℕ) (v : ι → EuclideanSpace ℝ K)
    (hc : ∀ i, 0 < c i) (hn : ∑ i,c i = (q.n:ℕ)) (hr : q.R=p.R)
    (e : (Σ i, Fin (c i)) ≃ Fin q.n) (hv : ∀ i, ‖v i‖ ≤ 1) (ha : ∃ i, ‖v i‖ = 1)
    (w : EuclideanSpace ℝ K) (hw : ∀ i, 1 ≤ ⟪w,v i⟫)
    (room : ‖w‖^2 + 1 ≤ (p.R/p.γ)^2) :
    ∃ I : EuclideanSpace ℝ K →ₗ[ℝ] Point q,
      (∀ z i, ⟪I z,I (v i)⟫ = ⟪z,v i⟫) ∧ radius (data q c e I v) = p.R ∧
      0 < margin (data q c e I v) ∧ (p.R/margin (data q c e I v))^2 + 1 ≤ (p.R/p.γ)^2 := by
  obtain ⟨a,ha⟩ := ha
  let S := Submodule.span ℝ (Set.range v)
  let z := S.starProjection w
  have hs (i : ι) : 1 ≤ ⟪z,v i⟫ := by
    have h : v i ∈ S := Submodule.subset_span (Set.mem_range_self i)
    dsimp only [z]
    rw [S.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr h]
    exact hw i
  have nz : 0 < ‖z‖ := by
    have h := (hs a).trans (real_inner_le_norm z (v a))
    rw [ha,mul_one] at h
    exact zero_lt_one.trans_le h
  let u := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,nz.ne']
  have hmem : u ∈ S := S.smul_mem _ (S.starProjection_apply_mem w)
  obtain ⟨I,ui,keep,dot⟩ := SeparableLogisticRowSpan.compress q v u hu hmem c hc hn
  let D := data q c e I v
  have rad : radius D = p.R := by
    refine SeparableLogisticInstances.radius_of_witness D ?_ (e ⟨a,⟨0,hc a⟩⟩) ?_
    · intro i
      change ‖q.R • I (v (e.symm i).1)‖ ≤ _
      rw [hr,norm_smul,Real.norm_of_nonneg rp.le,keep]
      exact mul_le_of_le_one_right rp.le (hv _)
    · change p.R ≤ ‖q.R • I (v (e.symm (e ⟨a,⟨0,hc a⟩⟩)).1)‖
      rw [e.symm_apply_apply,hr,norm_smul,Real.norm_of_nonneg rp.le,keep,ha,mul_one]
  have mg : p.R/‖z‖ ≤ margin D := by
    apply le_trans _ (le_ciSup (SeparableLogisticReplication.bound D)
      (⟨I u,ui⟩ : {v : Point q // ‖v‖=1}))
    apply le_ciInf
    intro i
    change p.R/‖z‖ ≤ ⟪I u,signed (data q c e I v) i⟫
    rw [signed_at,hr,real_inner_smul_right,dot]
    dsimp only [u]
    rw [real_inner_smul_left,← mul_assoc,div_eq_mul_inv]
    exact le_mul_of_one_le_right (mul_pos rp (inv_pos.mpr nz)).le (hs _)
  have mgp := (div_pos rp nz).trans_le mg
  have bound : p.R/margin D ≤ ‖z‖ := (div_le_iff₀ mgp).mpr
    ((div_le_iff₀ nz).mp mg |>.trans_eq (mul_comm _ _))
  refine ⟨I,dot,rad,mgp,le_trans (add_le_add_left ?_ _) room⟩
  exact pow_le_pow_left₀ (div_pos rp mgp).le
    (bound.trans (S.norm_starProjection_apply_le w)) 2

lemma realize_grouped (rp : 0 < p.R) (gp : 0 < p.γ)
    (c : ι → ℕ) (v : ι → EuclideanSpace ℝ K) (hc : ∀ i, 0 < c i)
    (hn : (∑ i,c i) + 1 = (p.n:ℕ)) (hv : ∀ i, ‖v i‖ ≤ 1) (ha : ∃ i, ‖v i‖ = 1)
    (w : EuclideanSpace ℝ K) (hw : ∀ i, 1 ≤ ⟪w,v i⟫)
    (room : ‖w‖^2 + 1 ≤ (p.R/p.γ)^2) {h : ℝ} (hh : h = η*p.R^2)
    (z : ℕ → EuclideanSpace ℝ K) (hz : z 0 = 0)
    (hstep : ∀ t < J, z t + (∑ i, (h*(c i/(p.n:ℝ))*Real.sigmoid (-⟪z t,v i⟫)) • v i) = z (t+1))
    (hmiss : ∀ t ≤ J, ∃ i, p.ε < (c i/(p.n:ℝ))*Real.sigmoid (-⟪z t,v i⟫)) :
    ∃ I : Instance p, ∀ t ≤ J, p.ε < loss I.val ((stoppedStep I.val η)^[t] 0) := by
  have pos : 0 < ∑ i,c i := by
    obtain ⟨a,_⟩ := ha
    exact (hc a).trans_le (Finset.single_le_sum (fun i _ => Nat.zero_le (c i)) (Finset.mem_univ a))
  let n : ℕ+ := ⟨∑ i,c i,pos⟩
  let μ := (n:ℝ)/(p.n:ℝ)
  let q : Params := ⟨n,p.ε/μ,1,p.R⟩
  have card : ∑ i,c i = (q.n:ℕ) := rfl
  have hμ : 0 < μ := by unfold μ; positivity
  have hq : 0 < (q.n:ℝ) := by positivity
  let e := index c card
  obtain ⟨I,dot,rad,mgp,mg⟩ := compress (q:=q) rp c v hc card rfl e hv ha w hw room
  let D := data q c e I v
  let x := fun t => p.R⁻¹ • I (z t)
  have reweight (i) : μ * (c i/(q.n:ℝ)) = c i/(p.n:ℝ) := by
    change ((q.n:ℝ)/(p.n:ℝ)) * _ = _
    field_simp
  have sim (k : ℕ) (hk : k ≤ J) : (step D (η*μ))^[k] 0 = x k := by
    induction k with
    | zero => simp [x,hz]
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      change step (data q c e I v) (η*μ) (q.R⁻¹ • I (z k)) = q.R⁻¹ • I (z (k+1))
      rw [update c e I v dot rp (η*μ) (h*μ) (by change h*μ = η*μ*p.R^2; rw [hh]; ring)]
      simp only [mul_assoc h μ,reweight, hstep k hk]
  have misses (k : ℕ) (hk : k ≤ J) : q.ε < loss D ((step D (η*μ))^[k] 0) := by
    rw [sim k hk]
    change p.ε/μ < loss (data q c e I v) (q.R⁻¹ • I (z k))
    rw [risk c e I v dot rp,div_lt_iff₀ hμ,mul_comm _ μ,Finset.mul_sum]
    obtain ⟨i,hi⟩ := hmiss k hk
    apply lt_of_lt_of_le _ (Finset.single_le_sum (fun j _ =>
      mul_nonneg hμ.le (mul_nonneg (by positivity) (term_pos _).le)) (Finset.mem_univ i))
    rw [← mul_assoc,reweight]
    exact hi.trans_le (mul_le_mul_of_nonneg_left (weight_le_term _) (by positivity))
  apply pad (q:=q) rp gp rfl hn rfl D rad mgp mg
  intro t ht
  change q.ε < loss D ((stoppedStep D (η*μ))^[t] 0)
  rw [stopped_of_miss D (η*μ) t (fun k hk => misses k (hk.le.trans ht))]
  exact misses t ht

end LongTails.Proofs.LogisticNeighbor
