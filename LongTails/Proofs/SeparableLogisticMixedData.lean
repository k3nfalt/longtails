import LongTails.Proofs.SeparableLogisticMixedRows
import LongTails.Proofs.SeparableLogisticReplication

namespace LongTails.Proofs.SeparableLogisticMixedData

open SeparableLogisticMixedEpoch SeparableLogisticMixedRows SeparableLogisticInstances
open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

noncomputable def centre (f : Frame) : Space := ∑ i,bary f i • row f i

lemma centre_score (f : Frame) (ha : f.a<1) (hm : 0≤f.m) (hs : 0<f.s) (i : Fin 3) :
    ⟪centre f,row f i⟫=1 := by
  simp only [centre,sum_inner,real_inner_smul_left,row_gram f hm hs.le]
  exact (bary_scores f ha hs).1 i

lemma centre_norm (f : Frame) (ha : f.a<1) (hm : 0≤f.m) (hs : 0<f.s) :
    ‖centre f‖^2 = 2/(1-f.a)+(1+f.b+f.k*(1+f.a))^2/f.s := by
  rw [← real_inner_self_eq_norm_sq,show ⟪centre f,centre f⟫=⟪centre f,∑ i,bary f i • row f i⟫ from rfl,
    inner_sum]
  simp only [real_inner_smul_right,centre_score f ha hm hs,mul_one]
  exact (bary_scores f ha hs).2

noncomputable def ind {p : Params} (hn : (p.n:ℕ)=3) : Fin 3 ≃ Fin p.n := finCongr hn.symm

noncomputable def embed {p : Params} (hn : (p.n:ℕ)=3) : Space →ₗᵢ[ℝ] Point p :=
  SeparableLogisticReplication.embed (p:=⟨3,0,0,0⟩) (ind hn).toEmbedding

noncomputable def observations {p : Params} (hn : (p.n:ℕ)=3) (f : Frame) : Data p :=
  ⟨fun i => p.R • embed hn (row f ((ind hn).symm i)),fun _ => true⟩

lemma signed_data {p : Params} (hn : (p.n:ℕ)=3) (f : Frame) (i : Fin p.n) :
    signed (observations hn f) i=p.R • embed hn (row f ((ind hn).symm i)) := rfl

lemma exact_data {p : Params} (hn : (p.n:ℕ)=3) (f : Frame)
    (ha : f.a∈Set.Ico (0:ℝ) 1) (hb : 0≤f.b) (hk : 0≤f.k) (hm : 0≤f.m) (hs : 0<f.s)
    (hz : f.z≤1) {g : ℝ} (hg : 0<g) (hR : 0<p.R) (matchγ : p.R*g=p.γ)
    (distance : (2/(1-f.a)+(1+f.b+f.k*(1+f.a))^2/f.s)*g^2=1) :
    margin (observations hn f)=p.γ ∧ radius (observations hn f)=p.R := by
  let u := g • embed hn (centre f)
  have un : ‖u‖=1 := by
    rw [show ‖u‖=g*‖centre f‖ by dsimp only [u];rw [norm_smul,Real.norm_eq_abs,abs_of_pos hg,LinearIsometry.norm_map]]
    have eq := centre_norm f ha.2 hm hs
    have nz : 0≤g*‖centre f‖ := mul_nonneg hg.le (norm_nonneg _)
    nlinarith only [nz,congrArg (fun t : ℝ => t*g^2) eq,distance]
  have norms (i : Fin 3) : ‖row f i‖^2=gram f i i := by
    rw [← real_inner_self_eq_norm_sq,row_gram f hm hs.le]
  have small (i : Fin 3) : ‖row f i‖≤1 := by
    have z := norms i
    have gi : gram f i i ≤ 1 := by fin_cases i <;> first | exact hz | decide +revert | exact le_rfl
    nlinarith only [z,gi,sq_nonneg (‖row f i‖-1)]
  constructor
  · rw [←matchγ]
    apply margin_of_barycenter (observations hn f) u (ind hn) (fun i => g^2*bary f i)
      (mul_nonneg hR.le hg.le) un
    · intro i
      rw [signed_data,real_inner_smul_right]
      dsimp only [u]
      rw [real_inner_smul_left,LinearIsometry.inner_map_map,centre_score f ha.2 hm hs,mul_one]
    · intro i;exact mul_nonneg (sq_nonneg g) (bary_pos f ha hb hk hs i)
    · rw [←Finset.mul_sum,(bary_scores f ha.2 hs).2,mul_comm];exact distance
    · simp only [signed_data,Equiv.symm_apply_apply,u,smul_smul]
      have B (i : Fin 3) : (g^2*bary f i*p.R) • embed hn (row f i)=
          (p.R*g^2) • embed hn (bary f i • row f i) := by rw [map_smul,smul_smul];congr 1;ring
      simp only [B,← Finset.smul_sum,← map_sum,centre]
      congr 1;ring
  · refine radius_of_witness _ ?_ ((ind hn) 0) ?_
    · intro i
      change ‖p.R • embed hn (row f ((ind hn).symm i))‖≤p.R
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,LinearIsometry.norm_map]
      exact mul_le_of_le_one_right hR.le (small _)
    · change p.R ≤ ‖p.R • embed hn (row f ((ind hn).symm ((ind hn) 0)))‖
      have n₀ := norms 0
      change ‖row f 0‖^2=1 at n₀
      have eq : ‖row f 0‖=1 := by nlinarith only [n₀,norm_nonneg (row f 0)]
      rw [Equiv.symm_apply_apply,norm_smul,Real.norm_eq_abs,abs_of_pos hR,LinearIsometry.norm_map,eq,mul_one]

end LongTails.Proofs.SeparableLogisticMixedData
