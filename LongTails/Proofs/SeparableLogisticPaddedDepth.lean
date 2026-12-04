import LongTails.Proofs.SeparableLogisticPaddedBounds
import LongTails.Proofs.SeparableLogisticRepeatedExecution
import LongTails.Proofs.SeparableLogisticAngles

namespace LongTails.Proofs.SeparableLogisticPaddedDepth

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticPaddedBounds

noncomputable def depth (r : ℕ) (C ε : ℝ) : ℕ :=
  if 24*(r:ℝ)^2 ≤ C then
    let m := max 1 ⌊Real.log (1/(2*((r:ℝ)+1)*ε))/(400*r*Real.log (4194304*r*C))⌋₊
    (m-1)^(r-1)
  else 0

noncomputable def count (p : Params) : ℕ :=
  let c := (p.R/p.γ)^2
  (Finset.range ((p.n:ℕ)-2)).sup fun i =>
    let r := i+2
    let full := (p.n:ℕ)=(r+1)*⌊(p.n:ℝ)/((r:ℝ)+1)⌋₊
    depth r (if full then c else c-1) (if full then p.ε else 2*p.ε)

lemma formula {p : Params} {r : ℕ} {C : ℝ} (hr : 2 ≤ r) (hd : (p.n:ℕ)=r+1)
    (hR : 0 < p.R) (hγ : 0 < p.γ) (hc : (p.R/p.γ)^2=C) :
    SeparableLogisticFiniteBudget.count p=depth r C p.ε := by
  let g := p.γ/p.R
  have hg : 0<g := div_pos hγ hR
  have hinv : C=1/g^2 := by rw [← hc]; dsimp only [g]; field_simp
  have hCr : C*g^2=1 := by rw [hinv]; field_simp
  unfold SeparableLogisticFiniteBudget.count depth
  simp only [hd,Nat.add_sub_cancel_right,Nat.cast_add,Nat.cast_one,hr,true_and]
  change (if g ≤ 1/8 ∧ 24*((r:ℝ)*g)^2 ≤ 1 then _ else _) = _
  have heq : (24*((r:ℝ)*g)^2 ≤ 1) ↔ 24*(r:ℝ)^2 ≤ C := by
    conv_rhs => rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos hg),hCr]
    ring_nf
  by_cases hw : 24*(r:ℝ)^2 ≤ C
  · have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
    have hsmall : g ≤ 1/8 := by
      have hnew := heq.mpr hw
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hr' 2
      nlinarith only [hnew,mul_le_mul_of_nonneg_right hh (sq_nonneg g),hg]
    rw [ite_eq_left ⟨hsmall,heq.mpr hw⟩,ite_eq_left hw]
    simp only [show ∀ m : ℕ,max 1 m-1=m-1 from fun _ => by omega]
    have ht : 4194304*(r:ℝ)/g^2=4194304*r*C := by rw [hinv]; ring
    change (⌊Real.log (1/(2*((r:ℝ)+1)*p.ε))/(400*r*Real.log (4194304*r/g^2))⌋₊-1)^(r-1)=_
    rw [ht]
  · rw [ite_eq_right (fun h => hw (heq.mp h.2)),ite_eq_right hw]

lemma hard {p : Params} (P : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ)
    (hε : 0 < p.ε) (he : p.ε < Real.log 2) (η : ℝ) (hη : 0<η) (j : ℕ) (hj : j ≤ count p) :
    ∃ I : Instance p,p.ε < loss I.val ((stoppedStep I.val η)^[j] 0) := by
  by_cases hz : j=0
  · exact ⟨P,by simpa only [hz,Function.iterate_zero_apply,loss_zero] using he⟩
  obtain ⟨i,hi,hb⟩ := (Finset.le_sup_iff (show ⊥<j from Nat.pos_of_ne_zero hz)).mp hj
  have hi' := Finset.mem_range.mp hi
  let r := i+2
  have hr : 2 ≤ r := by dsimp only [r]; omega
  have hn : r < (p.n:ℕ) := by dsimp only [r]; omega
  let full := (p.n:ℕ)=(r+1)*⌊(p.n:ℝ)/((r:ℝ)+1)⌋₊
  change j ≤ depth r (if full then _ else _) (if full then _ else _) at hb
  by_cases hf : full
  · simp only [ite_eq_left hf] at hb
    have hn' : r+1 ∣ (p.n:ℕ) := ⟨_,hf⟩
    let q : Params := {p with n := ⟨r+1,by omega⟩}
    obtain ⟨m,hm⟩ := hn'
    have hm' : 0<m := by
      by_contra! h
      simp [show m=0 by omega] at hm
    let e : Fin q.n × Fin m ≃ Fin p.n := Fintype.equivOfCardEq (by
      simp only [Fintype.card_prod,Fintype.card_fin]; exact hm.symm)
    have hγR : p.γ ≤ p.R := by
      let i : Fin p.n := 0
      have hnorm := (SeparableLogisticComparator.norm_signed_le P.val i).trans_eq P.property.2
      have hpair := (SeparableLogisticAngles.pair_margin P i i).trans (norm_add_le _ _)
      linarith only [hnorm,hpair]
    obtain ⟨Q⟩ := inhabited q (by change 2≤r+1; omega) hγ hγR
    have hcount : j ≤ SeparableLogisticFiniteBudget.count q := by
      rwa [formula hr (by rfl : (q.n:ℕ)=r+1) hR hγ rfl]
    obtain ⟨D,hD⟩ := SeparableLogisticFiniteBudget.hard_at Q hγ hε he η hη j hcount
    obtain ⟨I,hI⟩ := SeparableLogisticRepeatedExecution.repeat_instance (p:=q) e hm' hγ rfl rfl rfl D η
    exact ⟨I,hD.trans_eq (hI j).symm⟩
  · simp only [ite_eq_right hf] at hb
    let d : ℕ+ := ⟨r+1,by omega⟩
    let C := (p.R/p.γ)^2-1
    change j ≤ depth r C (2*p.ε) at hb
    have hw : 24*(r:ℝ)^2 ≤ C := by
      by_contra! h
      rw [depth,ite_eq_right h.not_ge] at hb; omega
    have hr' : 2 ≤ (r:ℝ) := by exact_mod_cast hr
    have hC : 96 ≤ C := by nlinarith only [hw,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hr' 2]
    have hg : p.γ/p.R ≤ 1/2 := by
      have hrat : 0 < p.R/p.γ := div_pos hR hγ
      have hbig : 2 ≤ p.R/p.γ := by
        change 96 ≤ (p.R/p.γ)^2-1 at hC
        by_contra! hn; nlinarith only [hC,mul_nonneg (sub_nonneg.mpr hn.le) (by linarith : 0 ≤ 2+p.R/p.γ)]
      rw [div_le_iff₀ hR]; nlinarith only [(le_div_iff₀ hγ).mp hbig]
    have he' : 2*p.ε < Real.log 2 := by
      by_contra! hbad
      have hln : Real.log (1/(2*((r:ℝ)+1)*(2*p.ε))) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by positivity)]
        nlinarith only [hbad,Real.log_two_gt_d9,mul_le_mul_of_nonneg_right hr' hε.le]
      have hden : 0 ≤ 400*(r:ℝ)*Real.log (4194304*r*C) := by
        apply mul_nonneg (by positivity) (Real.log_nonneg ?_)
        nlinarith only [mul_le_mul_of_nonneg_right hr' (by linarith only [hC] : 0 ≤ C),hC]
      simp only [depth,ite_eq_left hw,Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg hln hden),
        show max 1 (0:ℕ)=1 by decide,Nat.sub_self,zero_pow (by omega : r-1 ≠ 0)] at hb
      omega
    have hne : r+1 ≠ (p.n:ℕ) := by
      intro h
      apply hf
      have heq : (p.n:ℝ)=(r:ℝ)+1 := by exact_mod_cast h.symm
      dsimp only [full]; rw [heq,div_self (by positivity),Nat.floor_one,mul_one,h]
    apply realize d (by change 2≤r+1; omega) (by change r+1<_; omega) hR hγ hg hε η hη j
    intro I α hα
    obtain ⟨hγq,hc⟩ := profile d hR hγ hg
    apply SeparableLogisticFiniteBudget.hard_at I hγq (mul_pos (by norm_num) hε) he' α hα j
    rwa [formula hr (show ((active p d).n:ℕ)=r+1 from rfl) hR hγq hc]

end LongTails.Proofs.SeparableLogisticPaddedDepth
