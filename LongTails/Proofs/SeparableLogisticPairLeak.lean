import LongTails.Proofs.SeparableLogisticThermalStretch

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPairLeak

open SeparableLogisticTrajectory SeparableLogisticTripleScores SeparableLogisticTriplePair

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
variable {x : ι→E} {g : ℝ}

noncomputable def gap (z : Rows x g) (i j : ι) := 1+⟪z.e i,z.e j⟫

noncomputable def both (z : Rows x g) (i j : ι) (B : ℝ) (s : ℕ) := z.score B s i+z.score B s j

noncomputable def leak (z : Rows x g) (i j : ι) (B : ℝ) (s t : ℕ) :=
  ∑ k ∈ (Finset.univ.erase i).erase j, mass z B s t k

noncomputable def drift (z : Rows x g) (i j : ι) (B : ℝ) (s t : ℕ) :=
  ∑ k ∈ (Finset.univ.erase i).erase j, mass z B s t k*(⟪z.e k,z.e i⟫+⟪z.e k,z.e j⟫)

lemma split (i j : ι) (ij : i≠j) (f : ι→ℝ) :
    ∑ k,f k = f i+f j+∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) f (Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ j⟩)]
  ring

omit [DecidableEq ι] in
lemma mass_nonneg (z : Rows x g) (hg : 0≤g) (B : ℝ) {s t : ℕ} (st : s≤t) (k : ι) :
    0≤mass z B s t k :=
  mul_nonneg (sub_nonneg.mpr (coeff_mono x B k st)) (hg.trans (z.len k).1)

lemma motion (z : Rows x g) (i j : ι) (ij : i≠j) (B : ℝ) (s t : ℕ) :
    both z i j B t = both z i j B s+gap z i j*(z.used B t-z.used B s-leak z i j B s t)+
      drift z i j B s t := by
  have h₀ := score_change z B s t i
  have h₁ := score_change z B s t j
  have full := total_mass z B s t
  rw [split i j ij] at h₀ h₁ full
  simp only [real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at h₀ h₁
  rw [← real_inner_comm (z.e j) (z.e i)] at h₀
  dsimp only [both,gap,leak,drift]
  rw [← full,Finset.sum_congr rfl fun k _ => mul_add (mass z B s t k) ⟪z.e k,z.e i⟫ ⟪z.e k,z.e j⟫,
    Finset.sum_add_distrib]
  linarith only [h₀,h₁]

lemma growth (z : Rows x g) (i j : ι) (ij : i≠j) (B μ τ₀ τ₁ : ℝ) (s t : ℕ) (hg : 0≤g)
    (mp : 0≤μ) (dp : 0≤gap z i j)
    (h₀ : ∃ a,s≤a ∧ a≤t ∧ z.score B a i≤τ₀) (h₁ : ∃ a,s≤a ∧ a≤t ∧ z.score B a j≤τ₁)
    (paid : μ≤z.used B t-z.used B s) (small : 64*leak z i j B s t≤gap z i j*μ) :
    (1+gap z i j/4)*(both z i j B s-(τ₀+τ₁)+μ)≤both z i j B t-(τ₀+τ₁)+μ ∧
      both z i j B t-both z i j B s≤2*gap z i j*(z.used B t-z.used B s) := by
  have st : s≤t := by obtain ⟨a,p,q,_⟩ := h₀;exact p.trans q
  have cap := (abs_le.mp (corr z i j)).2
  have F0 : 0≤leak z i j B s t := Finset.sum_nonneg fun k _ => mass_nonneg z hg B st k
  have lo : -2*leak z i j B s t≤drift z i j B s t := by
    dsimp only [leak,drift];rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have a := (abs_le.mp (corr z k i)).1
    have b := (abs_le.mp (corr z k j)).1
    nlinarith only [a,b,mass_nonneg z hg B st k]
  have hi : drift z i j B s t≤2*leak z i j B s t := by
    dsimp only [leak,drift];rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have a := (abs_le.mp (corr z k i)).2
    have b := (abs_le.mp (corr z k j)).2
    nlinarith only [a,b,mass_nonneg z hg B st k]
  obtain ⟨r,rb,hr⟩ : ∃ r : ℝ,(-2≤r ∧ r≤2) ∧ drift z i j B s t=r*leak z i j B s t := by
    rcases F0.eq_or_lt with zero|pos
    · exact ⟨0,⟨by norm_num,by norm_num⟩,by rw [← zero] at lo hi ⊢;linarith only [lo,hi]⟩
    · exact ⟨drift z i j B s t/leak z i j B s t,
        ⟨by rw [le_div_iff₀ pos];exact lo,by rw [div_le_iff₀ pos];exact hi⟩,
        (div_mul_cancel₀ _ pos.ne').symm⟩
  apply SeparableLogisticThermalStretch.block dp (by dsimp only [gap];linarith only [cap]) mp small F0 rb paid
  · dsimp only [both]
    linarith only [z.touched_by hg B i h₀,z.touched_by hg B j h₁]
  · rw [motion z i j ij,hr]

omit [DecidableEq ι] in
lemma clock (z : Rows x g) (hg : 0≤g) (B : ℝ) {s t : ℕ} (st : s≤t) :
    z.used B t-z.used B s≤z.potential B t-z.potential B s := by
  have e : z.potential B t-z.potential B s = ∑ k,mass z B s t k*∑ i,z.w i*⟪z.e i,z.e k⟫ := by
    dsimp only [Rows.potential]
    rw [← Finset.sum_sub_distrib]
    simp only [← mul_sub,score_change z B s t,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm];ring
  rw [e,← total_mass z B s t]
  exact Finset.sum_le_sum fun k _ =>
    le_mul_of_one_le_right (mass_nonneg z hg B st k) (z.support k)

lemma weights (z : Rows x g) (i j : ι) (ij : i≠j)
    (obtuse : ∀ k ∈ (Finset.univ.erase i).erase j,⟪z.e k,z.e i⟫≤0) :
    1≤z.w i-(1-gap z i j)*z.w j := by
  have h := z.support i
  rw [split i j ij] at h
  simp only [real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at h
  have rest : ∑ k ∈ (Finset.univ.erase i).erase j,z.w k*⟪z.e k,z.e i⟫≤0 :=
    Finset.sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (z.wn k) (obtuse k hk)
  dsimp only [gap]
  rw [real_inner_comm] at h
  linarith only [h,rest]

noncomputable def stored (z : Rows x g) (i j : ι) (B : ℝ) (s : ℕ) :=
  z.w i*z.score B s i+z.w j*z.score B s j

lemma stored_motion (z : Rows x g) (i j : ι) (ij : i≠j) (B : ℝ) (s t : ℕ) :
    stored z i j B t-stored z i j B s =
      mass z B s t i*(z.w i-(1-gap z i j)*z.w j)+mass z B s t j*(z.w j-(1-gap z i j)*z.w i)+
        ∑ k ∈ (Finset.univ.erase i).erase j,
          mass z B s t k*(z.w i*⟪z.e k,z.e i⟫+z.w j*⟪z.e k,z.e j⟫) := by
  have h₀ := score_change z B s t i
  have h₁ := score_change z B s t j
  rw [split i j ij] at h₀ h₁
  simp only [real_inner_self_eq_norm_sq,z.unit,one_pow,mul_one] at h₀ h₁
  rw [← real_inner_comm (z.e j) (z.e i)] at h₀
  dsimp only [stored,gap]
  have e : ∑ k ∈ (Finset.univ.erase i).erase j,
      mass z B s t k*(z.w i*⟪z.e k,z.e i⟫+z.w j*⟪z.e k,z.e j⟫) =
      z.w i*∑ k ∈ (Finset.univ.erase i).erase j,mass z B s t k*⟪z.e k,z.e i⟫+
      z.w j*∑ k ∈ (Finset.univ.erase i).erase j,mass z B s t k*⟪z.e k,z.e j⟫ := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  linear_combination z.w i*h₀+z.w j*h₁

lemma stored_rate (z : Rows x g) (i j : ι) (ij : i≠j) (hg : 0≤g) (B : ℝ) {s t : ℕ} (st : s≤t)
    (obtuse : ∀ k ∈ (Finset.univ.erase i).erase j,⟪z.e k,z.e i⟫≤0 ∧ ⟪z.e k,z.e j⟫≤0) :
    stored z i j B t-stored z i j B s≤
      gap z i j*(z.w i+z.w j)*(mass z B s t i+mass z B s t j) := by
  have a := weights z i j ij fun k hk => (obtuse k hk).1
  have b := weights z j i ij.symm fun k hk => by
    rw [Finset.erase_right_comm] at hk;exact (obtuse k hk).2
  have sym : gap z j i=gap z i j := by dsimp only [gap];rw [real_inner_comm]
  rw [sym] at b
  have mi := mass_nonneg z hg B st i
  have mj := mass_nonneg z hg B st j
  have rest : ∑ k ∈ (Finset.univ.erase i).erase j,
      mass z B s t k*(z.w i*⟪z.e k,z.e i⟫+z.w j*⟪z.e k,z.e j⟫)≤0 :=
    Finset.sum_nonpos fun k hk => mul_nonpos_of_nonneg_of_nonpos (mass_nonneg z hg B st k)
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (z.wn i) (obtuse k hk).1)
        (mul_nonpos_of_nonneg_of_nonpos (z.wn j) (obtuse k hk).2))
  rw [stored_motion z i j ij]
  nlinarith only [rest,mul_nonneg mi (by linarith only [b] : 0≤z.w j-(1-gap z i j)*z.w i-1),
    mul_nonneg mj (by linarith only [a] : 0≤z.w i-(1-gap z i j)*z.w j-1),mi,mj]

lemma potential_split (z : Rows x g) (i j : ι) (ij : i≠j) (B : ℝ) (s : ℕ) :
    z.potential B s = stored z i j B s+∑ k ∈ (Finset.univ.erase i).erase j,z.w k*z.score B s k := by
  dsimp only [Rows.potential,stored]
  rw [split i j ij]

lemma rise (z : Rows x g) (i j : ι) (ij : i≠j) (hg : 0≤g) (B τ σ : ℝ) {s m t : ℕ}
    (sm : s≤m) (mt : m≤t)
    (obtuse : ∀ k ∈ (Finset.univ.erase i).erase j,⟪z.e k,z.e i⟫≤0 ∧ ⟪z.e k,z.e j⟫≤0)
    (before : ∀ k ∈ (Finset.univ.erase i).erase j,-σ≤z.score B s k)
    (after : ∀ k ∈ (Finset.univ.erase i).erase j,z.score B t k≤τ) :
    stored z i j B t-stored z i j B m≤gap z i j*(z.w i+z.w j)*
      (stored z i j B t-stored z i j B s+
        (τ+σ)*∑ k ∈ (Finset.univ.erase i).erase j,z.w k) := by
  have st := sm.trans mt
  have rate := stored_rate z i j ij hg B mt obtuse
  have c := clock z hg B st
  rw [potential_split z i j ij,potential_split z i j ij] at c
  have a := weights z i j ij fun k hk => (obtuse k hk).1
  have b := weights z j i ij.symm fun k hk => by
    rw [Finset.erase_right_comm] at hk;exact (obtuse k hk).2
  have sym : gap z j i=gap z i j := by dsimp only [gap];rw [real_inner_comm]
  rw [sym] at b
  have Ω : 0≤gap z i j*(z.w i+z.w j) := by nlinarith only [a,b,z.wn i,z.wn j]
  have tail : ∑ k ∈ (Finset.univ.erase i).erase j,z.w k*z.score B t k-
      ∑ k ∈ (Finset.univ.erase i).erase j,z.w k*z.score B s k≤
      (τ+σ)*∑ k ∈ (Finset.univ.erase i).erase j,z.w k := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    nlinarith only [z.wn k,before k hk,after k hk]
  have pair : mass z B m t i+mass z B m t j≤z.used B t-z.used B s := by
    have full := total_mass z B m t
    rw [split i j ij] at full
    have rest : 0≤∑ k ∈ (Finset.univ.erase i).erase j,mass z B m t k :=
      Finset.sum_nonneg fun k _ => mass_nonneg z hg B mt k
    linarith only [full,rest,z.used_mono hg B sm]
  exact rate.trans (mul_le_mul_of_nonneg_left (by linarith only [pair,c,tail]) Ω)

lemma push (z : Rows x g) (i j : ι) (ij : i≠j) (hg : 0≤g) (B τ σ W : ℝ) {s m t : ℕ}
    (sm : s≤m) (mt : m≤t) (pos : 0<W) (Wi : z.w i≤W) (Wj : z.w j≤W)
    (hi : ∃ a,m≤a ∧ a≤t ∧ z.score B a i≤τ) (hj : ∃ a,m≤a ∧ a≤t ∧ z.score B a j≤τ)
    (pi : 0≤z.score B m i) (pj : 0≤z.score B m j)
    (before : ∀ k ∈ (Finset.univ.erase i).erase j,-σ≤z.score B s k)
    (after : ∀ k ∈ (Finset.univ.erase i).erase j,z.score B t k≤τ) :
    stored z i j B s+stored z i j B m/(2*W)≤stored z i j B t+τ+
      (τ+σ)*∑ k ∈ (Finset.univ.erase i).erase j,z.w k := by
  have st := sm.trans mt
  have W0 : 0≤W := pos.le
  have c := clock z hg B st
  rw [potential_split z i j ij,potential_split z i j ij] at c
  have tail : ∑ k ∈ (Finset.univ.erase i).erase j,z.w k*z.score B t k-
      ∑ k ∈ (Finset.univ.erase i).erase j,z.w k*z.score B s k≤
      (τ+σ)*∑ k ∈ (Finset.univ.erase i).erase j,z.w k := by
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    nlinarith only [z.wn k,before k hk,after k hk]
  have ti := z.touched_by hg B i hi
  have tj := z.touched_by hg B j hj
  have mono := z.used_mono hg B sm
  have cap : stored z i j B m≤2*W*(τ+(z.used B t-z.used B m)) := by
    dsimp only [stored]
    have a := mul_le_mul_of_nonneg_right Wi pi
    have b := mul_le_mul_of_nonneg_right Wj pj
    have a' := mul_le_mul_of_nonneg_left ti W0
    have b' := mul_le_mul_of_nonneg_left tj W0
    linarith only [a,b,a',b']
  have d : stored z i j B m/(2*W)≤τ+(z.used B t-z.used B m) := by
    rw [div_le_iff₀ (by linarith only [pos])];linarith only [cap]
  linarith only [d,c,tail,mono]

end LongTails.Proofs.SeparableLogisticPairLeak
