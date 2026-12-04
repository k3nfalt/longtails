import LongTails.Proofs.SeparableLogisticWindows
import LongTails.Proofs.SeparableLogisticFeasibleTimes

namespace LongTails.Proofs.SeparableLogisticMassWindows

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticCounting
open LongTails.Proofs.SeparableLogisticFeasibleTimes
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
lemma far_row (x : ι → E) (u : E) {B γ : ℝ} (hu : ‖u‖=1) (hg : 0 < γ)
    (hsep : ∀ i, γ ≤ ⟪u,x i⟫) (t : ℕ) (hp : 0 < total x B t) :
    ∃ i, γ^2*total x B t ≤ ⟪point x B t,x i⟫ := by
  have hn := SeparableLogisticMass.displacement_lower x (coeff x B t) hu (coeff_nonneg x B t) hsep
  rw [← point_eq] at hn
  have hs := pow_le_pow_left₀ (mul_nonneg hg.le hp.le) hn 2
  have hd : (∑ i,coeff x B t i*⟪point x B t,x i⟫)=‖point x B t‖^2 := by
    calc
      _ = ⟪point x B t, ∑ i,coeff x B t i • x i⟫ := by simp [inner_sum,real_inner_smul_right]
      _ = _ := by rw [← point_eq,real_inner_self_eq_norm_sq]
  by_contra! h
  have hlt : (∑ i,coeff x B t i*⟪point x B t,x i⟫) < ∑ i,coeff x B t i*(γ^2*total x B t) := by
    apply Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (coeff_nonneg x B t i))
    have hex : ∃ i,0 < coeff x B t i := by
      by_contra! hn
      exact hp.not_ge (Finset.sum_nonpos (fun i _ => hn i))
    obtain ⟨i,hi⟩ := hex
    exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (h i) hi⟩
  rw [← Finset.sum_mul,hd] at hlt
  change ‖point x B t‖^2 < total x B t*(γ^2*total x B t) at hlt
  nlinarith only [hs,hlt]

omit [Nonempty ι] in
lemma confined_limit (x : ι → E) (u : E) {B θ γ m : ℝ} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hu : ‖u‖=1) (hsep : ∀ i, γ ≤ ⟪u,x i⟫) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m) (K T : ℕ)
    (hsize : (Fintype.card ι:ℝ)*θ ≤ γ^2*m/8) (htau : 1/(B*θ) ≤ γ^2*m/4)
    (hghost : total x B T*((Fintype.card ι:ℝ)*T*θ) ≤ γ^2*m^2/4)
    (hgrowth : total x B T < (1+γ^2/2)^K*m)
    (hmass : ∀ t<T,m ≤ ∑ i,weight x B t i) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (r s : ℕ) (A : Finset ι) (hcard : A.card=r+1)
    (hend : σ (s+2*(K+1)^r) ≤ T)
    (hfeas : ∀ j,s ≤ j → j<s+2*(K+1)^r → ∀ i,0 ≤ ⟪point x B (σ j),x i⟫)
    (hconf : ∀ t,σ s ≤ t → t<σ (s+2*(K+1)^r) → touch x B θ t ⊆ A) : False := by
  induction r generalizing s A with
  | zero =>
    simp only [pow_zero,mul_one,zero_add] at hend hconf hfeas hcard
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hcard
    have hs' : σ s+1 < σ (s+2) :=
      lt_of_le_of_lt (Nat.succ_le_of_lt (hσ (by omega : s<s+1))) (hσ (by omega : s+1<s+2))
    exact no_singleton x u i (σ s) hx hu (hsep _) hg hg' hm hB hθ hsize htau (hfeas s le_rfl (by omega) _)
      (hmass _ (by omega)) (hmass _ (by omega)) ⟨hconf _ le_rfl (by omega),hconf _ (by omega) hs'⟩
  | succ r ih =>
    let l := 2*(K+1)^r
    let f := fun j : ℕ => s+j*l
    let P := fun j => total x B (σ (f j))-total x B (σ s)
    have hl : 0 < l := by dsimp only [l]; positivity
    have hf : StrictMono f := fun i j h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hl) _
    have hzero : f 0=s := by simp [f]
    have he : f (K+1)=s+2*(K+1)^(r+1) := by dsimp only [f,l]; ring
    have hterminal : σ (f (K+1)) ≤ T := he ▸ hend
    have hst : σ s < σ (f 1) := hσ (hzero ▸ hf (by decide : 0<1))
    have hmP : Monotone P := fun i j hij => sub_le_sub_right (total_mono x B (hσ.monotone (hf.monotone hij))) _
    have hp : m ≤ P 1 := by
      dsimp only [P]
      have hacc := total_mono x B (Nat.succ_le_of_lt hst)
      rw [total_succ] at hacc
      have hT₁ := (hσ.monotone (hf.monotone (show 1 ≤ K+1 by omega))).trans hterminal
      linarith only [hmass _ (hst.trans_le hT₁),hacc]
    have hlast : P (K+1) < (1+γ^2/2)^K*m := by
      dsimp only [P]
      have hs₀ : 0 ≤ total x B (σ s) := Finset.sum_nonneg fun i _ => coeff_nonneg _ _ _ i
      linarith only [total_mono x B hterminal,hgrowth,hs₀]
    obtain ⟨k,hk,hcut⟩ := small_block (by positivity) hmP hp hlast
    let a := f (k+1)
    let b := f (k+2)
    have hab : a+l=b := by dsimp only [a,b,f]; ring
    have hs' : s ≤ a := by dsimp only [a,f]; omega
    have hs'' : a < b := hf (by omega)
    have hbe : b ≤ f (K+1) := hf.monotone (by omega)
    have hT' := (hσ.monotone hbe).trans hterminal
    have hskip : ∃ i ∈ A,∀ t,σ a ≤ t → t<σ b → i ∉ touch x B θ t := by
      by_contra! cov
      have hv := full_block x u hx hu hsep hg hB hθ A (hσ.monotone hs')
        (hσ.monotone hs''.le) hT' (hfeas s le_rfl (Nat.lt_add_of_pos_right (by positivity)))
        (fun t hst' hv => hconf t hst' (hv.trans_le (hσ.monotone (he ▸ hbe)))) cov
      have hm' := hp.trans (hmP (by omega : 1 ≤ k+2))
      apply (not_lt_of_ge (fraction_of_mass hm hm' htau hghost hv))
      change (total x B (σ b)-total x B (σ s))-(total x B (σ a)-total x B (σ s)) < _ at hcut
      linarith only [hcut]
    obtain ⟨i,hi,hskip'⟩ := hskip
    apply ih a (A.erase i) (by rw [Finset.card_erase_of_mem hi,hcard]; omega)
    · change σ (a+l) ≤ T; rwa [hab]
    · intro j h₁ h₂
      change j < a+l at h₂
      exact hfeas j (hs'.trans h₁) (h₂.trans_le (hab.symm ▸ (he ▸ hbe)))
    · intro t h₁ h₂ j hj
      change t < σ (a+l) at h₂; rw [hab] at h₂
      exact Finset.mem_erase.mpr ⟨fun hj' => hskip' t h₁ h₂ (hj' ▸ hj),
        hconf t ((hσ.monotone hs').trans h₁) (h₂.trans_le (hσ.monotone (he ▸ hbe))) hj⟩

lemma outer_block {P : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ 1+a) (J : ℕ)
    (h : P J < (1+a)^J*P 0) : ∃ j < J,P (j+1)-P j < a*P j := by
  by_contra! hn
  have grow (j : ℕ) (hj : j ≤ J) : (1+a)^j*P 0 ≤ P j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hi := mul_le_mul_of_nonneg_left (ih (by omega)) ha
      have hs := hn j (by omega)
      rw [pow_succ]
      linarith only [hi,hs]
  exact h.not_ge (grow J le_rfl)

omit [Nonempty ι] in
lemma horizon (x : ι → E) (u : E) {B θ γ m U : ℝ} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hu : ‖u‖=1) (hsep : ∀ i, γ ≤ ⟪u,x i⟫) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m) (K J T : ℕ) (hn : 2 ≤ Fintype.card ι)
    (hsize : (Fintype.card ι:ℝ)*θ ≤ γ^2*m/8) (htau : 1/(B*θ) ≤ γ^2*m/4)
    (hghost : total x B T*((Fintype.card ι:ℝ)*T*θ) ≤ γ^2*m^2/4)
    (hgrowth : U < (1+γ^2/2)^K*m) (hU : total x B T ≤ U)
    (hJ : U < (1+γ^2/2)^J*max ((Fintype.card ι:ℝ)/2) (U*m))
    (hmass : ∀ t<T,m ≤ ∑ i,weight x B t i)
    (hT : T = ⌈2*U⌉₊+(⌈U⌉₊+1+J*(2*(K+1)^(Fintype.card ι-2)))+1) : False := by
  let d := ⌈U⌉₊+1
  let l := 2*(K+1)^(Fintype.card ι-2)
  let f := fun j : ℕ => d+j*l
  have hl : 0 < l := by dsimp [l]; positivity
  have hf : StrictMono f := fun i j h => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h hl) _
  have hzero : f 0=d := by simp [f]
  have htime : 2*total x B T+(f J : ℝ)<T := by
    change T = ⌈2*U⌉₊+f J+1 at hT
    have hcast : (T:ℝ) = (⌈2*U⌉₊:ℕ)+(f J:ℝ)+1 := by exact_mod_cast hT
    linarith only [hcast,hU,Nat.le_ceil (2*U)]
  obtain ⟨σ,hσ,hσT,hgood⟩ := selected x hB.le T (f J) htime
  let P := fun j => total x B (σ (f j))
  have hsT : σ d ≤ T := ((hσ.monotone (hzero ▸ hf.monotone (Nat.zero_le J))).trans hσT)
  have hd : 1 ≤ σ d := (show 1 ≤ d by dsimp [d]; omega).trans (hσ.id_le d)
  have h₁ : (Fintype.card ι:ℝ)/2 ≤ total x B (σ d) := by
    have h := total_mono x B hd
    rw [show 1=0+1 by decide,total_succ] at h
    simpa [point,total,coeff,weight,div_eq_mul_inv] using h
  have h₂ : U*m ≤ total x B (σ d) := by
    have h₃ : U ≤ (σ d:ℝ) := le_trans (Nat.le_ceil U) (by exact_mod_cast
      (show ⌈U⌉₊ ≤ σ d from (Nat.le_succ _).trans (hσ.id_le d)))
    exact (mul_le_mul_of_nonneg_right h₃ hm.le).trans
      (total_duration x B m (σ d) (fun t ht => hmass t (ht.trans_le hsT)))
  have hstart : max ((Fintype.card ι:ℝ)/2) (U*m) ≤ P 0 := by
    dsimp only [P]; rw [hzero]; exact max_le h₁ h₂
  have hlast : P J ≤ U := (total_mono x B hσT).trans hU
  have hpow : 0 ≤ (1+γ^2/2)^J := by positivity
  obtain ⟨j,hj,hcut⟩ := outer_block (show 0 ≤ 1+γ^2/2 by positivity) J
    (hlast.trans_lt (hJ.trans_le (mul_le_mul_of_nonneg_left hstart hpow)))
  let a := f j
  have hab : a+l=f (j+1) := by dsimp [a,f]; ring
  have hend : a+l ≤ f J := hab ▸ hf.monotone (Nat.succ_le_of_lt hj)
  have hs' : σ d ≤ σ a := hσ.monotone (hzero ▸ hf.monotone (Nat.zero_le j))
  have ht' : m ≤ P j := by
    have hmfirst := total_duration x B m (σ d) (fun t ht => hmass t (ht.trans_le hsT))
    have hreal : (1:ℝ) ≤ σ d := by exact_mod_cast hd
    exact (show m ≤ (σ d:ℝ)*m by simpa using mul_le_mul_of_nonneg_right hreal hm.le).trans
      (hmfirst.trans (total_mono x B hs'))
  obtain ⟨i,hi⟩ := far_row x u hu hg hsep (σ a) (hm.trans_le ht')
  have hfar : 1/(B*θ) ≤ γ^2/2*P j := by
    nlinarith only [htau,mul_le_mul_of_nonneg_left ht' (sq_nonneg γ),mul_nonneg (sq_nonneg γ) hm.le]
  apply confined_limit x u hx hu hsep hg hg' hB hθ hm K T hsize htau hghost
    (hU.trans_lt hgrowth) hmass σ hσ (Fintype.card ι-2) a (Finset.univ.erase i)
  · rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]; omega
  · exact (hσ.monotone hend).trans hσT
  · intro j' _ hj'; exact hgood j' (hj'.le.trans hend)
  · intro t hst ht k hk
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    rintro rfl
    change t < σ (a+l) at ht
    rw [hab] at ht
    have htouched := margin_touched x hB hθ t k (Finset.mem_filter.mp hk).2
    have hmv := (abs_le.mp (margin_move x B hx hst k)).1
    have htime' := total_mono x B ht.le
    change γ^2*P j ≤ _ at hi
    change _ ≤ P (j+1) at htime'
    change -(total x B t - P j) ≤ _ at hmv
    linarith only [hi,hcut,hfar,htouched,hmv,htime']

end LongTails.Proofs.SeparableLogisticMassWindows
