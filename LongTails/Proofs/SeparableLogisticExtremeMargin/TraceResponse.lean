import LongTails.Proofs.SeparableLogisticTimerDynamics

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Chain

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticColdSchedule
open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticIncidence
open scoped RealInnerProductSpace

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma occurrence (F : Model k) (x : ℕ → Node F) (s B T : ℕ) (i : Site k)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (ht : s+B+1 ≤ T)
    (hd : F.m i/4 < LongTails.Proofs.SeparableLogisticWarmTransition.drift F.env i*(B:ℝ)) :
    ∃ j < B+1,i=(x (s+(j+1))).p := by
  by_contra! hn
  have nn (u : ℕ) (hs : s < u) (hu : u < s+B+2) : ¬ fired x i u := by
    intro h
    have H := hn (u-s-1) (by omega)
    rw [show s+(u-s-1+1)=u by omega] at H
    exact H h.2
  have H := age F x hm i s (s+B+2) (by omega) (fun u h₁ h₂ => nn u h₁ h₂) B (by omega)
  have cap := amplitude_cap F (x (s+(B+1))) i
  have pos : 0 ≤ F.b^2/4096*F.w i.1 := by positivity [F.wp i.1]
  linarith

lemma observed_frame (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1)
    (z : ℝ) (hz : 0 < z) (hmin : ∀ l,z ≤ F.π l) (v : Space (Site k))
    (hr : point F (readings F v)=v) (horth : ⟪v,axis F⟫=0) :
    ∃ i : Site k,‖v‖^2 ≤ (2*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8)))*⟪v,LongTails.Proofs.SeparableLogisticActiveLift.rowVec F i⟫^2 := by
  have hzero : massMean F (readings F v)=0 := by rw [← inner_axis F hn v,horth,mul_zero]
  obtain ⟨j,_,hbest⟩ := Finset.exists_max_image (Finset.univ : Finset (Site k))
    (fun i => |readings F v i|) Finset.univ_nonempty
  have hc := centered F hn (readings F v) hz hmin (abs_nonneg (readings F v j))
    (fun i => by rw [hzero,sub_zero]; exact hbest i (Finset.mem_univ i))
  rw [hzero,zero_div,zero_smul,sub_zero,hr] at hc
  refine ⟨j,?_⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [mul_pow,Real.sq_sqrt (by positivity [F.hb]),sq_abs] at h
  exact h

lemma homogeneous_energy (F : Model k) (x : ℕ → Node F) (T : ℕ)
    (hm : ∀ t < T,Move F (x t) (x (t+1))) (y : Site k → E) (hy : ∀ i,‖y i‖=1)
    (a : ℕ → Site k → ℝ) (z : ℕ → E) (ha : ∀ t < T,∀ i,0 ≤ a t i)
    (hhot : ∀ t < T,8 ≤ a t (x (t+1)).p)
    (hcold : ∀ t < T,∀ i ≠ (x (t+1)).p,a t i ≤ envelope F x i (t+1))
    (hsum : ∀ t < T,(∑ i,envelope F x i (t+1)) ≤ 1)
    (hstep : ∀ t < T,z t=z (t+1)-∑ i,(a t i*⟪z (t+1),y i⟫) • y i) :
    (∑ t ∈ Finset.range T,(a t (x (t+1)).p*⟪z (t+1),y (x (t+1)).p⟫)^2)
      +(∑ t ∈ Finset.range T,‖z (t+1)-z t‖^2)+‖z T‖^2 ≤ 64*‖z 0‖^2 := by
  let A := fun t => (a t (x (t+1)).p*⟪z (t+1),y (x (t+1)).p⟫)^2
  let C := fun t => ∑ i,envelope F x i (t+1)*⟪z (t+1),y i⟫^2
  let V := fun t => ‖z (t+1)-z t‖^2
  have step (t : ℕ) (ht : t < T) : A t/4 ≤ ‖z t‖^2-‖z (t+1)‖^2+3*C t ∧ V t ≤ 4*A t+4*C t := by
    have H := LongTails.Proofs.SeparableLogisticSecantEnergy.single y hy (a t) (fun i => envelope F x i (t+1))
      (x (t+1)).p (z (t+1)) (z t) (0:E) (ha t ht) (hhot t ht) (fun i => envelope_pos F x i _)
      (hcold t ht) (hsum t ht) (by simpa using hstep t ht)
    simpa [A,C,V] using H
  have H₁ := Finset.sum_le_sum (s := Finset.range T) fun t ht => (step t (Finset.mem_range.mp ht)).1
  have H₂ := Finset.sum_le_sum (s := Finset.range T) fun t ht => (step t (Finset.mem_range.mp ht)).2
  simp only [← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_range_sub',← Finset.mul_sum] at H₁ H₂
  have H₃ := LongTails.Proofs.SeparableLogisticColdEnergy.charge F x y hy z (fun t => a t (x (t+1)).p)
    T T le_rfl hm hhot
  change (∑ t ∈ Finset.range T,C t) ≤ (‖z 0‖^2+(∑ t ∈ Finset.range T,A t)+∑ t ∈ Finset.range T,V t)/100 at H₃
  change (∑ t ∈ Finset.range T,A t)+(∑ t ∈ Finset.range T,V t)+‖z T‖^2 ≤ _
  linarith only [H₁,H₂,H₃,sq_nonneg ‖z T‖,sq_nonneg ‖z 0‖]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Chain

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle
open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticRankInverse

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]
noncomputable def matrix (y : ι → E) (a : ι → ℝ) : E →ₗ[ℝ] E where
  toFun v := v-∑ i,(a i*⟪v,y i⟫) • y i
  map_add' u v := by simp only [inner_add_left,mul_add,add_smul,Finset.sum_add_distrib]; abel
  map_smul' r v := by
    change r • v-(∑ i,(a i*⟪r • v,y i⟫) • y i)=r • (v-∑ i,(a i*⟪v,y i⟫) • y i)
    simp only [real_inner_smul_left,smul_sub,Finset.smul_sum,smul_smul]
    congr 1
    apply Finset.sum_congr rfl; intro i _; rw [mul_left_comm]

lemma inverse_norm (y : ι → E) (a : ι → ℝ) (i : ι) (hy : ∀ i,‖y i‖=1)
    (ha : ∀ j,0 ≤ a j) (hh : 2 ≤ a i) (hc : ∑ j ∈ Finset.univ.erase i,a j ≤ 1/2) (v : E) :
    ‖v‖ ≤ 2*‖matrix y a v‖ := by
  let tail := ∑ j ∈ Finset.univ.erase i,(a j*⟪v,y j⟫) • y j
  have eqn : rank (y i) (a i) v=matrix y a v+tail := by
    change v-(_ • _)=v-(∑ j,(a j*⟪v,y j⟫) • y j)+_
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
    change v-(_ • _)=v-(tail+_)+tail
    abel
  have H := norm_le (y i) (a i) (hy i) hh (rank (y i) (a i) v)
  rw [(cancel (y i) (a i) (hy i) (by linarith) v).1,eqn] at H
  have hr := LongTails.Proofs.SeparableLogisticPhysicalInverse.rest_bound y hy a ha i v
  change ‖tail‖ ≤ _ at hr
  linarith only [H,norm_add_le (matrix y a v) tail,hr,mul_le_mul_of_nonneg_right hc (norm_nonneg v)]

lemma inverse_exists [FiniteDimensional ℝ E] (y : ι → E) (a : ι → ℝ) (i : ι) (hy : ∀ i,‖y i‖=1)
    (ha : ∀ j,0 ≤ a j) (hh : 2 ≤ a i) (hc : ∑ j ∈ Finset.univ.erase i,a j ≤ 1/2) :
    ∃ L : E →ₗ[ℝ] E,∀ v,matrix y a (L v)=v := by
  let Q := matrix y a
  have hi : Function.Injective Q := by
    intro u v he
    have h₁ : Q (u-v)=0 := by rw [map_sub,he,sub_self]
    have H := inverse_norm y a i hy ha hh hc (u-v)
    change ‖u-v‖ ≤ 2*‖Q (u-v)‖ at H
    rw [h₁,norm_zero,mul_zero] at H
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)
  let e := LinearEquiv.ofBijective Q ⟨hi,LinearMap.surjective_of_injective hi⟩
  exact ⟨e.symm.toLinearMap,fun v => e.apply_symm_apply v⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle


namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ActualEnergy
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticColdSchedule
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain
open scoped RealInnerProductSpace

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Certified (F : Model k) (x : ℕ → Node F) (y : Site k → E)
    (a : ℕ → Site k → ℝ) (T : ℕ) : Prop where
  move : ∀ t < T,Move F (x t) (x (t+1))
  normalized : ∀ i,‖y i‖=1
  positive : ∀ t<T,∀ i,0 ≤ a t i
  hot : ∀ t<T,8 ≤ a t (x (t+1)).p
  cold : ∀ t<T,∀ i ≠ (x (t+1)).p,a t i ≤ envelope F x i (t+1)
  total : ∀ t<T,(∑ i,envelope F x i (t+1)) ≤ 1

lemma shift_envelope (F : Model k) (x : ℕ → Node F) (i : Site k) (s t : ℕ) :
    envelope F (fun j => x (s+j)) i (t+1)=envelope F x i (s+t+1) := by
  simp [envelope,← Nat.add_assoc]

omit [InnerProductSpace ℝ E] in
lemma Certified.shift {F : Model k} {x : ℕ → Node F} {y : Site k → E}
    {a : ℕ → Site k → ℝ} {T : ℕ} (h : Certified F x y a T) (s n : ℕ) (ht : s+n ≤ T) :
    Certified F (fun j => x (s+j)) y (fun j => a (s+j)) n where
  move t hT := by simpa only [Nat.add_assoc] using h.move (s+t) (by omega)
  normalized := h.normalized
  positive t hT := h.positive (s+t) (by omega)
  hot t hT := by simpa only [Nat.add_assoc] using h.hot (s+t) (by omega)
  cold t hT i hi := by
    rw [shift_envelope]
    apply h.cold (s+t) (by omega) i
    simpa only [Nat.add_assoc] using hi
  total t hT := by simpa only [shift_envelope] using h.total (s+t) (by omega)

lemma Certified.bound {F : Model k} {x : ℕ → Node F} {y : Site k → E}
    {a : ℕ → Site k → ℝ} {T : ℕ} (h : Certified F x y a T) (z : ℕ → E)
    (hz : ∀ t<T,LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle.matrix y (a t) (z (t+1))=z t) :
    (∑ t ∈ Finset.range T,((a t (x (t+1)).p*⟪z (t+1),y (x (t+1)).p⟫)^2+
      ‖z (t+1)-z t‖^2))+‖z T‖^2 ≤ 64*‖z 0‖^2 := by
  rw [Finset.sum_add_distrib]
  apply homogeneous_energy F x T h.move y h.normalized a z h.positive h.hot h.cold h.total
  intro t ht; exact (hz t ht).symm

lemma Certified.short {F : Model k} {x : ℕ → Node F} {y : Site k → E}
    {a : ℕ → Site k → ℝ} {T : ℕ} (h : Certified F x y a T) (z : ℕ → E)
    (hz : ∀ t<T,LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle.matrix y (a t) (z (t+1))=z t) :
    ‖z T‖ ≤ 8*‖z 0‖ := by
  have H := h.bound z hz
  have N : 0 ≤ ∑ t ∈ Finset.range T,((a t (x (t+1)).p*⟪z (t+1),y (x (t+1)).p⟫)^2+
      ‖z (t+1)-z t‖^2) := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 8*‖z 0‖)).mp
  linarith only [H,N]

end LongTails.Proofs.SeparableLogisticExtremeMargin.ActualEnergy

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.BurnIn
open scoped BigOperators RealInnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
lemma path_cost (v : ℕ → E) (V : ℕ → ℝ) (s B j : ℕ) (hj : j ≤ B)
    (hV : ∀ t < B, dist (v (s+t)) (v (s+t+1))^2 ≤ V (s+t)) :
    dist (v s) (v (s+j))^2 ≤ (B : ℝ)*(∑ t ∈ Finset.range B,V (s+t)) := by
  let d : ℕ → ℝ := fun t => dist (v (s+t)) (v (s+t+1))
  have ht := dist_le_range_sum_dist (fun t => v (s+t)) j
  have ht' : dist (v s) (v (s+j)) ≤ ∑ t ∈ Finset.range B,d t := by
    apply le_trans (b := ∑ t ∈ Finset.range j,d t)
    · simpa only [d, Nat.add_zero, Nat.add_assoc] using ht
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun t _ _ => dist_nonneg
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range B)
    (f := fun _ : ℕ => (1:ℝ)) (g := fun t => V (s+t)) (r := d) (fun _ _ => by norm_num)
    (fun t h => (sq_nonneg _).trans (hV t (Finset.mem_range.mp h)))
    (fun t h => by simpa [d] using hV t (Finset.mem_range.mp h))
  exact (pow_le_pow_left₀ dist_nonneg ht' 2).trans (by simpa using hh)

lemma observed_block (x : ι → E) (a : ℕ → ι) (v : ℕ → E) (A V : ℕ → ℝ)
    (s B : ℕ) {R : ℝ} (hR : 0 ≤ R) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hframe : ∃ i, ‖v s‖^2 ≤ R*⟪v s,x i⟫^2)
    (hfire : ∀ i, ∃ j < B,a (s+j)=i)
    (hA : ∀ j < B, ⟪v (s+j+1),x (a (s+j))⟫^2 ≤ A (s+j))
    (hV : ∀ j < B, dist (v (s+j)) (v (s+j+1))^2 ≤ V (s+j)) :
    ‖v s‖^2 ≤ 2*R*((∑ t ∈ Finset.range B,A (s+t)) + (B:ℝ)*(∑ t ∈ Finset.range B,V (s+t))) := by
  obtain ⟨i,hi⟩ := hframe
  obtain ⟨j,hj,hij⟩ := hfire i
  have ha := hA j hj
  rw [hij] at ha
  have hsum := Finset.single_le_sum (s := Finset.range B)
    (f := fun t => A (s+t)) (fun t ht => (sq_nonneg _).trans (hA t (Finset.mem_range.mp ht))) (Finset.mem_range.mpr hj)
  have hdelta := path_cost v V s B (j+1) (by omega) hV
  have hscalar : |⟪v s,x i⟫-⟪v (s+j+1),x i⟫| ≤ dist (v s) (v (s+j+1)) := by
    rw [← inner_sub_left, dist_eq_norm]
    exact (abs_real_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hscalar 2
  rw [sq_abs] at hsq
  rw [← Nat.add_assoc] at hdelta
  have hh : ⟪v s,x i⟫^2 ≤ 2*((∑ t ∈ Finset.range B,A (s+t)) + (B:ℝ)*(∑ t ∈ Finset.range B,V (s+t))) := by
    nlinarith only [hsq,hdelta,ha.trans hsum,sq_nonneg (⟪v s,x i⟫-2*⟪v (s+j+1),x i⟫)]
  exact hi.trans (by nlinarith only [mul_le_mul_of_nonneg_left hh hR])

lemma chunk_sum (e : ℕ → ℝ) (B m : ℕ) :
    (∑ j ∈ Finset.range m, ∑ t ∈ Finset.range B,e (j*B+t)) = ∑ t ∈ Finset.range (m*B),e t := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]

lemma strict_after_blocks (z e : ℕ → ℝ) (B m : ℕ) {K D C : ℝ}
    (hK : 0 ≤ K) (hz : ∀ j,0 ≤ z j)
    (hE : (∑ t ∈ Finset.range (m*B),e t) ≤ D*(z 0)^2)
    (hh : ∀ j < m,(z (j*B))^2 ≤ K*(∑ t ∈ Finset.range B,e (j*B+t)))
    (hprop : ∀ j < m,z (m*B) ≤ C*z (j*B))
    (hm : 4*C^2*K*D ≤ (m : ℝ)) (hpos : 0 < m) :
    z (m*B) ≤ z 0/2 := by
  have hi (j : ℕ) (hj : j < m) : (z (m*B))^2 ≤ (C^2*K)*(∑ t ∈ Finset.range B,e (j*B+t)) := by
    have hp := pow_le_pow_left₀ (hz _) (hprop j hj) 2
    rw [mul_pow] at hp
    exact hp.trans (by nlinarith only [mul_le_mul_of_nonneg_left (hh j hj) (sq_nonneg C)])
  have hsum := Finset.sum_le_sum (s := Finset.range m) fun j h => hi j (Finset.mem_range.mp h)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,chunk_sum] at hsum
  have h := hsum.trans (mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg C) hK))
  have mp : (0:ℝ) < m := by exact_mod_cast hpos
  by_contra! hc
  have hs : (z 0)^2 < 4*(z (m*B))^2 := by
    nlinarith only [mul_pos (show 0 < 2*z (m*B)-z 0 by linarith) (show 0 < 2*z (m*B)+z 0 by linarith [hz 0])]
  have hh' := mul_lt_mul_of_pos_left hs mp
  have hcap := mul_le_mul_of_nonneg_right hm (sq_nonneg (z 0))
  nlinarith only [h,hh',hcap]

lemma block_forcing_bound (z : ℕ → ℝ) {L : ℝ}
    (h0 : 0 ≤ z 0) (h : ∀ j,z (j+1) ≤ z j/2+L) (hL : 0 ≤ L) (j : ℕ) :
    z j ≤ z 0+2*L := by
  induction j with
  | zero => linarith
  | succ j ih => linarith [h j]

lemma fires_within {I : Type*} (i : I) (a : ℕ → I) (Y : ℕ → ℝ) (s B : ℕ)
    {d cap : ℝ} (hlow : ∀ t, a t ≠ i → 0 ≤ Y t)
    (hstep : ∀ t, a t ≠ i → a (t+1) ≠ i → Y t+d ≤ Y (t+1))
    (hcap : ∀ t, Y t ≤ cap) (hlarge : cap < (B:ℝ)*d) :
    ∃ j < B+1, a (s+j)=i := by
  by_contra! hn
  have H : ∀ j ≤ B,(j:ℝ)*d ≤ Y (s+j) := by
    intro j hj
    induction j with
    | zero => simpa using hlow s (by simpa using hn 0 (by omega))
    | succ j ih =>
      have ht := hstep (s+j) (hn j (by omega)) (by simpa [Nat.add_assoc] using hn (j+1) (by omega))
      have hprev := ih (by omega)
      rw [Nat.cast_succ]
      change ((j:ℝ)+1)*d ≤ Y (s+(j+1))
      rw [← Nat.add_assoc]
      linarith
  exact (not_le.mpr hlarge) ((H B le_rfl).trans (hcap _))

end LongTails.Proofs.SeparableLogisticExtremeMargin.BurnIn

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ActualEnergy
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticWarmTransition
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.BurnIn
open scoped RealInnerProductSpace
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma Certified.half {F : Model k} {x : ℕ → Node F} {y : Site k → E}
    {a : ℕ → Site k → ℝ} {m b : ℕ} (h : Certified F x y a (m*(b+1)))
    (z : ℕ → E) (hz : ∀ t<m*(b+1),LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle.matrix y (a t) (z (t+1))=z t)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ v : E,∃ i,‖v‖^2 ≤ R*⟪v,y i⟫^2)
    (hb : ∀ i,F.m i/4<drift F.env i*(b:ℝ))
    (hcount : 4*(8:ℝ)^2*(2*R*((b:ℝ)+1))*64 ≤ (m:ℝ)) (hm : 0<m) :
    ‖z (m*(b+1))‖ ≤ ‖z 0‖/2 := by
  let B := b+1
  let T := m*B
  let I := fun t => (x (t+1)).p
  let A := fun t => (a t (I t)*⟪z (t+1),y (I t)⟫)^2
  let V := fun t => ‖z (t+1)-z t‖^2
  let e := fun t => A t+V t
  have hmain := h.bound z hz
  have he : (∑ t ∈ Finset.range T,e t) ≤ 64*‖z 0‖^2 := by
    change (∑ t ∈ Finset.range T,e t)+‖z T‖^2 ≤ _ at hmain
    linarith only [hmain,sq_nonneg ‖z T‖]
  have hB : (1:ℝ) ≤ B := by dsimp only [B]; exact_mod_cast (by omega : 1 ≤ b+1)
  have hid (j : ℕ) (hj : j<m) : j*B+B ≤ T := by
    change j*B+B ≤ m*B
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right B (show j+1 ≤ m by omega)
  have obs (j : ℕ) (hj : j<m) : ‖z (j*B)‖^2 ≤ (2*R*(B:ℝ))*(∑ t ∈ Finset.range B,e (j*B+t)) := by
    let s := j*B
    have ht : s+B ≤ T := hid j hj
    have hot (t : ℕ) (h₁ : t<B) : ⟪z (s+t+1),y (I (s+t))⟫^2 ≤ A (s+t) := by
      apply LongTails.Proofs.SeparableLogisticColdEnergy.primary
      exact h.hot (s+t) (show s+t<T by omega)
    have H := observed_block y I z A V s B hR (fun i => (h.normalized i).le) (hf (z s))
      (fun i => by
        obtain ⟨j,hj,hi⟩ := occurrence F x s b T i h.move (by dsimp only [B] at ht; omega) (hb i)
        exact ⟨j,hj,by simpa only [I,Nat.add_assoc] using hi.symm⟩) hot
      (fun t _ => by change dist (z (s+t)) (z (s+t+1))^2 ≤ ‖z (s+t+1)-z (s+t)‖^2; rw [dist_comm,dist_eq_norm])
    change ‖z s‖^2 ≤ _
    apply H.trans
    have hn : 0 ≤ ∑ t ∈ Finset.range B,A (s+t) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hinc := mul_le_mul_of_nonneg_right hB hn
    change _ ≤ (2*R*(B:ℝ))*(∑ t ∈ Finset.range B,(A (s+t)+V (s+t)))
    rw [Finset.sum_add_distrib]
    nlinarith only [mul_le_mul_of_nonneg_left hinc (show 0 ≤ 2*R by positivity)]
  have piece (j : ℕ) (hj : j<m) : ‖z T‖ ≤ 8*‖z (j*B)‖ := by
    let s := j*B
    have ht : s ≤ T := (Nat.le_add_right s B).trans (hid j hj)
    have eq : s+(T-s)=T := by omega
    have C := (h.shift s (T-s) (show s+(T-s)≤T by omega)).short (fun t => z (s+t)) (fun t ht => by
      simpa only [Nat.add_assoc] using hz (s+t) (show s+t<T by omega))
    simpa only [eq,Nat.add_zero] using C
  apply strict_after_blocks (fun i => ‖z i‖) e B m (K:=2*R*(B:ℝ)) (C:=8) (D:=64) (by positivity)
    (fun _ => norm_nonneg _) he obs piece _ hm
  simpa only [B,Nat.cast_add,Nat.cast_one] using hcount

end LongTails.Proofs.SeparableLogisticExtremeMargin.ActualEnergy

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.LinearResponse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def propagator (J : ℕ → E →ₗ[ℝ] E) (s : ℕ) : ℕ → E →ₗ[ℝ] E
  | 0 => LinearMap.id
  | n+1 => (J (s+n)).comp (propagator J s n)

lemma start_shift (J : ℕ → E →ₗ[ℝ] E) (s n : ℕ) (z : E) :
    propagator J s (n+1) z=propagator J (s+1) n (J s z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show propagator J s (n+1+1) z=J (s+(n+1)) (propagator J s (n+1) z) from rfl,ih]
    rw [show s+(n+1)=s+1+n by omega]
    rfl

lemma duhamel (J : ℕ → E →ₗ[ℝ] E) (z : ℕ → E) (T L : ℕ) {C B : ℝ} (hc : 0 ≤ C)
    (hshort : ∀ s n,s+n ≤ T → n ≤ L → ∀ x,‖propagator J s n x‖ ≤ C*‖x‖)
    (he : ∀ s < T,‖z (s+1)-J s (z s)‖ ≤ B) :
    ∀ n s,s+n ≤ T → n ≤ L → ‖z (s+n)-propagator J s n (z s)‖ ≤ (n:ℝ)*C*B := by
  intro n
  induction n with
  | zero => simp [propagator]
  | succ n ih =>
    intro s ht hn
    have A := ih (s+1) (by omega) (by omega)
    have H := hshort (s+1) n (by omega) (by omega) (z (s+1)-J s (z s))
    rw [map_sub] at H
    have H' := (he s (by omega))
    have Hnew := H.trans (mul_le_mul_of_nonneg_left H' hc)
    rw [start_shift,show s+(n+1)=s+1+n by omega,Nat.cast_succ]
    have final := dist_triangle (z (s+1+n)) (propagator J (s+1) n (z (s+1))) (propagator J (s+1) n (J s (z s)))
    simp only [dist_eq_norm] at final
    linarith only [final,A,Hnew]

lemma bounded (J : ℕ → E →ₗ[ℝ] E) (z : ℕ → E) (T L : ℕ) {C B : ℝ}
    (hC : 1 ≤ C) (hB : 0 ≤ B) (hL : 0 < L)
    (hshort : ∀ s n,s+n ≤ T → n ≤ L → ∀ x,‖propagator J s n x‖ ≤ C*‖x‖)
    (hfull : ∀ s,s+L ≤ T → ∀ x,‖propagator J s L x‖ ≤ ‖x‖/2)
    (he : ∀ s < T,‖z (s+1)-J s (z s)‖ ≤ B) :
    ∀ t≤T,‖z t‖ ≤ 2*C*(‖z 0‖+(L:ℝ)*B) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_cases hl : t<L
    · have D := duhamel J z T L (by linarith only [hC]) hshort he t 0 (by omega) (by omega)
      have P := hshort 0 t (by omega) (by omega) (z 0)
      simp only [zero_add] at D
      have H := norm_le_norm_sub_add (z t) (propagator J 0 t (z 0))
      have H' := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ L by exact_mod_cast hl.le) (mul_nonneg (by linarith only [hC]) hB)
      linarith only [D,P,H,H',mul_nonneg (by linarith only [hC] : 0 ≤ C) (norm_nonneg (z 0)),mul_nonneg (mul_nonneg (Nat.cast_nonneg L) (by linarith only [hC] : 0 ≤ C)) hB]
    · let s := t-L
      have hs : s+L=t := by dsimp [s]; omega
      have D := duhamel J z T L (by linarith only [hC]) hshort he L s (by omega) le_rfl
      rw [hs] at D
      have P := hfull s (by omega) (z s)
      have H := norm_le_norm_sub_add (z t) (propagator J s L (z s))
      have I := ih s (by omega) (by omega)
      linarith only [D,P,H,I,mul_nonneg (by linarith only [hC] : 0 ≤ C) (norm_nonneg (z 0))]

end LongTails.Proofs.SeparableLogisticExtremeMargin.LinearResponse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ActualEnergy
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticWarmTransition
open LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle LongTails.Proofs.SeparableLogisticExtremeMargin.LinearResponse
open scoped RealInnerProductSpace
variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma Certified.forced {F : Model k} {x : ℕ → Node F} {y : Site k → E}
    {a : ℕ → Site k → ℝ} {T m b : ℕ} (h : Certified F x y a T)
    (hc : ∀ t<T,∑ i ∈ Finset.univ.erase (x (t+1)).p,a t i ≤ 1/2)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ v : E,∃ i,‖v‖^2 ≤ R*⟪v,y i⟫^2)
    (hb : ∀ i,F.m i/4<drift F.env i*(b:ℝ))
    (hcount : 4*(8:ℝ)^2*(2*R*((b:ℝ)+1))*64 ≤ (m:ℝ)) (hm : 0<m)
    (z : ℕ → E) {D : ℝ} (hD : 0≤D) (he : ∀ t<T,‖matrix y (a t) (z (t+1))-z t‖ ≤ D) :
    ∀ j≤T,‖z j‖ ≤ 16*(‖z 0‖+((m*(b+1):ℕ):ℝ)*(2*D)) := by
  have hhot (t : ℕ) (ht : t<T) : 2 ≤ a t (x (t+1)).p := by linarith only [h.hot t ht]
  have inv (t : ℕ) : ∃ J : E →ₗ[ℝ] E,∀ v,t<T → matrix y (a t) (J v)=v := by
    by_cases ht : t<T
    · obtain ⟨J,hJ⟩ := inverse_exists y (a t) (x (t+1)).p h.normalized (h.positive t ht) (hhot t ht) (hc t ht)
      exact ⟨J,fun v _ => hJ v⟩
    · exact ⟨LinearMap.id,fun _ H => (ht H).elim⟩
  choose J hJ using inv
  have solve (s n : ℕ) (hs : s+n ≤ T) (v : E) (t : ℕ) (ht : t<n) :
      matrix y (a (s+t)) (propagator J s (t+1) v)=propagator J s t v :=
    hJ (s+t) _ (by omega)
  have hshort (s n : ℕ) (ht : s+n ≤ T) (v : E) : ‖propagator J s n v‖ ≤ 8*‖v‖ :=
    (h.shift s n ht).short (fun t => propagator J s t v) (solve s n ht v)
  have hhalf (s : ℕ) (ht : s+m*(b+1)≤T) (v : E) : ‖propagator J s (m*(b+1)) v‖ ≤ ‖v‖/2 :=
    (h.shift s _ ht).half (fun t => propagator J s t v) (solve s _ ht v) hR hf hb hcount hm
  have residual (t : ℕ) (ht : t<T) : ‖z (t+1)-J t (z t)‖ ≤ 2*D := by
    have H := inverse_norm y (a t) (x (t+1)).p h.normalized (h.positive t ht) (hhot t ht) (hc t ht) (z (t+1)-J t (z t))
    rw [map_sub,hJ t _ ht] at H
    linarith only [H,he t ht]
  simpa only [show (2:ℝ)*8=16 by norm_num] using bounded J z T (m*(b+1)) (C:=8) (B:=2*D) (by norm_num) (by positivity)
    (by positivity) (fun s n ht _ v => hshort s n ht v) hhalf residual

end LongTails.Proofs.SeparableLogisticExtremeMargin.ActualEnergy

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Chain
open LongTails.Proofs.SeparableLogisticPriority LongTails.Proofs.SeparableLogisticControlledTrace LongTails.Proofs.SeparableLogisticTimerRealise LongTails.Proofs.SeparableLogisticIncidence
open scoped RealInnerProductSpace
variable {k : ℕ}
noncomputable def centerSpace (F : Model k) : Submodule ℝ (Space (Site k)) where
  carrier := {v | point F (readings F v)=v ∧ ⟪v,axis F⟫=0}
  zero_mem' := by simp
  add_mem' h₁ h₂ := ⟨by simp only [map_add,h₁.1,h₂.1],by simp only [inner_add_left,h₁.2,h₂.2,add_zero]⟩
  smul_mem' a v hv := ⟨by simp only [map_smul,hv.1],by simp only [real_inner_smul_left,hv.2,mul_zero]⟩

open LongTails.Proofs.SeparableLogisticActiveLift

noncomputable def centeredRow (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (i : Site k) : centerSpace F :=
  ⟨rowVec F i-Real.sqrt F.s • axis F,by
    constructor
    · simp only [map_sub,map_smul,retr_row]
      rw [show point F (readings F (axis F))=axis F from retr F _]
    · rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,(projected F hn).1,
        real_inner_comm (axis F) (rowVec F i),(projected F hn).2 i]
      ring⟩

lemma centered_length (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (i : Site k) :
    ‖centeredRow F hn i‖=Real.sqrt (1-F.s) := by
  have heq : ‖centeredRow F hn i‖^2=1-F.s := by
    change ‖rowVec F i-Real.sqrt F.s • axis F‖^2=_
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      unit_length,(projected F hn).1,real_inner_comm (axis F) (rowVec F i),(projected F hn).2 i]
    nlinarith only [Real.sq_sqrt F.hs.le]
  rw [← heq,Real.sqrt_sq (norm_nonneg _)]

noncomputable def unitRow (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (i : Site k) : centerSpace F :=
  (Real.sqrt (1-F.s))⁻¹ • centeredRow F hn i

lemma unit_norm (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (hs : F.s<1) (i : Site k) :
    ‖unitRow F hn i‖=1 := by
  rw [unitRow,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(Real.sqrt (1-F.s))⁻¹),
    centered_length,inv_mul_cancel₀ (Real.sqrt_pos.mpr (sub_pos.mpr hs)).ne']

lemma center_frame (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1)
    (z : ℝ) (hz : 0 < z) (hmin : ∀ l,z ≤ F.π l) (hs : F.s<1) (v : centerSpace F) :
    ∃ i : Site k,‖v‖^2 ≤ (2*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8)))*⟪v,unitRow F hn i⟫^2 := by
  obtain ⟨i,hi⟩ := observed_frame F hn z hz hmin v.val v.property.1 v.property.2
  have D := Real.sqrt_pos.mpr (sub_pos.mpr hs)
  have HD : Real.sqrt (1-F.s) ≤ 1 := by nlinarith only [Real.sq_sqrt (sub_pos.mpr hs).le,F.hs,sq_nonneg (Real.sqrt (1-F.s)-1)]
  have hscalar : ⟪v.val,rowVec F i⟫=Real.sqrt (1-F.s)*⟪v,unitRow F hn i⟫ := by
    change _=Real.sqrt (1-F.s)*⟪v.val,(Real.sqrt (1-F.s))⁻¹ • (rowVec F i-Real.sqrt F.s • axis F)⟫
    rw [real_inner_smul_right,←mul_assoc,mul_inv_cancel₀ D.ne',one_mul]
    rw [inner_sub_right,real_inner_smul_right,v.property.2,mul_zero,sub_zero]
  rw [hscalar,mul_pow] at hi
  have Ra : 0 ≤ 2*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8)) := by positivity [F.hb]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D.le HD 2) (sq_nonneg ⟪v,unitRow F hn i⟫)
  rw [one_pow,one_mul] at hh
  exact ⟨i,hi.trans (mul_le_mul_of_nonneg_left hh Ra)⟩

end LongTails.Proofs.SeparableLogisticExtremeMargin.Chain

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticPhysicalCurvature
open LongTails.Proofs.SeparableLogisticColdSchedule
open LongTails.Proofs.SeparableLogisticWarmTransition
open LongTails.Proofs.SeparableLogisticTimerLift
open LongTails.Proofs.SeparableLogisticExtremeMargin.Chain LongTails.Proofs.SeparableLogisticExtremeMargin.ActualEnergy LongTails.Proofs.SeparableLogisticExtremeMargin.Cocycle
open scoped RealInnerProductSpace
variable {k : ℕ}

noncomputable def d (F : Model k) (x : ℕ → Node F) (t : ℕ) := curvature (rowVec F) F.m (w F (x (t+1)))

lemma certified (F : Model k) (x : ℕ → Node F) {T : ℕ} (hm : ∀ t<T,Move F (x t) (x (t+1))) (hn : (∑ i : Site k,F.π i.1)=1) (hs : F.s≤1/2) :
    Certified F x (unitRow F hn) (fun t i => (1-F.s)*d F x t i) T ∧
    ∀ t<T, ∑ i ∈ Finset.univ.erase (x (t+1)).p,(1-F.s)*d F x t i ≤ 1/2 := by
  have hg (t : ℕ) (ht : t<T) := guards F x t (hm t ht) _ (scores F (x (t+1)))
  have hp (t i) : 0 ≤ d F x t i := mul_nonneg (F.positive i).le (LongTails.Proofs.SeparableLogisticSecants.positive _).le
  have hl : (1/2:ℝ) ≤ 1-F.s := by linarith
  have hu : 1-F.s ≤ 1 := by linarith only [F.hs]
  have le (t i) : (1-F.s)*d F x t i ≤ d F x t i := mul_le_of_le_one_left (hp t i) hu
  constructor
  · refine ⟨hm,unit_norm F hn (by linarith),fun t _ i => mul_nonneg (by linarith) (hp t i),?_,?_,?_⟩
    · intro t ht
      have H : 16 ≤ d F x t (x (t+1)).p := (hg t ht).1
      nlinarith only [mul_le_mul hl H (by norm_num) (by linarith : 0 ≤ 1-F.s)]
    · intro t ht i hi
      have H : (8/7)*d F x t i ≤ envelope F x i (t+1) := (hg t ht).2.1 i hi
      linarith only [le t i,H,hp t i]
    · intro t ht
      exact ((hg t ht).2.2.1).trans (by norm_num)
  · intro t ht
    have H : ∑ i ∈ Finset.univ.erase (x (t+1)).p,d F x t i ≤ 1/64 := (hg t ht).2.2.2
    exact (Finset.sum_le_sum (fun i _ => le t i)).trans (H.trans (by norm_num))

lemma center_stability (F : Model k) (x : ℕ → Node F) {T : ℕ} (hm : ∀ t<T,Move F (x t) (x (t+1)))
    (hn : (∑ i : Site k,F.π i.1)=1) (hs : F.s≤1/2) {p : ℝ} (hp : 0<p) (hπ : ∀ i,p≤F.π i)
    {m b : ℕ} (hm' : 0<m) (hb : ∀ i,F.m i/4<drift F.env i*(b:ℝ))
    (hc : 4*(8:ℝ)^2*(2*(2*(4*((2*k+1:ℕ):ℝ)/(p^2*F.b/8)))*((b:ℝ)+1))*64 ≤ (m:ℝ))
    (z : ℕ → centerSpace F) {D : ℝ} (hD : 0≤D)
    (he : ∀ t<T,‖matrix (unitRow F hn) (fun i => (1-F.s)*d F x t i) (z (t+1))-z t‖ ≤ D) :
    ∀ j≤T,‖z j‖ ≤ 16*(‖z 0‖+((m*(b+1):ℕ):ℝ)*(2*D)) := by
  obtain ⟨hh,hcold⟩ := certified F x hm hn hs
  exact hh.forced hcold (by positivity [F.hb]) (center_frame F hn p hp hπ (by linarith)) hb hc hm' z hD he
end LongTails.Proofs.SeparableLogisticExtremeMargin.ExactResponse
