import LongTails.Proofs.SeparableLogisticForcedInverse

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

noncomputable def field (p : I → ℝ) (y : I → E) (r : ℝ) (w : E) :=
  ∑ i,(p i*Real.sigmoid (r-⟪w,y i⟫)) • y i

lemma secants (p : I → ℝ) (y : I → E) (hp : ∀ i,0≤p i) (hy : ∀ i,‖y i‖≤1)
    (r : ℝ) (u v : E) (hu : ‖u‖≤1) (hv : ‖v‖≤1) :
    ∃ a : I → ℝ,(∀ i,p i*(Real.exp (-1)*slope r) ≤ a i ∧ a i ≤ p i*(Real.exp 1*slope r)) ∧
     field p y r u-field p y r v= -∑ i,(a i*⟪u-v,y i⟫) • y i := by
  choose z h₁ h₂ he using fun i => secant (r-⟪u,y i⟫) (r-⟪v,y i⟫)
  refine ⟨fun i => p i*slope (z i),?_,?_⟩
  · intro i
    have h (w : E) (hw : ‖w‖≤1) : |⟪w,y i⟫|≤1 := (abs_real_inner_le_norm ..).trans (by simpa using mul_le_mul hw (hy i) (norm_nonneg _) (by norm_num))
    have hl := le_min (show r-1≤r-⟪u,y i⟫ by linarith only [(abs_le.mp (h u hu)).2]) (show r-1≤r-⟪v,y i⟫ by linarith only [(abs_le.mp (h v hv)).2])
    have hh := max_le (show r-⟪u,y i⟫≤r+1 by linarith only [(abs_le.mp (h u hu)).1]) (show r-⟪v,y i⟫≤r+1 by linarith only [(abs_le.mp (h v hv)).1])
    have H := multiplicative (show |z i-r|≤1 from abs_le.mpr ⟨by linarith only [hl,h₁ i],by linarith only [hh,h₂ i]⟩)
    exact ⟨mul_le_mul_of_nonneg_left H.1 (hp i),mul_le_mul_of_nonneg_left H.2 (hp i)⟩
  · rw [field,field,←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [←sub_smul,←neg_smul,inner_sub_left]
    congr 1
    nlinarith only [congrArg (fun x : ℝ => p i*x) (he i)]

lemma bounds (p a : I → ℝ) (y : I → E) (v : E) {L U R P : ℝ} (hL : 0≤L) (hp : ∀ i,0≤p i)
    (hP : ∀ i,P≤p i) (hR : 0<R) (hn : ∑ i,p i=1) (hy : ∀ i,‖y i‖≤1)
    (haa : ∀ i,p i*L ≤ a i ∧ a i ≤ p i*U) (hf : ∃ i, ‖v‖^2≤R*⟪v,y i⟫^2) :
    let w := ∑ i,(a i*⟪v,y i⟫) • y i
    (P*L/R)*‖v‖^2 ≤ ⟪v,w⟫ ∧ ‖w‖^2≤U*⟪v,w⟫ := by
  let f (i : I) := a i*⟪v,y i⟫^2
  let u (i : I) := (a i*⟪v,y i⟫) • y i
  have ha (i : I) : 0≤a i := (mul_nonneg (hp i) hL).trans (haa i).1
  have hu (i : I) : ‖u i‖^2≤a i*f i := by
    dsimp [u,f]
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow]
    have hi := pow_le_pow_left₀ (norm_nonneg _) (hy i) 2
    simpa only [one_pow,mul_one,mul_assoc,pow_two] using mul_le_mul_of_nonneg_left hi (show 0≤a i^2*⟪v,y i⟫^2 by positivity)
  have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset I) (f:=a) (g:=f) (r:=fun i => ‖u i‖)
    (fun i _ => ha i) (fun i _ => mul_nonneg (ha i) (sq_nonneg _)) (fun i _ => hu i)
  have he : ⟪v,∑ i,u i⟫ = ∑ i,f i := by
    rw [inner_sum]; apply Finset.sum_congr rfl; intro i _
    dsimp [u,f]; rw [real_inner_smul_right]; ring
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (haa i).2)
  rw [←Finset.sum_mul,hn,one_mul] at hsum
  change _ ≤ ⟪v,∑ i,u i⟫ ∧ ‖∑ i,u i‖^2 ≤ U*⟪v,∑ i,u i⟫
  rw [he]
  constructor
  · obtain ⟨i,hi⟩ := hf
    have hsingle := Finset.single_le_sum (s:=Finset.univ) (f:=f) (fun j _ => mul_nonneg (ha j) (sq_nonneg _)) (Finset.mem_univ i)
    have hPi := (mul_le_mul_of_nonneg_right (hP i) hL).trans (haa i).1
    by_cases np : P<0
    · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg np.le hL) hR.le) (sq_nonneg _)).trans (Finset.sum_nonneg (fun _ _ => mul_nonneg (ha _) (sq_nonneg _)))
    · rw [div_mul_eq_mul_div,div_le_iff₀ hR]
      have H := mul_le_mul_of_nonneg_left hi (mul_nonneg (le_of_not_gt np) hL)
      have H' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPi (sq_nonneg ⟪v,y i⟫)) hR.le
      change a i*⟪v,y i⟫^2 ≤ _ at hsingle
      nlinarith only [H,H',mul_le_mul_of_nonneg_right hsingle hR.le]
  · exact ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans H).trans (mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg (fun _ _ => mul_nonneg (ha _) (sq_nonneg _))))

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I] [Fintype J]

lemma contract_cov (v w : E) {a b : ℝ} (ha : a∈Set.Icc (0:ℝ) 1) (hb : b≤1)
    (hlo : a*‖v‖^2≤⟪v,w⟫) (hup : ‖w‖^2≤b*⟪v,w⟫) : ‖v-w‖≤(1-a/2)*‖v‖ := by
  have hp : 0≤⟪v,w⟫ := (mul_nonneg ha.1 (sq_nonneg _)).trans hlo
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith only [ha.2]) (norm_nonneg _))).mp
  rw [norm_sub_sq_real,mul_pow]
  nlinarith only [hlo,hup,(mul_le_of_le_one_left hp hb),sq_nonneg (a*‖v‖)]

noncomputable def mixedCloud (p : I→ℝ) (y : I→E) (q r : J→ℝ) (u : E) := u+∑ j,q j • field p y (r j) u

lemma contraction (p : I→ℝ) (y : I→E) (q r : J→ℝ) (u v : E) {R P : ℝ} (hR : 0<R)
    (hP : 0≤P) (hp : ∀ i,0≤p i) (hlow : ∀ i,P≤p i) (hπ : ∑ i,p i=1)
    (hy : ∀ i,‖y i‖≤1) (hf : ∀ w : E, ∃ i,‖w‖^2≤R*⟪w,y i⟫^2) (hq : ∀ j,0≤q j)
    (hu : ‖u‖≤1) (hv : ‖v‖≤1) (hU : Real.exp 1*(∑ j,q j*slope (r j))≤1)
    (ht : P*(Real.exp (-1)*(∑ j,q j*slope (r j)))/R≤1) :
    let t := P*(Real.exp (-1)*(∑ j,q j*slope (r j)))/R
    ‖mixedCloud p y q r u-mixedCloud p y q r v‖≤(1-t/2)*‖u-v‖ := by
  choose A hA heq using fun j => secants p y hp hy (r j) u v hu hv
  let a := fun i => ∑ j,q j*A j i
  let S := ∑ j,q j*slope (r j)
  let Y := ∑ i,(a i*⟪u-v,y i⟫) • y i
  have down (i : I) : p i*(Real.exp (-1)*S)≤a i := by
    dsimp only [a,S]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum;intro j _
    simpa only [mul_comm,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left (hA j i).1 (hq j)
  have up (i : I) : a i≤p i*(Real.exp 1*S) := by
    dsimp only [a,S]
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum;intro j _
    simpa only [mul_comm,mul_assoc,mul_left_comm] using mul_le_mul_of_nonneg_left (hA j i).2 (hq j)
  have hS : 0≤S := Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (positive _).le
  have H := bounds p a y (u-v) (mul_nonneg (Real.exp_pos _).le hS) hp hlow hR hπ hy (fun i => ⟨down i,up i⟩) (hf _)
  have sums : (∑ j,q j • field p y (r j) u)-(∑ j,q j • field p y (r j) v)= -Y := by
    rw [←Finset.sum_sub_distrib]
    simp_rw [←smul_sub,heq,smul_neg]
    rw [Finset.sum_neg_distrib]
    congr 1
    dsimp only [Y,a]
    simp only [Finset.smul_sum,smul_smul,Finset.sum_mul,Finset.sum_smul]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;rw [mul_assoc]
  have delta : mixedCloud p y q r u-mixedCloud p y q r v=(u-v)-Y := by
    unfold mixedCloud
    calc _ = (u-v)+((∑ j,q j • field p y (r j) u)-(∑ j,q j • field p y (r j) v)) := by abel
         _ = _ := by rw [sums];simp only [sub_eq_add_neg]
  rw [delta]
  apply contract_cov _ _ ⟨div_nonneg (mul_nonneg hP (mul_nonneg (Real.exp_pos _).le hS)) hR.le,ht⟩ hU H.1 H.2

lemma propagate (Z e rate : ℕ→ℝ) (T : ℕ) {U : ℝ} (hu : Z 0≤U)
    (hr : ∀ t<T,rate t∈Set.Icc (0:ℝ) 1)
    (hf : ∀ t<T,e t≤rate t*U)
    (hstep : ∀ t<T,Z (t+1)≤(1-rate t)*Z t+e t) :
    ∀ t≤T,Z t≤U := by
  intro t
  induction t with
  | zero => exact fun _ => hu
  | succ t ih =>
    intro ht
    have h₀ : t<T := by omega
    have h₁ := mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr (hr t h₀).2)
    nlinarith only [h₁,hf t h₀,hstep t h₀]

end LongTails.Proofs.SeparableLogisticExtremeMargin.Bulk
