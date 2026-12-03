import LongTails.Proofs.SeparableLogisticChainDistribution
import LongTails.Proofs.SeparableLogisticLiftedInverse
import LongTails.Proofs.SeparableLogisticAuxiliaryGeometry
import LongTails.Proofs.SeparableLogisticWideCalibration
import LongTails.Proofs.SeparableLogisticWeightedHorizon

namespace LongTails.Proofs.SeparableLogisticCenteredCalibration

open LongTails.Proofs.SeparableLogisticGraphFlux
open LongTails.Proofs.SeparableLogisticIncidence
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

noncomputable def gram (A : ι → ι → ℝ) (π : ι → ℝ) (s : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun v i := s*v i+current A v i/π i
  map_add' u v := by
    ext i; change s*(u i+v i)+(∑ j,A i j*((u i+v i)-(u j+v j)))/π i=_
    simp only [show ∀ j,A i j*((u i+v i)-(u j+v j))=A i j*(u i-u j)+A i j*(v i-v j) from fun _ => by ring,Finset.sum_add_distrib]
    change _=(s*u i+(∑ j,A i j*(u i-u j))/π i)+(s*v i+(∑ j,A i j*(v i-v j))/π i); ring
  map_smul' r v := by
    ext i; change s*(r*v i)+(∑ j,A i j*(r*v i-r*v j))/π i=r*(s*v i+(∑ j,A i j*(v i-v j))/π i)
    simp only [show ∀ j,A i j*(r*v i-r*v j)=r*(A i j*(v i-v j)) from fun _ => by ring,← Finset.mul_sum]; ring

lemma energy_id (A : ι → ι → ℝ) (π : ι → ℝ) (s : ℝ) (hp : ∀ i,0 < π i)
    (hs : 0 ≤ s) (ha : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i) (v : ι → ℝ) :
    ‖physical A π s v‖^2=(∑ i,π i*v i*(gram A π s v i)) ∧
      ‖physical A π s v‖^2=(∑ i,s*π i*(v i)^2)+energy A v/2 := by
  have eq1 := inner_physical A π s ha (fun i => (hp i).le) hs v v
  rw [real_inner_self_eq_norm_sq] at eq1
  have eq' : ‖physical A π s v‖^2=(∑ i,s*π i*(v i)^2)+energy A v/2 := by
    rw [eq1,energy,Finset.sum_div]; congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨?_,eq'⟩
  rw [eq',symmetry A hsym v 0]
  simp only [sub_zero,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  change s*π i*(v i)^2+v i*current A v i=π i*v i*(s*v i+current A v i/π i)
  field_simp [(hp i).ne']

lemma solve (A : ι → ι → ℝ) (π : ι → ℝ) (s : ℝ) (hp : ∀ i,0 < π i)
    (hs : 0 < s) (ha : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i) :
    Function.Bijective (gram A π s) := by
  have ker : ∀ w : ι → ℝ,gram A π s w=0 → w=0 := by
    intro w hw
    have H := energy_id A π s hp hs.le ha hsym w
    have h₀ : ‖physical A π s w‖^2=0 := by simpa [hw] using H.1
    have hE : 0 ≤ energy A w := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (ha i j) (sq_nonneg _)
    ext i
    have hi := Finset.single_le_sum (s := Finset.univ) (fun j _ => mul_nonneg (mul_nonneg hs.le (hp j).le) (sq_nonneg (w j))) (Finset.mem_univ i)
    have hii : s*π i*(w i)^2=0 := by nlinarith only [hi,H.2,h₀,hE,mul_nonneg (mul_nonneg hs.le (hp i).le) (sq_nonneg (w i))]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hii).resolve_left (mul_pos hs (hp i)).ne')
  have hinj : Function.Injective (gram A π s) := fun x y hh => sub_eq_zero.mp (ker _ (by rw [map_sub,hh,sub_self]))
  exact ⟨hinj,LinearMap.surjective_of_injective hinj⟩

lemma bound [Nonempty ι] (A : ι → ι → ℝ) (π : ι → ℝ) (s R B : ℝ) (hp : ∀ i,0 < π i)
    (hs : 0 < s) (ha : ∀ i j,0 ≤ A i j) (hsym : ∀ i j,A i j=A j i)
    (hπ : ∑ i,π i=1) (hR : 0 ≤ R) (hB : 0 ≤ B) (v : ι → ℝ)
    (hpath : ∀ i j,(v i-v j)^2 ≤ R*energy A v)
    (ht : ∀ i,|gram A π s v i| ≤ B) (hc : (∑ i,π i*gram A π s v i)=0) :
    ‖physical A π s v‖ ≤ Real.sqrt (2*R)*B := by
  let j : ι := Classical.arbitrary _
  let y := physical A π s v
  let t := gram A π s v
  have he := energy_id A π s hp hs.le ha hsym v
  have hnn := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (mul_nonneg hs.le (hp i).le) (sq_nonneg (v i))
  have hE : energy A v ≤ 2*‖y‖^2 := by dsimp only [y]; linarith only [he.2,hnn]
  have hδ (i : ι) : |v i-v j| ≤ Real.sqrt (2*R)*‖y‖ := by
    nlinarith only [sq_abs (v i-v j),hpath i j,mul_le_mul_of_nonneg_left hE hR,
      congrArg (fun r : ℝ => r*‖y‖^2) (Real.sq_sqrt (show 0 ≤ 2*R by positivity)),
      abs_nonneg (v i-v j),mul_nonneg (Real.sqrt_nonneg (2*R)) (norm_nonneg y)]
  have hdiff : ‖y‖^2=∑ i,π i*((v i-v j)*t i) := by
    have hz : (∑ i, v j*(π i*t i))=0 := by rw [← Finset.mul_sum,hc,mul_zero]
    rw [he.1,← sub_zero (∑ i,π i*v i*(t i)),← hz,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi (i : ι) : π i*((v i-v j)*t i) ≤ π i*((Real.sqrt (2*R)*‖y‖)*B) := by
    apply mul_le_mul_of_nonneg_left _ (hp i).le
    apply (le_abs_self _).trans
    rw [abs_mul]; exact mul_le_mul (hδ i) (ht i) (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [← hdiff,← Finset.sum_mul,hπ,one_mul] at hh
  by_cases hy : 0 < ‖y‖
  · apply le_of_mul_le_mul_right (a := ‖y‖) _ hy
    nlinarith only [hh]
  · change ‖y‖ ≤ _; exact (le_of_not_gt hy).trans (mul_nonneg (Real.sqrt_nonneg _) hB)

end LongTails.Proofs.SeparableLogisticCenteredCalibration

namespace LongTails.Proofs.SeparableLogisticTimerRealise

open scoped RealInnerProductSpace
open LongTails.Proofs.SeparableLogisticIncidence
open LongTails.Proofs.SeparableLogisticReverseVoltage
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticCenteredCalibration

variable {k : ℕ}

private lemma wire_nn (F : Model k) (i j : Site k) : 0 ≤ wire F i j :=
  mul_nonneg (mul_nonneg (F.hp _).le (F.hp _).le) (F.nonneg _ _)

private lemma wire_symm (F : Model k) (i j : Site k) : wire F i j=wire F j i := by
  unfold wire; rw [show F.K i j=F.K j i from SeparableLogisticLevelGram.symmetric ..]; ring

noncomputable def location (F : Model k) : (Site k → ℝ) →ₗ[ℝ] Space (Site k) where
  toFun v := physical (wire F) (fun i => F.π i.1) F.s v
  map_add' u v := by
    ext i; cases i with
    | inl i => simp [physical,mul_add]
    | inr j => cases j with
      | inl j => simp [physical,Pi.add_apply]; ring
      | inr j => simp [physical]
  map_smul' c v := by
    ext i; cases i with
    | inl i => simp [physical]; ring
    | inr j => cases j with
      | inl j => simp [physical]; ring
      | inr j => simp [physical]

noncomputable def readings (F : Model k) : Space (Site k) →ₗ[ℝ] (Site k → ℝ) where
  toFun u i := ⟪u,rowVec F i⟫
  map_add' u v := by ext; simp [inner_add_left]
  map_smul' r v := by ext; simp [real_inner_smul_left]

noncomputable def circuit (F : Model k) := LinearEquiv.ofBijective (gram (wire F) (fun i : Site k => F.π i.1) F.s)
  (solve _ _ _ (fun _i => F.hp _) F.hs (wire_nn F) (wire_symm F))

noncomputable def point (F : Model k) := (location F).comp (circuit F).symm.toLinearMap

lemma eval (F : Model k) (v : Site k → ℝ) : readings F (location F v)=circuit F v := by
  funext i; exact SeparableLogisticIncidence.evaluation (wire F) (fun i => F.π i.1) F.hs.le
    (fun i => F.hp _) (wire_nn F) (wire_symm F) v i

lemma prescribed (F : Model k) (v : Site k → ℝ) : readings F (point F v)=v := by
  change readings F (location F ((circuit F).symm v))=v
  rw [eval,LinearEquiv.apply_symm_apply]

lemma retr (F : Model k) (v : Site k → ℝ) : point F (readings F (location F v))=location F v := by
  rw [eval]; simp [point]

lemma retr_row (F : Model k) (i : Site k) : point F (readings F (rowVec F i))=rowVec F i :=
  retr F (fun j => if j=i then 1/F.π i.1 else 0)

noncomputable def axis (F : Model k) := location F (fun _ => (Real.sqrt F.s)⁻¹)

lemma projected (F : Model k) (hnorm : (∑ i : Site k,F.π i.1)=1) :
    ‖axis F‖=1 ∧ ∀ i,⟪axis F,rowVec F i⟫=Real.sqrt F.s :=
  SeparableLogisticChainRows.axial (wire F) (fun i => F.π i.1) F.hs (fun _i => F.hp _) hnorm (wire_nn F) (wire_symm F)

lemma constant (F : Model k) (hnorm : (∑ i : Site k,F.π i.1)=1) (A : ℝ) :
    point F (fun _ => A)=(A/Real.sqrt F.s) • axis F := by
  have h := (projected F hnorm).2
  have root := Real.sqrt_pos.mpr F.hs
  have e : (fun _ : Site k => A)=(A/Real.sqrt F.s) • readings F (axis F) := by
    ext i; change A=(A/Real.sqrt F.s)*⟪axis F,rowVec F i⟫; rw [h]; field_simp
  rw [e,map_smul,axis,retr F]

lemma mean (F : Model k) (hnorm : (∑ i : Site k,F.π i.1)=1) :
    (∑ i : Site k,F.π i.1 • rowVec F i)=Real.sqrt F.s • axis F := by
  have h (i : Site k) := SeparableLogisticAuxSpace.mean_score F i
  have eq : readings F (∑ i : Site k,F.π i.1 • rowVec F i)=(fun _ => F.s) := funext h
  have hh := congrArg (point F) eq
  simp only [map_sum,map_smul,retr_row,constant F hnorm] at hh
  have hs := Real.sq_sqrt F.hs.le
  have hdiv : F.s/Real.sqrt F.s=Real.sqrt F.s := by rw [div_eq_iff (Real.sqrt_pos.mpr F.hs).ne']; nlinarith only [hs]
  simpa only [hdiv] using hh

noncomputable def massMean (F : Model k) (x : Site k → ℝ) := ∑ i : Site k,F.π i.1*x i

lemma inner_axis (F : Model k) (hnorm : (∑ i : Site k,F.π i.1)=1) (w : Space (Site k)) :
    Real.sqrt F.s*⟪w,axis F⟫=massMean F (readings F w) := by
  rw [← real_inner_smul_right,← mean F hnorm,inner_sum]; simp [massMean,readings,real_inner_smul_right]

lemma centered (F : Model k) (hnorm : (∑ i : Site k,F.π i.1)=1) (x : Site k → ℝ) {z B : ℝ}
    (hz : 0 < z) (hmin : ∀ l,z ≤ F.π l) (hB : 0 ≤ B) (hx : ∀ i,|x i-massMean F x| ≤ B) :
    ‖point F x-(massMean F x/Real.sqrt F.s) • axis F‖ ≤
      Real.sqrt (2*(4*((2*k+1:ℕ):ℝ)/(z^2*F.b/8)))*B := by
  let v := x-(fun _ => massMean F x)
  have eq : point F x-(massMean F x/Real.sqrt F.s) • axis F=point F v := by rw [← constant F hnorm,map_sub]
  rw [eq]
  let u := (circuit F).symm v
  have hgu : gram (wire F) (fun i : Site k => F.π i.1) F.s u=v := (circuit F).apply_symm_apply v
  apply bound _ _ _ _ _ (fun i => F.hp _) F.hs (wire_nn F) (wire_symm F) hnorm (by positivity [F.hb]) hB u
    (fun i j => SeparableLogisticConductance.path F u i j hz hmin)
  · rw [hgu]; exact hx
  · rw [hgu]; simp only [v,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hnorm,one_mul,massMean,sub_self]

end LongTails.Proofs.SeparableLogisticTimerRealise

namespace LongTails.Proofs.SeparableLogisticTimerCore

open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticCenteredStep
open LongTails.Proofs.SeparableLogisticCutEvolution
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticHaltRange
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticPriority

set_option exponentiation.threshold 8192

noncomputable def scale (H : ℝ) := 2^120*(1+Real.log H)^4

lemma scale_room {H : ℝ} (hH : 2^4096 ≤ H) :
    1 ≤ scale H ∧ (2:ℝ)^404*(scale H)^4 ≤ H := by
  have hp : 0 < H := by linarith only [hH]
  have hl : 1 ≤ Real.log H := (Real.le_log_iff_exp_le hp).mpr (by linarith only [Real.exp_one_lt_three,hH])
  have hp' := pow_le_pow_left₀ (show 0 ≤ 1+Real.log H by linarith) (show 1+Real.log H ≤ 2*Real.log H by linarith) 16
  have ht := Real.pow_div_factorial_le_exp _ (show 0 ≤ Real.log H/2 by linarith) 16
  have he : Real.exp (Real.log H/2)=Real.sqrt H := by
    apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
    rw [sq,← Real.exp_add,add_halves,Real.exp_log hp,Real.sq_sqrt hp.le]
  rw [he,div_pow] at ht
  rw [mul_pow] at hp'
  have hs : (2:ℝ)^1024 ≤ Real.sqrt H := (Real.le_sqrt (by positivity) hp.le).mpr (by norm_num at hH ⊢; linarith only [hH])
  have hb := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg H)
  rw [←sq,Real.sq_sqrt hp.le] at hb
  constructor
  · dsimp only [scale]; linarith only [one_le_pow₀ (show 1 ≤ 1+Real.log H by linarith) (n := 4)]
  · dsimp only [scale]; rw [mul_pow,←pow_mul]; norm_num1 at ht ⊢
    linarith only [hp',ht,hb,Real.sqrt_nonneg H]

lemma levels {H h : ℝ} (hH : 2^4096 ≤ H) (hh : H ≤ h) :
    ∃ k : ℕ,∃ M : ℝ,(k:ℝ) ≤ Real.log H ∧
      2^360*h/H ≤ M ∧ M ≤ 2^364*h/H ∧ size M (0 : Fin (k+1))=h/(2^40*scale H) ∧
      (96+(h/2^20)/size M (0 : Fin (k+1)))*(1/2:ℝ)^k ≤ 2^31 := by
  let d := scale H
  obtain ⟨hd,hroom⟩ := scale_room hH
  change 1 ≤ d at hd
  change 2^404*d^4 ≤ H at hroom
  have hd' : 0 < d := by linarith
  have pH : 0 < H := by linarith only [hH]
  have ph := pH.trans_le hh
  have hd4 : d ≤ d^4 := by
    simpa only [pow_succ d 3] using le_mul_of_one_le_left hd'.le (one_le_pow₀ hd (n := 3))
  have hstart : 1 ≤ H/(2^400*d) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hroom,hd4,hd])
  obtain ⟨k,h1,h2⟩ := exists_nat_pow_near hstart (by norm_num : (1:ℝ)<8)
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_lt_iff₀ (by positivity),pow_succ (8:ℝ)] at h2
  have h8 : (0:ℝ)<8^k := by positivity
  have hx := mul_le_mul_of_nonneg_left hd h8.le
  have hlog := Real.log_le_log h8 (show (8:ℝ)^k ≤ H by nlinarith only [h1,hx,h8.le])
  rw [Real.log_pow] at hlog
  have hlog8 : 1 ≤ Real.log 8 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith only [Real.exp_one_lt_three])
  let M := h/(2^40*d*8^k)
  have hw : size M (0 : Fin (k+1))=h/(2^40*d) := by dsimp [M,size]; field_simp
  have hd2 : d ≤ (2:ℝ)^k := by
    by_contra! hc
    have hc' := pow_lt_pow_left₀ hc (by positivity) (by decide : 3 ≠ 0)
    rw [pow_right_comm] at hc'
    norm_num1 at hc'
    nlinarith only [h2,hroom,mul_le_mul_of_nonneg_right hc'.le hd'.le,mul_nonneg h8.le hd'.le]
  refine ⟨k,M,by nlinarith only [hlog,mul_le_mul_of_nonneg_left hlog8 (Nat.cast_nonneg k)],?_,?_,hw,?_⟩
  · dsimp only [M]; rw [div_le_div_iff₀ pH (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h1 ph.le]
  · dsimp only [M]; rw [div_le_div_iff₀ (by positivity) pH]
    nlinarith only [mul_le_mul_of_nonneg_left h2.le ph.le,mul_nonneg ph.le (mul_nonneg hd'.le h8.le)]
  · rw [hw,show h/2^20/(h/(2^40*d))=2^20*d by field_simp]
    have h1' : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have heq : (2:ℝ)^k*(1/2:ℝ)^k=1 := by rw [←mul_pow]; norm_num
    nlinarith only [h1',mul_le_mul_of_nonneg_right hd2 (pow_nonneg (by norm_num : (0:ℝ)≤1/2) k),heq]

variable {k : ℕ}

lemma mean_floor (F : Model k) (x : Node F) (hπ : 1/20 ≤ F.π 0)
    (hn : ∀ i,0 ≤ score F x i) :
    F.b^2*F.w 0/2^17 ≤ ∑ i : Site k,F.π i.1*score F x i := by
  let a : Site k := if x.p=(0,false) then (0,true) else (0,false)
  have ha : a ≠ x.p := by dsimp only [a]; split <;> grind
  have h0 : a.1=0 := by dsimp only [a]; split <;> rfl
  have hw := x.state.warm a ha
  change F.b^2/4096*F.w a.1 ≤ x.Y a at hw
  have hofs : 0 ≤ offset (F.m a) (F.w a.1) := Real.log_nonneg ((one_le_div (mul_pos (by norm_num : (0:ℝ)<8) (F.wp a.1))).mpr (mass_room F a))
  have hs := Finset.single_le_sum (s := Finset.univ) (fun i _ => mul_nonneg (F.hp i.1).le (hn i)) (Finset.mem_univ a)
  have hlow : F.b^2/4096*F.w 0 ≤ score F x a := by rw [← h0]; dsimp only [score]; linarith
  have hπ' := mul_le_mul hπ hlow (by positivity [F.wp 0]) (F.hp 0).le
  rw [h0] at hs
  nlinarith only [hs,hπ',mul_nonneg (sq_nonneg F.b) (F.wp 0).le]

lemma margins (F : Model k) (x : ℕ → Node F) (T : ℕ) (D h : ℝ) (hD : 0 ≤ D)
    (hx : (x 0).Y=SeparableLogisticInitialCharge.start F D) (hm : ∀ t < T,Move F (x t) (x (t+1)))
    (hcap : ∀ i,F.m i ≤ h) (t : ℕ) (ht : t ≤ T) (i : Site k) :
    score F (x t) i ∈ Set.Icc 0 (h/4+Real.log h) := by
  have hofs : 0 ≤ offset (F.m i) (F.w i.1) := Real.log_nonneg ((one_le_div (mul_pos (by norm_num : (0:ℝ)<8) (F.wp i.1))).mpr (mass_room F i))
  have hp : 0 < h := (F.positive i).trans_le (hcap i)
  have hwl := weight F.env i.1
  change 8 ≤ F.w i.1 at hwl
  have hlog : offset (F.m i) (F.w i.1) ≤ Real.log h := by
    apply Real.log_le_log (div_pos (F.positive i) (by positivity))
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hcap i,mul_le_mul_of_nonneg_left hwl hp.le,hp.le]
  constructor
  · by_cases hzero : t=0
    · subst t; rw [score,hx,SeparableLogisticInitialCharge.start]; split <;> linarith [mul_nonneg F.hb.le (F.wp i.1).le]
    · simpa only [Nat.sub_add_cancel (show 1 ≤ t by omega)] using nonnegative F (x (t-1)) (x (t-1+1)) (hm _ (by omega)) i
  · have hh := amplitude_cap F (x t) i
    dsimp only [score]; linarith only [hh,hcap i,hlog]

end LongTails.Proofs.SeparableLogisticTimerCore

namespace LongTails.Proofs.SeparableLogisticTimerLift

open LongTails.Proofs.SeparableLogisticTimerRealise
open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticControlledTrace
open LongTails.Proofs.SeparableLogisticActiveLift
open LongTails.Proofs.SeparableLogisticPhysicalInverse
open LongTails.Proofs.SeparableLogisticIncidence
open scoped RealInnerProductSpace

variable {k : ℕ}

lemma range (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1) (x : Site k → ℝ) {B : ℝ}
    (hx : ∀ i,x i ∈ Set.Icc 0 B) :
    massMean F x ∈ Set.Icc 0 B ∧ ∀ i,|x i-massMean F x| ≤ B := by
  have h₁ : 0 ≤ massMean F x := Finset.sum_nonneg fun i _ => mul_nonneg (F.hp _).le (hx i).1
  have h₂ := Finset.sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (F.hp i.1).le
  rw [← Finset.sum_mul,hn,one_mul] at h₂
  have h₂ : massMean F x ≤ B := h₂
  exact ⟨⟨h₁,h₂⟩,fun i => abs_le.mpr ⟨by linarith only [(hx i).1,h₂],by linarith only [(hx i).2,h₁]⟩⟩

noncomputable def w (F : Model k) (v : Node F) := point F (score F v)

lemma scores (F : Model k) (v : Node F) (i : Site k) : ⟪w F v,rowVec F i⟫=score F v i :=
  congrFun (SeparableLogisticTimerRealise.prescribed F (score F v)) i

lemma dynamic (F : Model k) (x : ℕ → Node F) (T : ℕ) (hm : ∀ t < T,Move F (x t) (x (t+1))) (t : ℕ) (ht : t < T) :
    forward (rowVec F) F.m (w F (x (t+1)))=w F (x t) := by
  obtain ⟨y,hy,hstep⟩ := lift F x T hm
  have hread (i : ℕ) (hi : i ≤ T) : readings F (y i)=score F (x i) := funext (hy i hi)
  have he := congrArg (fun z => point F (readings F z)) (hstep t ht)
  have hq (j : Site k) : grad (rowVec F) F.m (y (t+1)) j=grad (rowVec F) F.m (w F (x (t+1))) j := by
    simp only [grad,hy (t+1) ht,scores]
  simp only [forward,map_add,map_sum,map_smul,retr_row,hread t ht.le,hread (t+1) ht,hq] at he
  exact he

lemma axial_step (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1)
    (x : ℕ → Node F) (T : ℕ) (hm : ∀ t < T,Move F (x t) (x (t+1))) (t : ℕ) (ht : t < T) :
    massMean F (score F (x (t+1))) ≤ massMean F (score F (x t)) := by
  have hv (i : ℕ) : massMean F (score F (x i))=Real.sqrt F.s*⟪w F (x i),axis F⟫ := by
    rw [inner_axis F hn,show readings F (w F (x i))=score F (x i) by funext j; exact scores ..]
  rw [hv,hv,← dynamic F x T hm t ht,forward,inner_add_left,sum_inner]
  have hsum : 0 ≤ ∑ j,⟪grad (rowVec F) F.m (w F (x (t+1))) j • rowVec F j,axis F⟫ := by
    apply Finset.sum_nonneg; intro i _
    rw [real_inner_smul_left,real_inner_comm,(projected F hn).2 i]
    exact mul_nonneg (mul_nonneg (F.positive _).le (Real.sigmoid_nonneg _)) (Real.sqrt_nonneg _)
  nlinarith only [mul_nonneg (Real.sqrt_nonneg F.s) hsum]

lemma axial_floor (F : Model k) (hn : (∑ i : Site k,F.π i.1)=1)
    (x : ℕ → Node F) (T : ℕ) (hm : ∀ t < T,Move F (x t) (x (t+1))) (t : ℕ) (ht : t ≤ T) :
    massMean F (score F (x T)) ≤ massMean F (score F (x t)) := by
  obtain ⟨n,hn'⟩ := Nat.exists_eq_add_of_le ht
  have aux : ∀ j,t+j ≤ T → massMean F (score F (x (t+j))) ≤ massMean F (score F (x t)) := by
    intro j; induction j with
    | zero => simp
    | succ j ih => intro h; exact (axial_step F hn x T hm (t+j) (by omega)).trans (ih (by omega))
  simpa only [← hn'] using aux n (by omega)

end LongTails.Proofs.SeparableLogisticTimerLift
