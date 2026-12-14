import LongTails.Proofs.SeparableLogisticCenteredInverse
import LongTails.Proofs.SeparableLogisticRelayGeometry
import LongTails.Proofs.SeparableLogisticRelayEnvironment

namespace LongTails.Proofs.SeparableLogisticTailFlux

open LongTails.Proofs.SeparableLogisticGramInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def boundary (K : ι → ι → ℝ) (π : ι → ℝ) (S : Finset ι) (j : ι) : ℝ :=
  ∑ i ∈ S,π i*K i j

lemma weightedStep (K : ι → ι → ℝ) (π a q v : ι → ℝ) (S : Finset ι) {s : ℝ}
    (hdiag : ∀ i,K i i=0) (hbalance : ∀ j,(∑ i,π i*K i j)=π j*a j-s) :
    (∑ i ∈ S,π i*(v i-a i*q i+off K q i)) =
      (∑ i ∈ S,π i*v i)+(∑ j ∈ Sᶜ,boundary K π S j*q j)-
      ∑ j ∈ S,(s+boundary K π Sᶜ j)*q j := by
  have hall (i : ι) : off K q i=∑ j,K i j*q j := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),hdiag,zero_mul,add_zero]; rfl
  have hg (i j : ι) : π i*(K i j*q j)=(π i*K i j)*q j := (mul_assoc ..).symm
  have hcross : (∑ i ∈ S,π i*off K q i)=∑ j,boundary K π S j*q j := by
    simp_rw [hall,Finset.mul_sum,hg]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _; rw [boundary,Finset.sum_mul]
  have hc (j : ι) : boundary K π S j+boundary K π Sᶜ j=π j*a j-s :=
    (Finset.sum_add_sum_compl S _).trans (hbalance j)
  have hd (j : ι) : boundary K π S j*q j-π j*(a j*q j)= -((s+boundary K π Sᶜ j)*q j) := by
    nlinarith only [congrArg (fun x : ℝ => x*q j) (hc j)]
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [hcross,← Finset.sum_add_sum_compl S (fun j => boundary K π S j*q j)]
  have heq : (∑ j ∈ S,boundary K π S j*q j)-(∑ j ∈ S,π j*(a j*q j))= -(∑ j ∈ S,(s+boundary K π Sᶜ j)*q j) := by
    rw [← Finset.sum_sub_distrib]; simp_rw [hd,Finset.sum_neg_distrib]
  linarith only [heq]

lemma step (K : ι → ι → ℝ) (π q v : ι → ℝ) (S : Finset ι) {s : ℝ}
    (hdiag : ∀ i,K i i=0) (hbalance : ∀ j,(∑ i,π i*K i j)=π j-s) :
    (∑ i ∈ S,π i*(v i-q i+off K q i)) =
      (∑ i ∈ S,π i*v i)+(∑ j ∈ Sᶜ,boundary K π S j*q j)-
      ∑ j ∈ S,(s+boundary K π Sᶜ j)*q j := by
  simpa only [one_mul] using weightedStep K π (fun _ => 1) q v S hdiag
    (by simpa only [mul_one] using hbalance)

lemma decrease (K : ι → ι → ℝ) (π q v : ι → ℝ) (S : Finset ι) {s : ℝ}
    (hK : ∀ i j,0 ≤ K i j) (hπ : ∀ i,0 ≤ π i) (hq : ∀ i,0 ≤ q i) (hs : 0 ≤ s)
    (hdiag : ∀ i,K i i=0) (hbalance : ∀ j,(∑ i,π i*K i j)=π j-s)
    (a : ι) (ha : a ∈ S) (hghost : (∑ j ∈ Sᶜ,boundary K π S j*q j) ≤ boundary K π Sᶜ a*q a/2) :
    (∑ i ∈ S,π i*(v i-q i+off K q i))+boundary K π Sᶜ a*q a/2 ≤ ∑ i ∈ S,π i*v i := by
  have hb (j : ι) : 0 ≤ boundary K π Sᶜ j := Finset.sum_nonneg (fun i _ => mul_nonneg (hπ i) (hK i j))
  have h := Finset.single_le_sum (f := fun j => (s+boundary K π Sᶜ j)*q j)
    (fun j _ => mul_nonneg (add_nonneg hs (hb j)) (hq j)) ha
  rw [step K π q v S hdiag hbalance]
  nlinarith only [h,hghost,mul_nonneg hs (hq a)]

lemma full (K : ι → ι → ℝ) (π q v : ι → ℝ) {s : ℝ}
    (hdiag : ∀ i,K i i=0) (hbalance : ∀ j,(∑ i,π i*K i j)=π j-s) :
    (∑ i,π i*(v i-q i+off K q i))=(∑ i,π i*v i)-s*∑ i,q i := by
  simpa [boundary,Finset.mul_sum] using step K π q v Finset.univ hdiag hbalance

end LongTails.Proofs.SeparableLogisticTailFlux

namespace LongTails.Proofs.SeparableLogisticTailExchange

open LongTails.Proofs.SeparableLogisticTailFlux
open LongTails.Proofs.SeparableLogisticGramInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma incoming (S : Finset ι) (K : ι → ι → ℝ) (π w q : ι → ℝ) (b : ℝ)
    (hcross : ∀ i ∈ S, ∀ j ∉ S, K i j = b*w i/w j) :
    (∑ j ∈ Sᶜ, boundary K π S j*q j) =
      b*(∑ i ∈ S, π i*w i)*(∑ j ∈ Sᶜ, q j/w j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have col : boundary K π S j = b*(∑ i ∈ S,π i*w i)/w j := by
    unfold boundary
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcross i hi j (Finset.mem_compl.mp hj)]
    ring
  rw [col]; ring

lemma inflow (S : Finset ι) (K : ι → ι → ℝ) (π w q : ι → ℝ) {b δ M : ℝ}
    (hb : 0 ≤ b) (hπ : ∀ i,0 ≤ π i) (hw : ∀ i,0 < w i)
    (hcross : ∀ i ∈ S,∀ j ∉ S,K i j=b*w i/w j)
    (hq : ∀ j ∉ S,q j ≤ δ*M^2/w j) :
    (∑ j ∈ Sᶜ,boundary K π S j*q j) ≤
      b*(∑ i ∈ S,π i*w i)*(δ*M^2)*(∑ j ∈ Sᶜ,1/(w j)^2) := by
  rw [incoming S K π w q b hcross,mul_assoc (b*_)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb (Finset.sum_nonneg fun i _ => mul_nonneg (hπ i) (hw i).le))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc
    q j/w j ≤ (δ*M^2/w j)/w j := div_le_div_of_nonneg_right (hq j (Finset.mem_compl.mp hj)) (hw j).le
    _ = _ := by ring

lemma outside (S : Finset ι) (K : ι → ι → ℝ) (π w q v : ι → ℝ) {s b : ℝ}
    (a : ι) (ha : a ∉ S) (hK : ∀ i j,0 ≤ K i j) (hπ : ∀ i,0 ≤ π i) (hw : ∀ i,0 < w i)
    (hq : ∀ j,0 ≤ q j) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hdiag : ∀ i,K i i=0) (hbal : ∀ j,(∑ i,π i*K i j)=π j-s)
    (hcross : ∀ i ∈ S,∀ j ∉ S,K i j=b*w i/w j)
    (hghost : (∑ j ∈ Sᶜ.erase a,q j/w j) ≤ 1) :
    (∑ i ∈ S,π i*(v i-q i+off K q i)) ≤
      (∑ i ∈ S,π i*v i)+b*(∑ i ∈ S,π i*w i)*(1+q a/w a) := by
  let W := ∑ i ∈ S,π i*w i
  have hW : 0 ≤ W := Finset.sum_nonneg (fun i _ => mul_nonneg (hπ i) (hw i).le)
  have hin : (∑ j ∈ Sᶜ,boundary K π S j*q j) ≤ b*W*(1+q a/w a) := by
    rw [incoming S K π w q b hcross]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb hW)
    rw [← Finset.sum_erase_add Sᶜ _ (Finset.mem_compl.mpr ha)]
    linarith only [hghost]
  have hpos : 0 ≤ ∑ j ∈ S,(s+boundary K π Sᶜ j)*q j := by
    apply Finset.sum_nonneg; intro j _
    exact mul_nonneg (add_nonneg hs (Finset.sum_nonneg (fun i _ => mul_nonneg (hπ i) (hK i j)))) (hq j)
  rw [step K π q v S hdiag hbal]
  dsimp only [W] at hin
  linarith only [hin,hpos]

lemma inside {P W V U w q M b d : ℝ} (hW : 0 < W) (hV : 0 < V) (hw : 0 < w)
    (hb : 0 < b) (hM : 0 ≤ M) (hM' : M ≤ w) (hd : 0 ≤ d)
    (hP' : P ≤ 96*V*(W/8)) (hbias : 0 ≤ U) (hU : V ≤ 8*U)
    (hq : b*w/8 ≤ q) (hsmall : d ≤ b/8192) :
    b*P*(d*M^2)*(4/W^2) ≤ (b*U*w/W)*q/2 := by
  have h₁ := mul_le_mul_of_nonneg_right hU hW.le
  have h₂ : P*d ≤ U*W*b/64 := by
    have hh := mul_le_mul hP' hsmall hd (by positivity : 0 ≤ 96*V*(W/8))
    nlinarith only [hh,mul_le_mul_of_nonneg_right h₁ hb.le,mul_nonneg (mul_nonneg hbias hW.le) hb.le]
  have hh := mul_le_mul_of_nonneg_right h₂ (sq_nonneg M)
  have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM hM' 2) (mul_nonneg (mul_nonneg hbias hW.le) hb.le)
  have h₃ := mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg hbias hW.le) hw.le)
  have he : b*P*(d*M^2)*(4/W^2) ≤ (b*U*w/W)*q/2 ↔ 8*P*d*M^2 ≤ U*W*w*q := by
    field_simp [(sq_pos_of_pos hW),hW,hb]; ring_nf
  apply he.mpr
  nlinarith only [hh,hs,h₃]

end LongTails.Proofs.SeparableLogisticTailExchange

namespace LongTails.Proofs.SeparableLogisticWarmTransition

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticWarmKick
open LongTails.Proofs.SeparableLogisticCenteredStep

variable {k : ℕ}

noncomputable def cold (f : Environment k) (i : Site k) : ℝ := 1/(f.w i.1)^8

noncomputable def drift (f : Environment k) (i : Site k) : ℝ :=
  f.b^2*f.M^2/(16*f.w i.1)

lemma cold_bounds (f : Environment k) (i : Site k) :
    0 ≤ cold f i ∧ cold f i ≤ 1/64 ∧ 2*cold f i ≤ drift f i := by
  have hw := weight f i.1
  have hp : 0 < f.w i.1 := by linarith
  have hm : 1 ≤ f.w i.1^7 := one_le_pow₀ (by linarith)
  have hw2 : 64 ≤ f.w i.1^8 := by
    calc
      _ ≤ (8:ℝ)^8 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hw 8
  have hM := mul_le_mul_of_nonneg_right f.amplitudeFloor (by linarith [f.floor] : 0 ≤ f.M)
  unfold cold drift
  refine ⟨by positivity,(div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith),?_⟩
  rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity),pow_succ (f.w i.1) 7]
  have h₂ : 32 ≤ f.b^2*f.M^2 := by nlinarith only [hM,f.floor]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ f.b^2*f.M^2)) hp.le,mul_le_mul_of_nonneg_right h₂ hp.le]

lemma rise (f : Environment k) {Y : Site k → ℝ} {a : Site k} (ha : f.b*f.w a.1/4 ≤ Y a)
    (i : Site k) (hi : i ≠ a) : drift f i ≤ f.K i a*Y a/4 :=
  pass f.beta (by linarith [f.floor]) (f.base _) (f.base _) ha (f.cross i a hi)

lemma advance_state (f : Environment k) {Y : Site k → ℝ} {p a : Site k} {r : ℝ}
    (s : State f Y p r) (h : Pick f.w Y p a) (hcap : 2*Y a ≤ f.m a/2) :
    ∃ q : Site k → ℝ,Y a/2 ≤ q a ∧ q a ≤ 2*Y a ∧ (∀ i ≠ a,0 ≤ q i ∧ q i ≤ cold f i) ∧
      (∀ i,q i=f.m i*Real.sigmoid (-(offset (f.m i) (f.w i.1)+reverseStep f.K Y q i))) ∧
      State f (reverseStep f.K Y q) a (q a) ∧
      ∀ i,i ≠ a → i ≠ p → Y i+drift f i ≤ reverseStep f.K Y q i := by
  have ha := amplitude f s h
  have hw (i : Site k) : 1 ≤ f.w i.1 := by linarith [weight f i.1]
  have h₁ := mul_le_mul_of_nonneg_right f.small (mul_nonneg f.beta.le (by linarith [hw a] : 0 ≤ f.w a.1))
  have hY : 32 ≤ Y a := by nlinarith only [h₁,ha,f.room a.1]
  have hrep (i : Site k) (hi : i ≠ a) :
      f.b^2/4096*f.w i.1 ≤ Y i-cold f i+f.K i a*Y a/4 := by
    by_cases hp : i=p
    · subst i
      linarith only [repair f s h,(cold_bounds f p).2.1]
    · linarith only [s.warm i hp,rise f ha i hi,(cold_bounds f i).2.2,(cold_bounds f i).1]
  have hc (i : Site k) (hi : i ≠ a) :
      8*f.w i.1*Real.exp (-(Y i-cold f i+f.K i a*(Y a/2))) ≤ cold f i := by
    have hK := mul_nonneg (f.kernel i a) (by linarith : 0 ≤ Y a)
    have hh := Real.exp_le_exp.mpr (show -(Y i-cold f i+f.K i a*(Y a/2)) ≤ -(f.b^2/4096*f.w i.1) by
      linarith only [hrep i hi,hK])
    exact (mul_le_mul_of_nonneg_left hh (by linarith [hw i])).trans
      (cold_tail (by positivity [f.beta]) (weight f i.1) (f.scale _))
  obtain ⟨q,hl,hu,hn,hq,hr,hoff⟩ := exact_step f.K f.m (fun i => f.w i.1) Y (cold f) a
    f.kernel f.sum f.mass hw (fun i => (cold_bounds f i).1) (fun i => (cold_bounds f i).2.1)
    hY hcap ((f.hot _).trans ha) hc
  have hqa : 0 < q a := by linarith
  have hqcap := hu.trans hcap
  have hgain (i : Site k) : f.K i a*(Y a/2) ≤ f.K i a*q a :=
    mul_le_mul_of_nonneg_left hl (f.kernel i a)
  have hseed (i : Site k) (hi : i ≠ a) : f.K i a*q a/2 ≤ reverseStep f.K Y q i := by
    have hh := hrep i hi
    have hpos : 0 ≤ f.b^2/4096*f.w i.1 :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (by linarith [hw i])
    linarith only [hh,hpos,hgain i,hoff i hi]
  have hincr (i : Site k) (hi : i ≠ a) (hp : i ≠ p) : Y i+drift f i ≤ reverseStep f.K Y q i := by
    linarith only [hoff i hi,rise f ha i hi,hgain i,(cold_bounds f i).2.2,(cold_bounds f i).1]
  refine ⟨q,hl,hu,hn,hq,⟨by linarith,?_,?_,?_,hseed,?_⟩,hincr⟩
  · rw [hr]; exact residual (f.mass _) (hw _) hqa hqcap
  · rw [hr,reset (f.mass _) (by linarith [hw a]) hqa hqcap]
    have hq1 : 0 ≤ 1-q a/f.m a := sub_nonneg.mpr ((div_le_one (f.mass _)).mpr (by linarith [f.mass a]))
    have hlog := Real.log_nonpos hq1 (by linarith [div_nonneg hqa.le (f.mass a).le] : 1-q a/f.m a ≤ 1)
    have hx := Real.log_le_sub_one_of_pos (div_pos (by linarith [hw a] : 0 < 8*f.w a.1) hqa)
    have hquot : 8*f.w a.1/q a ≤ f.w a.1 := (div_le_iff₀ hqa).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right (show 8 ≤ q a by linarith) (by linarith [hw a] : 0 ≤ f.w a.1)])
    linarith only [hlog,hx,hquot]
  · intro i hi
    have hK := mul_nonneg (f.kernel i a) (by linarith : 0 ≤ Y a)
    linarith only [hrep i hi,hgain i,hK,hoff i hi]
  · intro i hi
    have hn' : i ≠ a := fun he => by subst i; omega
    cases h with
    | ready hh _ =>
      have hwa : f.w a.1 ≤ Y a := hh.1
      have hmul := mul_le_mul_of_nonneg_left (show f.w a.1/2 ≤ q a by linarith) (f.kernel i a)
      linarith only [hseed i hn',hmul,f.upward i a hi]
    | relay hd _ =>
      have hp : p.1.val < i.1.val := by omega
      have hne : i ≠ p := fun he => by subst i; omega
      linarith only [s.frontier i hp,hincr i hn' hne,(cold_bounds f i).2.2,(cold_bounds f i).1]

end LongTails.Proofs.SeparableLogisticWarmTransition

namespace LongTails.Proofs.SeparableLogisticLevelCut

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticLevelGram
open LongTails.Proofs.SeparableLogisticDistanceKernel
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticWarmState
open LongTails.Proofs.SeparableLogisticCenteredStep

variable {k : ℕ}

def tail (l : Fin (k+1)) := Finset.univ.filter (fun i : Site k => l ≤ i.1)

lemma mem (l : Fin (k+1)) (a : Site k) : a ∈ tail l ↔ l ≤ a.1 := by simp [tail]

lemma factor (π : Fin (k+1) → ℝ) (s b : ℝ) {M : ℝ} (hM : 0 < M)
    (l : Fin (k+1)) (i : Site k) (hi : i ∈ tail l) (j : Site k) (hj : j ∉ tail l) :
    cross π s b i j=b*size M i.1/size M j.1 := by
  have hji := (lt_of_not_ge (fun h => hj ((mem _ _).mpr h))).trans_le ((mem _ _).mp hi)
  rw [cross,ite_eq_right (ne_of_gt hji),decay_symm,weight_ratio hM _ _ hji.le,mul_div_assoc]

lemma total (l : Fin (k+1)) (π : Fin (k+1) → ℝ) (v : Site k → ℝ) :
    (∑ i ∈ tail l,π i.1*v i)=∑ j ∈ Finset.univ.filter (fun j => l ≤ j),π j*(v (j,true)+v (j,false)) := by
  rw [tail,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_filter]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : l ≤ j <;> simp [h,mul_add,add_comm]

lemma terminal_cap (f : Environment k) {Y : Site k → ℝ} {p : Site k} {r : ℝ}
    (s : State f Y p r) (π : Fin (k+1) → ℝ) (hp : ∀ i,0 ≤ π i) (a : Site k) :
    π a.1*Y a ≤ 2*∑ i ∈ tail a.1,π i.1*Y i ∧ 0 ≤ ∑ i ∈ tail a.1,π i.1*Y i := by
  have hn (j : Fin (k+1)) : 0 ≤ π j*(Y (j,true)+Y (j,false)) :=
    mul_nonneg (hp j) ((cap f s (j,true)).2)
  rw [total]
  have hi : a.1 ∈ Finset.univ.filter (fun j : Fin (k+1) => a.1 ≤ j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_rfl⟩
  have hh := Finset.single_le_sum (fun j _ => hn j) hi
  obtain ⟨i,z⟩ := a
  have hbound := mul_le_mul_of_nonneg_left (cap f s (i,z)).1 (hp i)
  cases z <;> simp only [mate,Bool.not_true,Bool.not_false] at hbound <;>
    exact ⟨by linarith only [hh,hbound],Finset.sum_nonneg fun j _ => hn j⟩

lemma weight_total (l : Fin (k+1)) {M : ℝ} (hM : 0 < M) (π : Fin (k+1) → ℝ)
    (hp : ∀ i,0 ≤ π i) (hr : ∀ i j : Fin (k+1),π j ≤ 2*((sep i j:ℕ)+1:ℝ)^2*π i) :
    (∑ i ∈ tail l,π i.1*size M i.1) ≤ 96*π l*size M l := by
  have hwp := hM.trans_le (minimum_size hM.le l)
  rw [total]
  let S := Finset.univ.filter (fun j : Fin (k+1) => l ≤ j)
  have he (j : Fin (k+1)) (hj : j ∈ S) : π j*(size M j+size M j)=(π j*decay l j)*(2*size M l) := by
    rw [weight_ratio hM l j (Finset.mem_filter.mp hj).2]; field_simp; ring
  rw [Finset.sum_congr rfl he,← Finset.sum_mul]
  have h := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun j _ _ => mul_nonneg (hp j) (show 0 ≤ decay l j by dsimp only [decay]; positivity))).trans (weighted k π hp hr l)
  exact (mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 2*size M l)).trans_eq (by ring)

lemma regular_cap (l : Fin (k+1)) (π : Fin (k+1) → ℝ) (w : Fin (k+1) → ℝ)
    (v : Site k → ℝ) (a : Site k) (ha : regular w v a) (hl : a.1 < l) (hp : ∀ i,0 ≤ π i) :
    (∑ i ∈ tail l,π i.1*v i) ≤ ∑ i ∈ tail l,π i.1*w i.1 := by
  apply Finset.sum_le_sum; intro i hi
  apply mul_le_mul_of_nonneg_left _ (hp _)
  by_contra! h
  have hh := ha.2 i h.le
  have hli := (mem _ _).mp hi
  exact (not_le_of_gt (hl.trans_le hli)) hh

end LongTails.Proofs.SeparableLogisticLevelCut

namespace LongTails.Proofs.SeparableLogisticCutInflux

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticLevelGram
open LongTails.Proofs.SeparableLogisticDistanceKernel
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticTailFlux
open LongTails.Proofs.SeparableLogisticTailExchange

variable {k : ℕ}

lemma all_decay (l : Fin (k+1)) : (∑ i : Site k,decay l i.1) ≤ 96 := by
  have h : (∑ j : Fin (k+1),decay l j) ≤ 48 := by
    simpa using weighted k (fun _ => (1:ℝ)) (fun _ => by norm_num) (fun i j => by
      nlinarith [sq_nonneg ((sep i j:ℕ):ℝ),Nat.cast_nonneg (sep i j) (α := ℝ)]) l
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  linarith

lemma inv_sum (l : Fin (k+1)) (U : Finset (Site k)) (hu : ∀ j ∈ U,j.1 ≤ l)
    {M : ℝ} (hM : 0 < M) : (∑ j ∈ U,1/(size M j.1)^2) ≤ 96/(size M l)^2 := by
  have hp (i : Fin (k+1)) : 0 < size M i := hM.trans_le (minimum_size hM.le i)
  have hh (j : Site k) (hj : j ∈ U) : 1/(size M j.1)^2 ≤ decay l j.1/(size M l)^2 := by
    rw [decay_symm,weight_ratio hM _ _ (hu j hj)]
    have hlarge : size M l ≤ size M j.1 := by
      rw [compare_size M _ _ (hu j hj)]
      exact le_mul_of_one_le_right (hp _).le (one_le_pow₀ (by norm_num))
    rw [div_div,div_le_div_iff₀ (pow_pos (hp j.1) 2) (mul_pos (hp j.1) (pow_pos (hp l) 2))]
    nlinarith only [mul_le_mul_of_nonneg_left hlarge (mul_nonneg (hp j.1).le (hp l).le)]
  have h := Finset.sum_le_sum hh
  rw [← Finset.sum_div] at h
  exact h.trans (div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    (fun j _ _ => show 0 ≤ decay l j.1 by dsimp only [decay]; positivity)).trans (all_decay l)) (sq_nonneg _))

lemma ghost_out (l : Fin (k+1)) (a : Site k) (q : Site k → ℝ) {M : ℝ}
    (hM : 10 ≤ M) (hq : ∀ j ≠ a,q j ≤ 1/(size M j.1)^8) :
    (∑ j ∈ (tail l)ᶜ.erase a,q j/size M j.1) ≤ 1 := by
  let u : Fin (k+1) := Fin.last k
  have hw (j : Fin (k+1)) : 10 ≤ size M j := hM.trans (minimum_size (by linarith) j)
  have hh := inv_sum u ((tail l)ᶜ.erase a) (fun j _ => Fin.le_last _) (by linarith : 0 < M)
  have h := Finset.sum_le_sum (s := (tail l)ᶜ.erase a) (fun j hj => show q j/size M j.1 ≤ 1/(size M j.1)^2 by
    let w := size M j.1
    have hp : 0 < w := by linarith [hw j.1]
    change q j/w ≤ 1/w^2
    apply (div_le_div_of_nonneg_right (hq j (Finset.mem_erase.mp hj).1) hp.le).trans
    change (1/w^8)/w ≤ _
    rw [div_div,← pow_succ]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith [hw j.1] : 1 ≤ w) (by decide)))
  exact h.trans (hh.trans ((div_le_one (by positivity [hw u])).mpr (by nlinarith [hw u,sq_nonneg (size M u-10)])))

lemma cold_size {M b w : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hM : 8 ≤ M)
    (hfl : 2^20 ≤ b^2*M) (hw : M ≤ w) :
    1/w^8 ≤ (b/(8192*24))*M^2/w := by
  have hp : 0 < w := by linarith
  have hpM : 0 < M := by linarith
  have hsmall := mul_le_mul_of_nonneg_right hb' (mul_nonneg hb.le hpM.le)
  have h₁ : (8192*24:ℝ) ≤ b*M^2 := by
    nlinarith only [hfl,hsmall,mul_le_mul_of_nonneg_left (show 1 ≤ M by linarith) (mul_nonneg hb.le hpM.le)]
  have hpow : 1 ≤ w^7 := one_le_pow₀ (by linarith)
  rw [div_le_div_iff₀ (pow_pos hp 8) hp,pow_succ w 7]
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (mul_nonneg hb.le (sq_nonneg M))) hp.le,mul_le_mul_of_nonneg_right h₁ hp.le]

end LongTails.Proofs.SeparableLogisticCutInflux

namespace LongTails.Proofs.SeparableLogisticCutEvolution

open LongTails.Proofs.SeparableLogisticPriority
open LongTails.Proofs.SeparableLogisticLevelGram
open LongTails.Proofs.SeparableLogisticDistanceKernel
open LongTails.Proofs.SeparableLogisticGeometricSites
open LongTails.Proofs.SeparableLogisticLevelCut
open LongTails.Proofs.SeparableLogisticCutInflux
open LongTails.Proofs.SeparableLogisticTailFlux
open LongTails.Proofs.SeparableLogisticTailExchange
open LongTails.Proofs.SeparableLogisticCenteredStep

variable {k : ℕ}

noncomputable def potential (π w : Fin (k+1) → ℝ) (v : Site k → ℝ) (l : Fin (k+1)) :=
  (∑ i ∈ tail l,π i.1*v i)/(π l*w l)

structure Frame (k : ℕ) where
  M : ℝ
  s : ℝ
  b : ℝ
  π : Fin (k+1) → ℝ
  hp : ∀ i,0 < π i
  ratio : ∀ i j : Fin (k+1),π j ≤ 2*((sep i j:ℕ)+1:ℝ)^2*π i
  hb : 0 < b
  small : b ≤ 1/512
  hM : 10 ≤ M
  floor : 2^20 ≤ b^2*M
  scale : 1024 ≤ (b^2/4096)^2*M
  hs : 0 < s
  intrinsic : ∀ i,s ≤ π i/4

noncomputable abbrev Frame.w (F : Frame k) := size (k := k) F.M
noncomputable abbrev Frame.K (F : Frame k) := cross F.π F.s F.b

lemma Frame.wp (F : Frame k) (l : Fin (k+1)) : 0 < F.w l :=
  lt_of_lt_of_le (by linarith [F.hM]) (minimum_size (by linarith [F.hM]) l)

lemma Frame.nonneg (F : Frame k) (i j : Site k) : 0 ≤ F.K i j :=
  (environment F.π (fun _ => 1) F.hb F.small (by linarith [F.hM]) F.floor F.scale F.hs.le
    (fun _ => by norm_num) F.hp F.ratio F.intrinsic).kernel i j

lemma Frame.bal (F : Frame k) (j : Site k) : (∑ i : Site k,F.π i.1*F.K i j)=F.π j.1-F.s := by
  have hh (i : Site k) : F.K i j=F.K j i := symmetric ..
  simp_rw [hh]
  exact balance F.π F.hp j

lemma export_outside (F : Frame k) (q v : Site k → ℝ) (a : Site k) (l : Fin (k+1))
    (ha : a.1 < l) (hn : ∀ j,0 ≤ q j) (hq : ∀ j ≠ a,q j ≤ 1/(F.w j.1)^8) :
    potential F.π F.w (reverseStep F.K v q) l ≤ potential F.π F.w v l+
      96*F.b*(1+q a/F.w a.1) := by
  have hm : 0 < F.M := by linarith [F.hM]
  have hin : a ∉ tail l := fun h => (not_le_of_gt ha) ((mem l a).mp h)
  have he := outside (tail l) F.K (fun i => F.π i.1) (fun i => F.w i.1) q v a hin F.nonneg
    (fun i => (F.hp i.1).le) (fun i => F.wp i.1) hn F.hs.le F.hb.le (diagonal F.π F.s F.b) F.bal
    (factor F.π F.s F.b hm l) (ghost_out l a q F.hM hq)
  have hh := weight_total l hm F.π (fun i => (F.hp i).le) F.ratio
  have hr : 0 ≤ F.b*(1+q a/F.w a.1) := mul_nonneg F.hb.le (add_nonneg zero_le_one (div_nonneg (hn a) (F.wp a.1).le))
  dsimp only [potential,reverseStep]
  change (∑ i ∈ tail l,F.π i.1*F.w i.1) ≤ 96*F.π l*F.w l at hh
  have hden := mul_pos (F.hp l) (F.wp l)
  rw [div_add' _ _ _ hden.ne',div_le_div_iff_of_pos_right hden]
  nlinarith only [he,mul_le_mul_of_nonneg_right hh hr]

lemma export_inside (F : Frame k) (q v : Site k → ℝ) (a : Site k) (l : Fin (k+1))
    (ha : l ≤ a.1) (hl : 0 < l.val) (hn : ∀ j,0 ≤ q j) (hq : ∀ j ≠ a,q j ≤ 1/(F.w j.1)^8)
    (hamp : F.b*F.w a.1/8 ≤ q a) :
    potential F.π F.w (reverseStep F.K v q) l+
      (if l=a.1 then F.b/128*(q a/F.w a.1) else 0) ≤ potential F.π F.w v l := by
  let u : Fin (k+1) := ⟨l.val-1,by have := l.isLt; omega⟩
  have hu : u.val+1=l.val := by dsimp only [u]; omega
  have hul : u < l := by change u.val < l.val; omega
  have hs (j : Site k) (hj : j ∉ tail l) : j.1 ≤ u := by
    have hh : j.1 < l := lt_of_not_ge (fun h => hj ((mem l j).mpr h))
    change j.1.val ≤ u.val; change j.1.val < l.val at hh; omega
  have hm : 0 < F.M := by linarith [F.hM]
  have hsum := inv_sum u (tail l)ᶜ (fun j hj => hs j (Finset.mem_compl.mp hj)) hm
  have hweight := weight_total l hm F.π (fun i => (F.hp i).le) F.ratio
  have hW : F.w u=8*F.w l := by
    rw [Frame.w,compare_size F.M u l hul.le,show l.val-u.val=1 by omega,pow_one,mul_comm]
  have hratio : F.π l ≤ 8*F.π u := by
    have hh := F.ratio u l
    have hd : sep u l=1 := by dsimp only [sep]; omega
    norm_num [hd] at hh; linarith
  have hmass (j : Site k) (hj : j ∉ tail l) :
      q j ≤ F.b/(8192*24)*F.M^2/F.w j.1 :=
    (hq j (fun h => hj (h ▸ (mem l a).mpr ha))).trans (cold_size F.hb (by linarith [F.small])
      (by linarith [F.hM]) F.floor (minimum_size hm.le j.1))
  have hflux := inflow (tail l) F.K (fun i => F.π i.1) (fun i => F.w i.1) q F.hb.le
    (fun i => (F.hp i.1).le) (fun i => F.wp i.1)
    (factor F.π F.s F.b hm l) hmass
  let P := ∑ i ∈ tail l,F.π i.1*F.w i.1
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => mul_nonneg (F.hp _).le (F.wp _).le
  have hprec := inside (W := F.w u) (V := F.π l) (U := F.π u) (w := F.w a.1)
    (P := P) (q := q a) (d := F.b/8192) (F.wp _) (F.hp _) (F.wp _) F.hb hm.le
    (minimum_size hm.le _) (by linarith [F.hb]) (by rw [hW]; simpa using hweight)
    (F.hp _).le hratio hamp le_rfl
  have hsu : 0 ≤ F.b*P*(F.b/(8192*24)*F.M^2) := by positivity [F.hb]
  have hex : (∑ j ∈ (tail l)ᶜ,boundary F.K (fun i => F.π i.1) (tail l) j*q j) ≤
      (F.b*F.π u*F.w a.1/F.w u)*q a/2 := by
    apply hflux.trans
    change F.b*P*_*_ ≤ _
    apply (mul_le_mul_of_nonneg_left hsum hsu).trans
    convert hprec using 1; ring
  have hnot : (u,true) ∈ (tail l)ᶜ := Finset.mem_compl.mpr (fun h => (not_le_of_gt hul) ((mem _ _).mp h))
  have hbnd := Finset.single_le_sum (s := (tail l)ᶜ) (f := fun j : Site k => F.π j.1*F.K j a)
    (fun j _ => mul_nonneg (F.hp _).le (F.nonneg _ _)) hnot
  have hfac := factor F.π F.s F.b hm l a ((mem l a).mpr ha) (u,true) (Finset.mem_compl.mp hnot)
  have hsym := symmetric F.π F.s F.b (u,true) a
  change F.K a (u,true)=F.b*F.w a.1/F.w u at hfac
  change F.K (u,true) a=F.K a (u,true) at hsym
  rw [hsym,hfac] at hbnd
  change F.π u*(F.b*F.w a.1/F.w u) ≤ boundary F.K (fun i => F.π i.1) (tail l)ᶜ a at hbnd
  have hghost := hex.trans (show _ ≤ boundary F.K (fun i => F.π i.1) (tail l)ᶜ a*q a/2 by
    rw [show F.b*F.π u*F.w a.1/F.w u=F.π u*(F.b*F.w a.1/F.w u) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbnd (hn a)) (by norm_num))
  have hdec := decrease F.K (fun i => F.π i.1) q v (tail l) F.nonneg (fun i => (F.hp _).le)
    hn F.hs.le (diagonal F.π F.s F.b) F.bal a ((mem l a).mpr ha) hghost
  let L := ∑ i ∈ tail l,F.π i.1*reverseStep F.K v q i
  let V := ∑ i ∈ tail l,F.π i.1*v i
  change L+_*_/2 ≤ V at hdec
  change L/(F.π l*F.w l)+_ ≤ V/(F.π l*F.w l)
  have hden := mul_pos (F.hp l) (F.wp l)
  by_cases he : l=a.1
  · rw [ite_eq_left he,div_add',div_le_div_iff_of_pos_right hden] <;> try exact hden.ne'
    rw [← he] at hbnd ⊢
    rw [hW] at hbnd
    have heq : F.b*F.w l/(8*F.w l)=F.b/8 := by field_simp [(F.wp l).ne']
    rw [heq] at hbnd
    have heq' : F.b/128*(q a/F.w l)*(F.π l*F.w l)=F.b*F.π l*q a/128 := by field_simp [(F.wp l).ne']
    nlinarith only [hdec,mul_le_mul_of_nonneg_right hbnd (hn a),
      mul_le_mul_of_nonneg_right hratio (mul_nonneg F.hb.le (hn a)),heq']
  · rw [ite_eq_right he,add_zero,div_le_div_iff_of_pos_right hden]
    have hn' : 0 ≤ boundary F.K (fun i => F.π i.1) (tail l)ᶜ a := Finset.sum_nonneg fun j _ =>
      mul_nonneg (F.hp _).le (F.nonneg _ _)
    linarith only [hdec,mul_nonneg hn' (hn a)]

lemma zero_tail : tail (0 : Fin (k+1))=Finset.univ :=
  Finset.eq_univ_of_forall (fun _i => (mem _ _).mpr (Fin.zero_le _))

lemma nonincrease (F : Frame k) (q v : Site k → ℝ) (a : Site k) (l : Fin (k+1))
    (ha : l ≤ a.1) (hn : ∀ j,0 ≤ q j) (hq : ∀ j ≠ a,q j ≤ 1/(F.w j.1)^8)
    (hamp : F.b*F.w a.1/8 ≤ q a) :
    potential F.π F.w (reverseStep F.K v q) l ≤ potential F.π F.w v l := by
  by_cases hl : l.val=0
  · have hzero : l=0 := Fin.ext hl
    rw [hzero,potential,potential,zero_tail,div_le_div_iff_of_pos_right (mul_pos (F.hp _) (F.wp _))]
    change (∑ i : Site k,F.π i.1*(v i-q i+SeparableLogisticGramInverse.off F.K q i)) ≤ _
    rw [full F.K (fun i => F.π i.1) q v (diagonal F.π F.s F.b) F.bal]
    simpa only [sub_le_self_iff] using mul_nonneg F.hs.le (Finset.sum_nonneg (fun i _ => hn i))
  · have hh := export_inside F q v a l ha (by omega) hn hq hamp
    split at hh
    · linarith only [hh,mul_nonneg (show 0 ≤ F.b/128 by linarith [F.hb]) (div_nonneg (hn a) (F.wp a.1).le)]
    · simpa using hh

end LongTails.Proofs.SeparableLogisticCutEvolution
