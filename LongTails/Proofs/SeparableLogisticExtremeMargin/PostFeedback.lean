import LongTails.Proofs.SeparableLogisticExtremeMargin.ColdDifference
import LongTails.Proofs.SeparableLogisticExtremeMargin.FamilySolve
import Mathlib.Topology.MetricSpace.Contracting

open LongTails.Proofs.SeparableLogisticSecants
open LongTails.Proofs.SeparableLogisticExtremeMargin.BurnOffsets
open scoped RealInnerProductSpace
namespace LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

noncomputable def error (x a b : ℝ) (odd : Bool) :=
  (remainder x (a+b)+(if odd then (-1:ℝ) else 1)*remainder x (a-b))/2

noncomputable def average (x a b : ℝ) (odd : Bool) :=
  (Real.sigmoid (x+a+b)+(if odd then (-1:ℝ) else 1)*Real.sigmoid (x+a-b))/2

lemma split (x a b : ℝ) (odd : Bool) : average x a b odd=
    (if odd then slope x*b else Real.sigmoid x+slope x*a)+error x a b odd := by
  cases odd
  · simpa [average,error] using mirror_exact x a b true
  · simpa [average,error] using mirror_exact x a b false

lemma error_zero (x : ℝ) (odd : Bool) : error x 0 0 odd=0 := by
  simp [error,remainder]

omit [Fintype I] in
lemma error_lip (X : I→ℝ) (a a' : I→ℝ) (b b' : ℝ) (odd : Bool) {R D : ℝ}
    (ha : ∀ i,|a i|≤R) (ha' : ∀ i,|a' i|≤R) (hb : |b|≤R) (hb' : |b'|≤R)
    (hR : 2*R≤1) (hD : ∀ i,|a i-a' i|+|b-b'|≤D) (i : I) :
    |error (X i) (a i) b odd-error (X i) (a' i) b' odd|≤slope (X i)*(2*Real.exp 1*R*D) := by
  have h₀ := le_trans (abs_nonneg b) hb
  let s := if odd then (-1:ℝ) else 1
  have hs : |s|≤1 := by cases odd <;> norm_num [s]
  apply (mirror_lip (x:=X i) (ha i) (ha' i) hb hb' hR s hs).trans
  have h := mul_le_mul_of_nonneg_left (hD i) (show 0≤Real.exp 1*slope (X i)*(2*R) by positivity [positive (X i)])
  linarith only [h]

lemma weighted {J : Type*} [Fintype J] (m C d : J→ℝ) (y : J→E) {K : ℝ}
    (hm : ∀ j,0≤m j) (_hc : ∀ j,0≤C j) (_hK : 0≤K) (hy : ∀ j,‖y j‖≤1)
    (he : ∀ j,|d j|≤C j*K) :
    |∑ j,m j*d j|≤(∑ j,m j*C j)*K ∧ ‖∑ j,(m j*d j) • y j‖≤(∑ j,m j*C j)*K := by
  have each (j) : |m j*d j|≤m j*C j*K := by
    rw [abs_mul,abs_of_nonneg (hm j),mul_assoc]
    exact mul_le_mul_of_nonneg_left (he j) (hm j)
  constructor
  · apply (Finset.abs_sum_le_sum_abs ..).trans
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => each j
  · apply (norm_sum_le ..).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum;intro j _
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hy j)).trans (each j)

lemma mirror_bounds (X m : I→ℝ) (a a' : I→ℝ) (y : I→E) (b b' : ℝ) (odd : Bool) {R D : ℝ}
    (hm : ∀ i,0≤m i) (hy : ∀ i,‖y i‖≤1) (ha : ∀ i,|a i|≤R) (ha' : ∀ i,|a' i|≤R)
    (hb : |b|≤R) (hb' : |b'|≤R) (hR : 2*R≤1) (hD' : 0≤D) (hD : ∀ i,|a i-a' i|+|b-b'|≤D) :
    let d := fun i => error (X i) (a i) b odd-error (X i) (a' i) b' odd
    let K := (∑ i,m i*slope (X i))*(2*Real.exp 1*R*D)
    |∑ i,m i*d i|≤K ∧ ‖∑ i,(m i*d i) • y i‖≤K := by
  have h₀ := le_trans (abs_nonneg b) hb
  exact weighted m (fun i => slope (X i)) _ y hm (fun i => (positive _).le) (by positivity)
    hy (error_lip X a a' b b' odd ha ha' hb hb' hR hD)

lemma antisymmetric_drive (D S r : ℕ→ℝ) (T : ℕ) {R : ℝ} (_h : 0≤R)
    (hh : ∀ t<T,3≤D t) (hr : ∀ t<T,|r t|≤R) (hi : |S 0|≤R)
    (hf : ∀ t<T,(1-D t)*S (t+1)=S t+r t) : ∀ t≤T,|S t|≤R := by
  intro t
  induction t with
  | zero => exact fun _ => hi
  | succ t ih =>
    intro ht
    have ht' : t<T := by omega
    have hl : 2≤|1-D t| := by rw [abs_of_nonpos (by linarith only [hh t ht'])];linarith only [hh t ht']
    have he := congrArg abs (hf t ht')
    rw [abs_mul] at he
    have h₂ := (abs_add_le (S t) (r t)).trans (add_le_add (ih (by omega)) (hr t ht'))
    nlinarith only [he,h₂,mul_le_mul_of_nonneg_right hl (abs_nonneg (S (t+1)))]

end LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

abbrev Channel (E : Type*) := (ℝ × E) × (Bool→ℝ)

noncomputable def shift (u : Channel E) (y : E) := -(u.1.1+⟪u.1.2,y⟫)

lemma readout (u v : Channel E) (y : E) (hy : ‖y‖≤1) (b : Bool) :
    |shift u y-shift v y|≤2*‖u-v‖ ∧ |u.2 b-v.2 b|≤‖u-v‖ := by
  have A : |u.1.1-v.1.1|≤‖u-v‖ := (norm_fst_le ((u-v).1)).trans (norm_fst_le (u-v))
  have z : ‖u.1.2-v.1.2‖≤‖u-v‖ := (norm_snd_le ((u-v).1)).trans (norm_fst_le (u-v))
  have Y := (abs_real_inner_le_norm (u.1.2-v.1.2) y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  have S : shift u y-shift v y= -((u.1.1-v.1.1)+⟪u.1.2-v.1.2,y⟫) := by unfold shift;rw [inner_sub_left];ring
  rw [S,abs_neg]
  have B := (norm_le_pi_norm (u.2-v.2) b).trans (norm_snd_le (u-v))
  exact ⟨by linarith only [abs_add_le (u.1.1-v.1.1) ⟪u.1.2-v.1.2,y⟫,A,Y,z],B⟩

noncomputable def bank (X m : I→ℝ) (y : I→E) (u : Channel E) (b mode : Bool) (i : I) :=
  m i*error (X i) (shift u (y i)) (u.2 b) mode

noncomputable def response (X m : I→ℝ) (y : I→E) (κ : ℝ) (u : Channel E) : Channel E :=
  let q := fun i => (bank X m y u true false i+bank X m y u false false i)/2
  ((∑ i,q i,∑ i,q i • y i), fun b => κ*∑ i,bank X m y u b true i)

lemma response_zero (X m : I→ℝ) (y : I→E) (κ : ℝ) : response X m y κ 0=0 := by
  simp [response,bank,shift,error_zero];rfl

lemma channel_bound (X m : I→ℝ) (y : I→E) (κ : ℝ) (u v : Channel E) {r h : ℝ}
    (hr : 4*r≤1) (hu : ‖u‖≤r) (hv : ‖v‖≤r) (hm : ∀ i,0≤m i) (hy : ∀ i,‖y i‖≤1)
    (hκ : |κ|≤1) (hh : (∑ i,m i*slope (X i))≤h) :
    ‖response X m y κ u-response X m y κ v‖≤h*(12*Real.exp 1*r*‖u-v‖) := by
  let C := h*(12*Real.exp 1*r*‖u-v‖)
  have rp : 0≤r := (norm_nonneg u).trans hu
  have hp : 0≤h := (Finset.sum_nonneg (fun i _ => mul_nonneg (hm i) (positive _).le)).trans hh
  have cp : 0≤C := by dsimp only [C];positivity
  have pre (w : Channel E) (hw : ‖w‖≤r) (i : I) (b) :
      |shift w (y i)|≤2*r ∧ |w.2 b|≤2*r := by
    have H := readout w 0 (y i) (hy i) b
    simp [shift] at H ⊢
    constructor <;> linarith only [H.1,H.2,hw,rp]
  have bound (b mode : Bool) :
      |∑ i,(bank X m y u b mode i-bank X m y v b mode i)|≤C ∧
      ‖∑ i,(bank X m y u b mode i-bank X m y v b mode i) • y i‖≤C := by
    let a := fun i => shift u (y i)
    let a' := fun i => shift v (y i)
    have H := mirror_bounds X m a a' y (u.2 b) (v.2 b) mode hm hy (fun i => (pre u hu i b).1)
      (fun i => (pre v hv i b).1) (show |u.2 b|≤2*r from by
       have H := (norm_le_pi_norm u.2 b).trans (norm_snd_le u);change |u.2 b|≤_ at H;linarith)
      (show |v.2 b|≤2*r from by
       have H := (norm_le_pi_norm v.2 b).trans (norm_snd_le v);change |v.2 b|≤_ at H;linarith)
      (by linarith) (show 0≤3*‖u-v‖ by positivity) (fun i => by
       have H := readout u v (y i) (hy i) b;linarith only [H.1,H.2])
    have cap : (∑ i,m i*slope (X i))*(2*Real.exp 1*(2*r)*(3*‖u-v‖))≤C := by
      dsimp only [C]
      nlinarith only [mul_le_mul_of_nonneg_right hh (show 0≤12*Real.exp 1*r*‖u-v‖ by positivity)]
    simp only [bank,←mul_sub]
    exact ⟨H.1.trans cap,H.2.trans cap⟩
  let a := fun b => ∑ i,(bank X m y u b false i-bank X m y v b false i)
  let w := fun b => ∑ i,(bank X m y u b false i-bank X m y v b false i) • y i
  have er (i) : (bank X m y u true false i+bank X m y u false false i)/2-
      (bank X m y v true false i+bank X m y v false false i)/2=
      (1/2:ℝ)*(bank X m y u true false i-bank X m y v true false i)+
      (1/2:ℝ)*(bank X m y u false false i-bank X m y v false false i) := by ring
  have raw : (response X m y κ u-response X m y κ v).1.1=(1/2)*a true+(1/2)*a false := by
    change (∑ i,_)-(∑ i,_) = _
    rw [←Finset.sum_sub_distrib];simp_rw [er];rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have center : (response X m y κ u-response X m y κ v).1.2=(1/2:ℝ) • w true+(1/2:ℝ) • w false := by
    change (∑ i, _ • y i)-(∑ i, _ • y i) = _
    rw [←Finset.sum_sub_distrib];simp_rw [←sub_smul,er,add_smul,mul_smul];rw [Finset.sum_add_distrib,←Finset.smul_sum,←Finset.smul_sum]
  apply norm_prod_le_iff.mpr
  constructor
  · apply norm_prod_le_iff.mpr
    constructor
    · rw [raw,Real.norm_eq_abs]
      have H := abs_add_le ((1/2)*a true) ((1/2)*a false)
      rw [abs_mul,abs_mul] at H
      norm_num at H
      linarith only [H,(bound true false).1,(bound false false).1]
    · rw [center]
      have H := norm_add_le ((1/2:ℝ) • w true) ((1/2:ℝ) • w false)
      rw [norm_smul,norm_smul,Real.norm_eq_abs] at H
      norm_num at H
      linarith only [H,(bound true false).2,(bound false false).2]
  · apply (pi_norm_le_iff_of_nonneg cp).mpr
    intro b
    change |κ*(∑ i,bank X m y u b true i)- κ*(∑ i,bank X m y v b true i)|≤C
    rw [←mul_sub,←Finset.sum_sub_distrib,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hκ).trans (bound b true).1

end LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

noncomputable def weight (s : ℝ) (u : Channel E) : Channel E := ((s*u.1.1,u.1.2),u.2)

noncomputable def combined (X m : I→ℝ) (y : I→E) (u : Channel E) (i : I) :=
  m i*((average (X i) (shift u (y i)) (u.2 true) false+average (X i) (shift u (y i)) (u.2 false) false)/2-Real.sigmoid (X i))

noncomputable def jacobian (X m : I→ℝ) (y : I→E) (s κ : ℝ) (u : Channel E) : Channel E :=
  let j := fun i => (m i*slope (X i))*shift u (y i)
  ((u.1.1+s*∑ i,j i, u.1.2+∑ i,j i • y i),
    fun b => (1-κ*(∑ i,m i*slope (X i)))*u.2 b)

noncomputable def forward (X m : I→ℝ) (y : I→E) (s κ : ℝ) (u : Channel E) : Channel E :=
  ((u.1.1+s*∑ i,combined X m y u i, u.1.2+∑ i,combined X m y u i • y i),
    fun b => u.2 b-κ*∑ i,m i*average (X i) (shift u (y i)) (u.2 b) true)

lemma exact_step (X m : I→ℝ) (y : I→E) (s κ : ℝ) (u : Channel E) :
    forward X m y s κ u=jacobian X m y s κ u+weight s (response X m y (-κ) u) := by
  let j := fun i => (m i*slope (X i))*shift u (y i)
  let r := fun i => (bank X m y u true false i+bank X m y u false false i)/2
  have comb (i) : combined X m y u i=j i+r i := by
    simp only [combined,split,Bool.false_eq_true,ite_false,j,r,bank];ring
  have odd (b : Bool) (i) : m i*average (X i) (shift u (y i)) (u.2 b) true=
      (m i*slope (X i))*u.2 b+bank X m y u b true i := by
    simp only [split,ite_true,bank];ring
  apply Prod.ext
  · apply Prod.ext
    · change u.1.1+s*∑ i,combined X m y u i=(u.1.1+s*∑ i,j i)+s*∑ i,r i
      simp_rw [comb];rw [Finset.sum_add_distrib];ring
    · change u.1.2+∑ i,combined X m y u i • y i=(u.1.2+∑ i,j i • y i)+∑ i,r i • y i
      simp_rw [comb,add_smul];rw [Finset.sum_add_distrib];abel
  · funext b
    change u.2 b-κ*(∑ i,m i*average (X i) (shift u (y i)) (u.2 b) true)=
      (1-κ*(∑ i,m i*slope (X i)))*u.2 b+(-κ)*(∑ i,bank X m y u b true i)
    simp_rw [odd];rw [Finset.sum_add_distrib,←Finset.sum_mul];ring

end LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def inject (s : ℝ) : Channel E→ₗ[ℝ]Channel E where
  toFun u := ((s*u.1.1,u.1.2),u.2)
  map_add' x y := by apply Prod.ext <;> first | rfl | apply Prod.ext <;> first | rfl | exact mul_add ..
  map_smul' c x := by apply Prod.ext <;> first | rfl | apply Prod.ext <;> first | rfl | exact mul_left_comm ..

noncomputable def inverse (J : (ℝ × E)→ₗ[ℝ](ℝ × E)) (d : ℝ) : Channel E→ₗ[ℝ]Channel E where
  toFun u := (J u.1,d • u.2)
  map_add' u v := by apply Prod.ext;exact map_add J _ _;exact smul_add ..
  map_smul' c u := by apply Prod.ext;exact map_smul J _ _;exact smul_comm d c _

noncomputable def peek (T t : ℕ) : (Fin T→Channel E)→ₗ[ℝ]Channel E :=
  if ht : t<T then LinearMap.proj ⟨t,ht⟩ else 0

noncomputable def path (T : ℕ) (s : ℝ) (J : ℕ→(ℝ × E)→ₗ[ℝ](ℝ × E)) (d : ℕ→ℝ) :
    ℕ→(Fin T→Channel E)→ₗ[ℝ]Channel E
  | 0 => 0
  | t+1 => (inverse (J t) (d t)).comp ((path T s J d t)+(inject s).comp (peek T t))

noncomputable def linearDrive {T : ℕ} (s : ℝ) (J : ℕ→(ℝ × E)→ₗ[ℝ](ℝ × E)) (d : ℕ→ℝ) :
    (Fin T→Channel E)→ₗ[ℝ](Fin (T+1)→Channel E) :=
  LinearMap.pi fun t => path T s J d t.val

lemma start {T : ℕ} (s : ℝ) (J : ℕ→(ℝ × E)→ₗ[ℝ](ℝ × E)) (d : ℕ→ℝ) (f : Fin T→Channel E) :
    linearDrive s J d f 0=0 := rfl

lemma recurrence {T : ℕ} (s : ℝ) (J : ℕ→(ℝ × E)→ₗ[ℝ](ℝ × E)) (d : ℕ→ℝ) (f : Fin T→Channel E) (t : Fin T) :
    linearDrive s J d f t.succ = inverse (J t) (d t) (linearDrive s J d f t.castSucc + weight s (f t)) := by
  change (path T s J d (t.val+1)) f = inverse (J t) (d t) ((path T s J d t.val) f+inject s (f t))
  simp only [path,LinearMap.comp_apply,LinearMap.add_apply,peek,dite_eq_left t.isLt,LinearMap.proj_apply]

end LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
lemma weight_sub (s : ℝ) (p q : Channel E) : weight s (p-q)=weight s p-weight s q := by
  apply Prod.ext
  · apply Prod.ext
    · exact mul_sub ..
    · rfl
  · rfl

lemma forced {T : ℕ} (X : Fin T→I→ℝ) (m : I→ℝ) (y : I→E) (s κ h K r : ℝ)
    (L : (Fin T→Channel E)→ₗ[ℝ](Fin (T+1)→Channel E))
    (hu : ∀ f,(L f) 0=0) (hrec : ∀ f t,jacobian (X t) m y s κ (L f t.succ)=L f t.castSucc+weight s (f t))
    (hb : ∀ f,‖L f‖≤K*‖f‖) (hK : 0≤K) (hh : 0≤h) (hr : 0≤r) (hr' : 4*r≤1)
    (hclose : K*(12*Real.exp 1*h*r)≤1/2) (hm : ∀ i,0≤m i) (hy : ∀ i,‖y i‖≤1)
    (hκ : |κ|≤1) (hcap : ∀ t,(∑ i,m i*slope (X t i))≤h)
    (e : Fin T→Channel E) (he : K*‖e‖≤r/2) :
    ∃ u : Fin (T+1)→Channel E,‖u‖≤r ∧ u 0=0 ∧
      ∀ t : Fin T,forward (X t) m y s κ (u t.succ)=u t.castSucc+weight s (e t) := by
  let R := fun (u : Fin (T+1)→Channel E) (t : Fin T) => response (X t) m y (-κ) (u t.succ)
  have R0 : R 0=0 := by funext t;exact response_zero ..
  have lip (u v : Fin (T+1)→Channel E) (hu : ‖u‖≤r) (hv : ‖v‖≤r) :
      ‖R u-R v‖≤(12*Real.exp 1*h*r)*‖u-v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro t
    have H := channel_bound (X t) m y (-κ) (u t.succ) (v t.succ) hr'
      ((norm_le_pi_norm u _).trans hu) ((norm_le_pi_norm v _).trans hv) hm hy (by simpa using hκ) (hcap t)
    have ht := norm_le_pi_norm (u-v) t.succ
    change ‖u t.succ-v t.succ‖ ≤ ‖u-v‖ at ht
    calc _ ≤ h*(12*Real.exp 1*r*‖u t.succ-v t.succ‖) := H
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ht (show 0≤12*Real.exp 1*h*r by positivity)]
  obtain ⟨u,hh,hf⟩ := LongTails.Proofs.SeparableLogisticExtremeMargin.FixedMain.solve L R e hK hr hclose hb R0 he lip
  refine ⟨u,hh,hf ▸ hu _,fun t => ?_⟩
  have e' := hrec (e-R u) t
  rw [←hf] at e'
  rw [exact_step,e']
  change u t.castSucc+weight s (e t-R u t)+weight s (R u t)=_
  rw [weight_sub];abel

end LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
open LongTails.Proofs.SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]

lemma feedback {T : ℕ} (X : Fin T→I→ℝ) (m : I→ℝ) (y : I→E) (s κ h K r : ℝ)
    (L : (Fin T→Channel E)→ₗ[ℝ](Fin (T+1)→Channel E))
    (hu : ∀ f,(L f) 0=0) (hrec : ∀ f t,jacobian (X t) m y s κ (L f t.succ)=L f t.castSucc+weight s (f t))
    (hb : ∀ f,‖L f‖≤K*‖f‖) (hK : 0≤K) (hh : 0≤h) (hr : 0≤r) (hr' : 4*r≤1)
    (d : ℝ) (hclose : K*(12*Real.exp 1*h*r+d)≤1/2) (hm : ∀ i,0≤m i) (hy : ∀ i,‖y i‖≤1)
    (hκ : |κ|≤1) (hcap : ∀ t,(∑ i,m i*slope (X t i))≤h)
    (e : (Fin (T+1)→Channel E)→Fin T→Channel E) (he : K*‖e 0‖≤r/2)
    (hlip : ∀ u v,‖u‖≤r → ‖v‖≤r → ‖e u-e v‖≤d*‖u-v‖) :
    ∃ u : Fin (T+1)→Channel E,‖u‖≤r ∧ u 0=0 ∧
      ∀ t : Fin T,forward (X t) m y s κ (u t.succ)=u t.castSucc+weight s (e u t) := by
  let R := fun (u : Fin (T+1)→Channel E) (t : Fin T) => response (X t) m y (-κ) (u t.succ)
  have R0 : R 0=0 := by funext t;exact response_zero ..
  have lip (u v : Fin (T+1)→Channel E) (hu : ‖u‖≤r) (hv : ‖v‖≤r) :
      ‖R u-R v‖≤(12*Real.exp 1*h*r)*‖u-v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro t
    have H := channel_bound (X t) m y (-κ) (u t.succ) (v t.succ) hr'
      ((norm_le_pi_norm u _).trans hu) ((norm_le_pi_norm v _).trans hv) hm hy (by simpa using hκ) (hcap t)
    have ht := norm_le_pi_norm (u-v) t.succ
    change ‖u t.succ-v t.succ‖ ≤ ‖u-v‖ at ht
    calc _ ≤ h*(12*Real.exp 1*r*‖u t.succ-v t.succ‖) := H
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ht (show 0≤12*Real.exp 1*h*r by positivity)]
  let G := fun u => R u-(e u-e 0)
  have G₀ : G 0=0 := by simp only [G,R0,sub_self]
  have G_lip (u v) (hu : ‖u‖≤r) (hv : ‖v‖≤r) :
      ‖G u-G v‖≤(12*Real.exp 1*h*r+d)*‖u-v‖ := by
    rw [show G u-G v=(R u-R v)-(e u-e v) by dsimp only [G];abel,add_mul]
    exact (norm_sub_le ..).trans (add_le_add (lip u v hu hv) (hlip u v hu hv))
  obtain ⟨u,hur,hf⟩ := LongTails.Proofs.SeparableLogisticExtremeMargin.FixedMain.solve L G (e 0) hK hr hclose hb G₀ he G_lip
  have eq : e 0-G u=e u-R u := by dsimp only [G];abel
  rw [eq] at hf
  refine ⟨u,hur,hf ▸ hu _,fun t => ?_⟩
  have e' := hrec (e u-R u) t
  rw [←hf] at e'
  rw [exact_step,e']
  change u t.castSucc+weight s (e u t-R u t)+weight s (R u t)=_
  rw [weight_sub];abel

end LongTails.Proofs.SeparableLogisticExtremeMargin.MainNonlinear
