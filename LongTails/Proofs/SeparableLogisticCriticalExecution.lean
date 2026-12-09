import LongTails.Algorithms.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticCriticalRisk
import LongTails.Proofs.SeparableLogisticAngularScale
import LongTails.Proofs.SeparableLogisticCriticalGeometry
import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticCriticalGeometry
open LongTails.Proofs.SeparableLogisticCriticalPath
open LongTails.Proofs.SeparableLogisticCriticalHorizon
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticStable
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalExecution

lemma normalized {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ)
    (hmargin : 7/10 ≤ p.γ/p.R) {β h : ℝ} (hβ : β=1-2*(p.γ/p.R)^2) (T : ℕ)
    (bound : ∀ (G : Fin p.n → Fin p.n → ℝ) (z : ℕ → Fin p.n → ℝ) (A : Finset (Fin p.n)),
      (∀ i,-β/2 ≤ z 0 i) → (∀ i ∉ A,1/16 ≤ z 0 i) → (∀ j i,-β ≤ G j i) →
      (∀ j ∈ A,∀ i ∈ A,1/3 ≤ G j i) →
      (∀ t i,z (t+1) i=z t i+avg Finset.univ (fun j => probability h z t j*G j i)) →
      ∃ t ≤ T,avg Finset.univ (fun i => term (h*z t i)) ≤ p.ε) :
    ∃ j ≤ T+1,loss D.val ((step D.val (h/p.R^2))^[j] 0) ≤ p.ε := by
  classical
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  let N := (p.n : ℝ)
  let B := h/N
  let x := row D.val
  let G := fun j i => ⟪x j,x i⟫
  let z := fun (t : ℕ) i => ⟪point x B (t+1),x i⟫/N
  let c := fun _ : Fin p.n => N⁻¹
  have hc (i : Fin p.n) : 0 ≤ c i := (inv_pos.mpr hn).le
  have hs : ∑ i,c i=1 := by simp [c,N,ne_of_gt hn]
  let v := ∑ i,c i • x i
  have hz (i : Fin p.n) : z 0 i=⟪v,x i⟫/2 := by
    simp only [z,point,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add,
      sum_inner,real_inner_smul_left,v,c,← Finset.mul_sum]; field_simp
  let A := Finset.univ.filter (fun i => ⟪v,x i⟫ ≤ 1/8)
  have hA (i : Fin p.n) : i ∈ A ↔ ⟪v,x i⟫ ≤ 1/8 := by simp [A]
  have hpair (j i : Fin p.n) : -β ≤ G j i := by
    simpa only [hβ,neg_sub] using row_pair D hR hγ j i
  have init (i : Fin p.n) : -β/2 ≤ z 0 i := by
    rw [hz]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    change _ ≤ ⟪∑ j,c j • x j,x i⟫
    rw [sum_inner]; simp only [real_inner_smul_left]
    calc
      _ = ∑ j,c j*(-β) := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpair j i) (hc j)
  obtain ⟨t,ht,hgood⟩ := bound G z A init
    (fun i hi => by rw [hz]; linarith [lt_of_not_ge (fun h => hi ((hA i).mpr h))])
    hpair (fun j hj i hi => by
      have hw := weak_angles D hR hγ c hc hs j i (1/8) ((hA j).mp hj) ((hA i).mp hi)
      change _ ≤ G j i at hw
      nlinarith only [hw,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/10) hmargin 2])
    (fun t i => by
      dsimp only [z,point,avg,probability,G]
      rw [inner_add_left,sum_inner,add_div]
      simp only [real_inner_smul_left]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      congr 3; dsimp only [B,N]; ring)
  have hrow (i) : signed D.val i=p.R • x i := by simp [x,row,smul_smul,hR.ne']
  have heta : B*N/p.R^2=h/p.R^2 := by dsimp only [B]; rw [div_mul_cancel₀ _ hn.ne']
  refine ⟨t+1,by omega,?_⟩
  rw [← heta,path_scaled D.val x hR.ne' hrow]
  unfold loss
  simp_rw [score_scaled D.val x hR.ne' hrow]
  convert hgood using 1
  unfold avg
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change Real.log (1+Real.exp (-(B*⟪point x B (t+1),x i⟫)))=
    Real.log (1+Real.exp (-(h*(⟪point x B (t+1),x i⟫/N))))
  dsimp only [B]; ring_nf

lemma tuned {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ) (he : 0 < p.ε)
    (he' : p.ε < 1) (hmargin : 7*p.R ≤ 10*p.γ) (hangle : 2*p.γ^2 < p.R^2) :
    let β := 1-2*(p.γ/p.R)^2
    let T := ⌈4*(p.n : ℝ)*β⌉₊+4
    let h := LongTails.Algorithms.SeparableLogisticLossGD.criticalScale p.n p.ε T
    ∃ j ≤ T+2,loss D.val ((step D.val (h/p.R^2))^[j] 0) ≤ p.ε := by
  dsimp only
  let β := 1-2*(p.γ/p.R)^2
  let T := ⌈4*(p.n : ℝ)*β⌉₊+4
  let u := 1/(1000*(p.n : ℝ))
  let a := min (p.ε/100) (1/(1000*(p.n : ℝ)*((T : ℝ)+1)))
  let h := 1024*(1/a+1/p.ε^2)
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hn' : 1 ≤ (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hp : 0 < a := lt_min (by positivity) (by positivity)
  have hh : 0 < h := by dsimp only [h]; positivity
  have hη : 0 ≤ β := by
    dsimp only [β]; rw [div_pow,sub_nonneg,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ 1/1000 := by
    dsimp only [u]; rw [div_le_iff₀ (by positivity)]; linarith
  have ha : a ≤ p.ε/100 := min_le_left _ _
  have hau : ((T : ℝ)+1)*a ≤ u := by
    have hz := mul_le_mul_of_nonneg_left (min_le_right (p.ε/100) (1/(1000*(p.n : ℝ)*((T : ℝ)+1))))
      (show 0 ≤ (T : ℝ)+1 by positivity)
    apply hz.trans_eq; dsimp only [u]; field_simp
  have haexp : Real.exp (-(h/128)) ≤ a := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) hp]
    have haux : 1/a ≤ h/128 := by dsimp only [h]; nlinarith [one_div_pos.mpr hp,one_div_pos.mpr (sq_pos_of_pos he)]
    linarith [Real.add_one_le_exp (h/128),show 1/a=a⁻¹ from one_div _]
  have hf : Real.log (1/p.ε) ≤ h*min (1/128) (p.ε/8) := by
    rw [mul_min_of_nonneg _ _ hh.le,le_min_iff]
    have hl := Real.log_le_sub_one_of_pos (one_div_pos.mpr he)
    have h1 : 1/p.ε ≤ 1/p.ε^2 := by
      apply one_div_le_one_div_of_le (sq_pos_of_pos he)
      nlinarith [mul_le_mul_of_nonneg_right he'.le he.le]
    have h2 : 1/p.ε^2*p.ε=1/p.ε := by field_simp
    dsimp only [h]
    constructor <;> nlinarith [one_div_pos.mpr hp,mul_nonneg (one_div_pos.mpr hp).le he.le,one_div_pos.mpr he]
  have hT : 3*(p.n : ℝ)*β+6*(p.n : ℝ)*u+2 ≤ T := by
    have hnu : (p.n : ℝ)*u=1/1000 := by dsimp only [u]; field_simp
    dsimp only [T]; push_cast
    nlinarith [Nat.le_ceil (4*(p.n : ℝ)*β),mul_nonneg hn.le hη]
  have hm : 7/10 ≤ p.γ/p.R := (le_div_iff₀ hR).mpr (by linarith)
  have hβsmall : β ≤ 1/50 := by
    dsimp only [β]; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/10) hm 2]
  exact normalized D hR hγ hm rfl (T+1) (reaches he hη hβsmall hh hu hu' hp.le ha haexp hf T hT hau)

lemma angular {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ) (he : 0 < p.ε)
    (he' : p.ε < 1) (hmargin : 7*p.R ≤ 10*p.γ) (hangle : 2*p.γ^2 < p.R^2) :
    let β := 1-2*(p.γ/p.R)^2
    let d := max 1 (β*Real.log (2/p.ε))
    let T := ⌈2^24*β*d/p.ε⌉₊
    ∃ j ≤ T+1,loss D.val ((step D.val (2^14*d/β/p.R^2))^[j] 0) ≤ p.ε := by
  let β := 1-2*(p.γ/p.R)^2
  let d := max 1 (β*Real.log (2/p.ε))
  let T := ⌈2^24*β*d/p.ε⌉₊
  have hβ : 0 < β := by
    dsimp only [β]; rw [div_pow,sub_pos,← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith
  have hm : 7/10 ≤ p.γ/p.R := (le_div_iff₀ hR).mpr (by linarith)
  have hb : β ≤ 1/50 := by
    dsimp only [β]; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7/10) hm 2]
  obtain ⟨hh,hL,ha,hexa,hleak,hT,hTa⟩ := SeparableLogisticAngularScale.parameters he he'.le hβ (by linarith only [hb])
  exact normalized D hR hγ hm rfl T (SeparableLogisticCriticalRisk.reaches he hβ.le hb hh hL ha hexa hleak T hT hTa)

end LongTails.Proofs.SeparableLogisticCriticalExecution
