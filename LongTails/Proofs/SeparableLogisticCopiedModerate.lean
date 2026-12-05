import LongTails.Proofs.SeparableLogisticCopiedData
import LongTails.Proofs.SeparableLogisticSimplexFrame

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticSimplexFrame
open LongTails.Proofs.SeparableLogisticSimplexParameters
open LongTails.Proofs.SeparableLogisticCopiedHelper
open LongTails.Proofs.SeparableLogisticCopiedData
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCopiedModerate

lemma exp_chord {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : Real.exp y ≤ 1+3*y := by
  have hhalf := Real.exp_bound_div_one_sub_of_interval (x := y/2) (by linarith) (by linarith)
  have hpos : 0 < 1-y/2 := by linarith
  have he : Real.exp y = Real.exp (y/2)*Real.exp (y/2) := by rw [← Real.exp_add]; ring_nf
  have hsq : Real.exp y ≤ (1/(1-y/2))*(1/(1-y/2)) := by
    rw [he]; exact mul_le_mul hhalf hhalf (Real.exp_pos _).le (by positivity)
  apply hsq.trans
  rw [div_mul_div_comm,one_mul,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1),mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

lemma score_jump {B s Y Y' : ℝ} (hB : 0 < B) (hs' : s ≤ 1)
    (hY : Y' ≤ Y+B*(s*Real.sigmoid (-Y))) :
    Real.exp Y' ≤ max (Real.exp Y+3*B) (B*Real.exp B) ∧
      (B ≤ Real.exp Y → Real.exp Y' ≤ Real.exp Y+3*B) := by
  have hσ : Real.sigmoid (-Y) ≤ Real.exp (-Y) := sigmoid_neg_le_exp Y
  have hσ0 := Real.sigmoid_nonneg (-Y)
  have hσ1 := Real.sigmoid_le_one (-Y)
  have hmono : Real.exp Y' ≤ Real.exp (Y+B*Real.sigmoid (-Y)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hs' hσ0,mul_nonneg hB.le
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hs' hσ0))]
  have hbig (h : B ≤ Real.exp Y) : Real.exp Y' ≤ Real.exp Y+3*B := by
    have hy1 : B*Real.sigmoid (-Y) ≤ 1 := by
      have hh : B*Real.exp (-Y) ≤ 1 := by
        rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]; exact h
      nlinarith [mul_le_mul_of_nonneg_left hσ hB.le]
    have hc := exp_chord (mul_nonneg hB.le hσ0) hy1
    have hprod : Real.exp Y*Real.sigmoid (-Y) ≤ 1 := by
      have hh : Real.exp Y*Real.exp (-Y) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [mul_le_mul_of_nonneg_left hσ (Real.exp_pos Y).le]
    calc
      _ ≤ Real.exp Y*Real.exp (B*Real.sigmoid (-Y)) := by rw [← Real.exp_add]; exact hmono
      _ ≤ Real.exp Y*(1+3*(B*Real.sigmoid (-Y))) :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 3*B by positivity)]
  refine ⟨?_,hbig⟩
  by_cases h : B ≤ Real.exp Y
  · exact (hbig h).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ Real.exp (Y+B) := hmono.trans (Real.exp_le_exp.mpr (by nlinarith))
      _ = Real.exp Y*Real.exp B := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge h) (Real.exp_pos _).le

lemma slow_small {B s : ℝ} (hB : 0 < B) (hs' : s ≤ 1) (x : ℕ → ℝ)
    (hx0 : x 0 ≤ 1) (hx : ∀ t, x (t+1) ≤ x t+s*Real.sigmoid (-(B*x t))) (t : ℕ) :
    Real.exp (B*x t) ≤ 1+B*Real.exp B+3*B*t := by
  induction t with
  | zero =>
    have h := Real.exp_le_exp.mpr (show B*x 0 ≤ B by nlinarith)
    have hb := Real.add_one_le_exp B
    have hmon : Real.exp B ≤ 1+B*Real.exp B := by
      have hinv : Real.exp B*Real.exp (-B) = 1 := by rw [← Real.exp_add]; simp
      have hneg := Real.add_one_le_exp (-B)
      nlinarith [Real.exp_pos B,Real.exp_pos (-B)]
    simpa using h.trans hmon
  | succ t ih =>
    have hstep := (score_jump (Y := B*x t) (Y' := B*x (t+1)) hB hs'
      (by nlinarith [hx t])).1
    have hpos : 0 ≤ B*Real.exp B := by positivity
    push_cast
    rcases le_max_iff.mp hstep with h | h
    · linarith
    · nlinarith [mul_nonneg hB.le (Nat.cast_nonneg t : (0:ℝ) ≤ t)]

lemma potential {B s τ c₁ c₂ : ℝ} (x k : ℕ → ℝ) (hC : c₁*τ ≤ s*c₂)
    (hx : ∀ t, x (t+1) = x t+s*Real.sigmoid (-(B*x t))-τ*Real.sigmoid (-(B*k t)))
    (hk : ∀ t, k (t+1) = k t-c₁*Real.sigmoid (-(B*x t))+c₂*Real.sigmoid (-(B*k t)))
    (t : ℕ) : s*k 0+c₁*x 0 ≤ s*k t+c₁*x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hx,hk]
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (Real.sigmoid_nonneg (-(B*k t)))]

lemma slow_large {B s τ c₁ c₂ : ℝ} (T : ℕ) (hB : 0 < B) (hs : 0 < s) (hs' : s ≤ 1)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ s) (hc : 0 ≤ c₁) (hC : c₁*τ ≤ s*c₂) (x k : ℕ → ℝ)
    (hx0 : x 0 = Real.log (1+B)/B)
    (hx : ∀ t, x (t+1) = x t+s*Real.sigmoid (-(B*x t))-τ*Real.sigmoid (-(B*k t)))
    (hk : ∀ t, k (t+1) = k t-c₁*Real.sigmoid (-(B*x t))+c₂*Real.sigmoid (-(B*k t)))
    (hroom : (s+c₁)*Real.log (1+B+3*B*T) ≤ s*(B*k 0)) (t : ℕ) (ht : t ≤ T) :
    x 0 ≤ x t ∧ Real.exp (B*x t) ≤ 1+B+3*B*t := by
  have hB0 : B*x 0 = Real.log (1+B) := by rw [hx0]; field_simp
  have hx0' : 0 ≤ x 0 := by
    rw [hx0]; exact div_nonneg (Real.log_nonneg (by linarith)) hB.le
  induction t with
  | zero =>
    refine ⟨le_rfl,?_⟩
    rw [hB0,Real.exp_log (by linarith)]; simp
  | succ t ih =>
    obtain ⟨hlow,hup⟩ := ih (by omega)
    have htT : (t : ℝ) ≤ T := by exact_mod_cast (by omega : t ≤ T)
    have hpot := potential x k hC hx hk t
    have hΛ : B*x t ≤ Real.log (1+B+3*B*T) := by
      rw [← Real.log_exp (B*x t)]
      apply Real.log_le_log (Real.exp_pos _)
      nlinarith [mul_le_mul_of_nonneg_left htT hB.le]
    have hkx : x t ≤ k t := by
      have h1 : s*(B*x t) ≤ s*(B*k t) := by
        have hh : s*(B*k 0)+c₁*(B*x 0) ≤ s*(B*k t)+c₁*(B*x t) := by
          nlinarith [mul_le_mul_of_nonneg_left hpot hB.le]
        nlinarith [mul_le_mul_of_nonneg_left hΛ hc,mul_le_mul_of_nonneg_left hΛ hs.le,
          mul_nonneg hc (mul_nonneg hB.le hx0')]
      have h2 := le_of_mul_le_mul_left h1 hs
      exact le_of_mul_le_mul_left h2 hB
    have hσ : Real.sigmoid (-(B*k t)) ≤ Real.sigmoid (-(B*x t)) :=
      Real.sigmoid_monotone (by nlinarith [mul_le_mul_of_nonneg_left hkx hB.le])
    have hσ0 := Real.sigmoid_nonneg (-(B*k t))
    have hσx := Real.sigmoid_nonneg (-(B*x t))
    have hinc : x t ≤ x (t+1) := by
      rw [hx]
      nlinarith [mul_le_mul_of_nonneg_left hσ hτ,mul_le_mul_of_nonneg_right hτ' hσx]
    refine ⟨hlow.trans hinc,?_⟩
    have hbase : B ≤ Real.exp (B*x t) := by
      have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlow hB.le)
      rw [hB0,Real.exp_log (by linarith)] at h
      linarith
    have hj := (score_jump (Y := B*x t) (Y' := B*x (t+1)) hB hs' (by
      rw [hx]; nlinarith [mul_nonneg hB.le (mul_nonneg hτ hσ0)])).2 hbase
    push_cast
    linarith

noncomputable def pair (B s τ c₁ c₂ x₀ k₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀,k₀)
  | t+1 =>
    let w := pair B s τ c₁ c₂ x₀ k₀ t
    (w.1+s*Real.sigmoid (-(B*w.1))-τ*Real.sigmoid (-(B*w.2)),
      w.2-c₁*Real.sigmoid (-(B*w.1))+c₂*Real.sigmoid (-(B*w.2)))

set_option maxHeartbeats 1600000 in
lemma symmetric {p : Params} {r N : ℕ} (hn : r+N=(p.n : ℕ)) (hr : 2 ≤ r) (hN : r ≤ N)
    {s a g θ B : ℝ} (hg : 0 < g) (ha : 0 ≤ a) (hs : 0 < s) (he : s=1-((r : ℝ)-1)*a)
    (hρ : 0 < s-(r : ℝ)*g^2)
    (hfit : g^2+(r : ℝ)*(g^2+s/(N : ℝ))^2/(s-(r : ℝ)*g^2) ≤ 1)
    (hθ : 0 ≤ θ) (hθ' : 2*θ ≤ s) (hθN : θ ≤ (N : ℝ)*g^2)
    (hγ : p.R*g=p.γ) (hR : 0 < p.R) :
    ∃ (I : Instance p) (x k : ℕ → ℝ) (c₁ c₂ : ℝ), x 0 = θ ∧ (N : ℝ)*g^2/2 ≤ k 0 ∧
      0 ≤ c₁ ∧ c₁ ≤ s ∧ c₁*(s-2*θ) ≤ s*c₂ ∧
      (∀ t, x (t+1) = x t+s*Real.sigmoid (-(B*x t))-(s-2*θ)*Real.sigmoid (-(B*k t))) ∧
      (∀ t, k (t+1) = k t-c₁*Real.sigmoid (-(B*x t))+c₂*Real.sigmoid (-(B*k t))) ∧
      ∀ t, Real.sigmoid (-(B*x t))/(p.n : ℝ) ≤
        loss I.val ((step I.val (B*(p.n : ℝ)/p.R^2))^[t+1] 0) := by
  classical
  let index : (Fin r ⊕ Fin N) ≃ Fin p.n := Fintype.equivOfCardEq (by simp; omega)
  let f : Fin r ↪ Fin p.n := Fin.castLEEmb (by omega)
  let last : Fin p.n := ⟨r,by omega⟩
  have hf (j : Fin r) : f j ≠ last := by
    intro h
    have hh := congrArg Fin.val h
    change (j : ℕ)=r at hh
    omega
  obtain ⟨u,v,hu,ho,hv⟩ := coordinate_frame f last hf (by omega : 0 < r) ha he hρ.le
  have hrpos : 0 < Fintype.card (Fin r) := by simp; omega
  have hr1 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hNr : (r : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0:ℝ) < N := by linarith
  let z : Fin r → ℝ := fun _ => θ
  have hmean : mean z = θ := by
    unfold mean; simp only [z,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  let τ := s-2*θ
  have hτ : 0 ≤ τ := by dsimp [τ]; linarith
  let ρ := s-(r : ℝ)*g^2
  let q := (g^2+τ/(N : ℝ))/ρ
  have hlevel : level s g (N : ℝ) z = q := by
    unfold level; rw [hmean]; simp [q,ρ,τ]
  have hspread (i : Fin r) : spread a (N : ℝ) z i = 0 := by
    unfold spread; rw [hmean]; simp [z]
  let t := weight a s g (N : ℝ) z
  have ht (i : Fin r) : t i = q := by simp [t,weight,hlevel,hspread]
  let h := make u v t g
  let y := fun i : Fin r => g • u+v i
  have hqρ : q*ρ = g^2+τ/(N : ℝ) := div_mul_cancel₀ _ hρ.ne'
  have hτN : 0 ≤ τ/(N : ℝ) := div_nonneg hτ hNp.le
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hρ.le
  have hsq := copied_norm_sq (N := (N : ℝ)) u v z hrpos (by simpa using he) hu ho hv
  simp only [hspread,Fintype.card_fin,hlevel] at hsq
  change ‖h‖^2 = g^2+(r : ℝ)*q^2*ρ+_ at hsq
  have hsq' : ‖h‖^2 = g^2+(r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ := by
    rw [hsq,← hqρ]; field_simp; simp
  have hτs : τ/(N : ℝ) ≤ s/(N : ℝ) := div_le_div_of_nonneg_right (by dsimp [τ]; linarith) hNp.le
  have hnorm : ‖h‖ ≤ 1 := by
    have hle : ‖h‖^2 ≤ 1 := by
      rw [hsq']
      apply le_trans _ hfit
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ g^2+τ/(N : ℝ))
        (by linarith : g^2+τ/(N : ℝ) ≤ g^2+s/(N : ℝ)) 2
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
        (by positivity : (0:ℝ) ≤ r)) hρ.le
      linarith
    nlinarith [norm_nonneg h]
  have hG (j i : Fin r) : ⟪y j,y i⟫=column a j i := centered_gram a g u v hu ho hv i j
  have hy (i : Fin r) : ‖y i‖=1 := by
    have hh := hG i i
    simp only [real_inner_self_eq_norm_sq,column,ite_true] at hh
    nlinarith [norm_nonneg (y i)]
  have hcross (i : Fin r) : ⟪h,y i⟫ = -(τ/(N : ℝ)) := by
    have h1 := (helper_cross a g u v t hu ho hv i).trans
      (weight_cross hrpos (by simpa using he) (by simpa using hρ.ne') (by linarith) hNp.ne' i)
    rw [h1]; simp [z,τ]; ring
  have hrows (i : Fin r) : ⟪∑ j,y j,y i⟫ = s := by
    rw [sum_inner]
    simp_rw [hG]
    have hc := gram_sum a (fun _ : Fin r => (1 : ℝ)) i
    simp only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      Fintype.card_fin] at hc
    linarith
  let I : Data p := data index y h p.R
  have hκ : 0 < Fintype.card (Fin N) := by simp; omega
  have hI : margin I = p.γ ∧ radius I = p.R :=
    ⟨(exact_margin index u v t p.R g hR.le hg.le hu ho (fun i => by rw [ht]; exact hq0) hκ).trans hγ,
      exact_radius index y h p.R hR.le hnorm hy ⟨0,by omega⟩⟩
  let c₁ := (r : ℝ)*(τ/(N : ℝ))
  let c₂ := (N : ℝ)*‖h‖^2
  let x₀ := θ
  let k₀ := ⟪path y h (N : ℝ) B 0,h⟫
  let S := pair B s τ c₁ c₂ x₀ k₀
  have hpath (m : ℕ) : (∀ i, ⟪path y h (N : ℝ) B m,y i⟫ = (S m).1) ∧
      ⟪path y h (N : ℝ) B m,h⟫ = (S m).2 := by
    induction m with
    | zero =>
      refine ⟨fun i => ?_,rfl⟩
      change ⟪(1/2:ℝ) • ((∑ j,y j)+(N : ℝ) • h),y i⟫ = θ
      rw [real_inner_smul_left,inner_add_left,hrows,real_inner_smul_left,hcross]
      dsimp only [τ]; field_simp; ring
    | succ m ih =>
      obtain ⟨hyi,hhi⟩ := ih
      have hhy (j : Fin r) : ⟪y j,h⟫ = -(τ/(N : ℝ)) := (real_inner_comm _ _).trans (hcross j)
      constructor
      · intro i
        change ⟪path y h (N : ℝ) B m+(∑ j, Real.sigmoid (-(B*⟪path y h (N : ℝ) B m,y j⟫)) • y j)+
          ((N : ℝ)*Real.sigmoid (-(B*⟪path y h (N : ℝ) B m,h⟫))) • h,y i⟫ = _
        simp only [inner_add_left,real_inner_smul_left,hyi,hhi,hcross]
        rw [← Finset.smul_sum,real_inner_smul_left,hrows]
        change _ = (S m).1+s*Real.sigmoid (-(B*(S m).1))-τ*Real.sigmoid (-(B*(S m).2))
        field_simp; ring
      · change ⟪path y h (N : ℝ) B m+(∑ j, Real.sigmoid (-(B*⟪path y h (N : ℝ) B m,y j⟫)) • y j)+
          ((N : ℝ)*Real.sigmoid (-(B*⟪path y h (N : ℝ) B m,h⟫))) • h,h⟫ = _
        simp only [inner_add_left,real_inner_smul_left,hyi,hhi,sum_inner,hhy,
          real_inner_self_eq_norm_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul]
        change _ = (S m).2-c₁*Real.sigmoid (-(B*(S m).1))+c₂*Real.sigmoid (-(B*(S m).2))
        dsimp only [c₁,c₂]; ring
  have hk0 : (N : ℝ)*g^2/2 ≤ k₀ := by
    change (N : ℝ)*g^2/2 ≤ ⟪(1/2:ℝ) • ((∑ j,y j)+(N : ℝ) • h),h⟫
    rw [real_inner_smul_left,inner_add_left,sum_inner,real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hhy (j : Fin r) : ⟪y j,h⟫ = -(τ/(N : ℝ)) := (real_inner_comm _ _).trans (hcross j)
    simp only [hhy,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hkey : (r : ℝ)*(τ/(N : ℝ)) ≤ (N : ℝ)*((r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ) := by
      have hNτ : (N : ℝ)*(τ/(N : ℝ)) = τ := by field_simp
      have h2 : (τ/(N : ℝ))*ρ ≤ (N : ℝ)*(g^2+τ/(N : ℝ))^2 := by
        have hρle : ρ ≤ (N : ℝ)*(τ/(N : ℝ))+2*(N : ℝ)*g^2 := by
          rw [hNτ]; dsimp only [ρ,τ]
          nlinarith only [mul_nonneg (by linarith : (0:ℝ) ≤ r) (sq_nonneg g),hθN]
        nlinarith [mul_le_mul_of_nonneg_left hρle hτN,mul_nonneg hNp.le (sq_nonneg (g^2))]
      have h3 : τ/(N : ℝ) ≤ (N : ℝ)*((g^2+τ/(N : ℝ))^2/ρ) := by
        rw [← mul_div_assoc,le_div_iff₀ hρ]; exact h2
      calc
        _ ≤ (r : ℝ)*((N : ℝ)*((g^2+τ/(N : ℝ))^2/ρ)) :=
          mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ r)
        _ = _ := by ring
    rw [hsq']
    have hexp : (N : ℝ)*(g^2+(r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ) =
        (N : ℝ)*g^2+(N : ℝ)*((r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ) := by ring
    rw [hexp]
    linarith only [hkey]
  have hc1 : 0 ≤ c₁ := by dsimp [c₁]; positivity
  have hc1s : c₁ ≤ s := by
    dsimp only [c₁]
    rw [← mul_div_assoc,div_le_iff₀ hNp]
    nlinarith [mul_le_mul_of_nonneg_left hNr hs.le,
      mul_nonneg (by linarith : (0:ℝ) ≤ r) (show 0 ≤ s-τ by dsimp [τ]; linarith)]
  have hC : c₁*τ ≤ s*c₂ := by
    have hρs : ρ ≤ s := by dsimp [ρ]; nlinarith [sq_nonneg g]
    have hlow : (r : ℝ)*(τ/(N : ℝ))^2/s ≤ ‖h‖^2 := by
      rw [hsq']
      have h1 : (r : ℝ)*(τ/(N : ℝ))^2/s ≤ (r : ℝ)*(τ/(N : ℝ))^2/ρ :=
        div_le_div_of_nonneg_left (by positivity) hρ hρs
      have h2 : (r : ℝ)*(τ/(N : ℝ))^2/ρ ≤ (r : ℝ)*(g^2+τ/(N : ℝ))^2/ρ := by
        apply div_le_div_of_nonneg_right _ hρ.le
        apply mul_le_mul_of_nonneg_left _ (by linarith : (0:ℝ) ≤ r)
        exact pow_le_pow_left₀ hτN (by nlinarith [sq_nonneg g]) 2
      nlinarith [sq_nonneg g]
    rw [div_le_iff₀ hs] at hlow
    dsimp only [c₁,c₂]
    have hNτ : (N : ℝ)*(τ/(N : ℝ)) = τ := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hlow hNp.le]
  refine ⟨⟨I,hI⟩,fun m => (S m).1,fun m => (S m).2,c₁,c₂,rfl,hk0,hc1,hc1s,hC,
    fun m => rfl,fun m => rfl,fun m => ?_⟩
  have hval := row_loss I ((B/p.R) • path y h (N : ℝ) B m) (index (.inl ⟨0,by omega⟩))
  have hscore := score_scaled I (normalized index y h) hR.ne' (signed_row index y h p.R) B
    (path y h (N : ℝ) B m) (index (.inl ⟨0,by omega⟩))
  rw [hscore] at hval
  simp only [normalized,Equiv.symm_apply_apply,Sum.elim_inl] at hval
  rw [(hpath m).1] at hval
  change _ ≤ loss I ((step I _)^[m+1] 0)
  rw [path_scaled I _ hR.ne' (signed_row index y h p.R),normalized_path]
  simpa using hval

end LongTails.Proofs.SeparableLogisticCopiedModerate
