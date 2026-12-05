import LongTails.Proofs.SeparableLogisticActiveData
import LongTails.Proofs.SeparableLogisticPlane
import LongTails.Proofs.SeparableLogisticRareScalar

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticPlane
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticNormalization
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticTwoTypes

variable {p : Params} {k : ℕ} (index : (Fin k ⊕ Unit) ≃ Fin p.n) (e : Fin 2 ↪ Fin p.n)

noncomputable def two (g b s R : ℝ) : Data p :=
  data index (fun _ => plane e g b) (plane e g (-s)) R

lemma exact_params {g b s R : ℝ} (hk : 0 < k) (hg : 0 < g) (hb : 0 < b) (hs : 0 < s)
    (hs' : s ≤ b) (hunit : g^2+b^2=1) (hR : 0 < R) :
    margin (two index e g b s R)=R*g ∧ radius (two index e g b s R)=R := by
  let u := plane e 1 0
  let y := plane e g b
  let z := plane e g (-s)
  let J := two index e g b s R
  have hnorm (x y : ℝ) : ‖plane e x y‖^2=x^2+y^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_plane]; ring
  have hu : ‖u‖=1 := by dsimp only [u]; nlinarith [hnorm 1 0,norm_nonneg (plane e 1 0)]
  have hy : ‖y‖=1 := by dsimp only [y]; nlinarith [hnorm g b,norm_nonneg (plane e g b)]
  have hz : ‖z‖≤1 := by dsimp only [z]; nlinarith [hnorm g (-s),pow_le_pow_left₀ hs.le hs' 2]
  refine ⟨?_,exact_radius index (fun _ => y) z R hR.le hz (fun _ => hy) ⟨0,hk⟩⟩
  let ind : Fin 2 → Fin p.n := ![index (.inl ⟨0,hk⟩),index (.inr ())]
  let q : Fin 2 → ℝ := ![s/(b+s),b/(b+s)]
  apply margin_of_barycenter J u ind q (mul_nonneg hR.le hg.le) hu
  · intro i
    obtain ⟨j,rfl⟩ := index.surjective i
    cases j <;> simp [J,two,signed_row,normalized,inner_plane,u,real_inner_smul_right]
  · intro i
    fin_cases i
    · exact div_nonneg hs.le (by positivity)
    · exact div_nonneg hb.le (by positivity)
  · simp [q,Fin.sum_univ_two]; field_simp; ring
  · simp [J,two,ind,q,Fin.sum_univ_two,signed_row,normalized,u,plane_smul,plane_add]
    congr 1 <;> field_simp <;> ring

noncomputable def coeff (B A Z c d : ℝ) (k : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | t+1 =>
    let w := coeff B A Z c d k t
    (w.1+B*k*Real.sigmoid (-(A+w.1+c*w.2)),w.2+B*Real.sigmoid (-(Z+c*w.1+d*w.2)))

lemma scores (y z : Point p) {B c d : ℝ} (hyy : ⟪y,y⟫=1) (hyz : ⟪y,z⟫=c)
    (hzz : ⟪z,z⟫=d) (t : ℕ) :
    let A := B*(k+c)/2
    let Z := B*(k*c+d)/2
    let s := coeff B A Z c d k t
    let w := LongTails.Proofs.SeparableLogisticSimplexPath.path (fun _ : Fin k => y) z B t
    B*⟪w,y⟫=A+s.1+c*s.2 ∧ B*⟪w,z⟫=Z+c*s.1+d*s.2 := by
  have hzy : ⟪z,y⟫=c := (real_inner_comm _ _).trans hyz
  induction t with
  | zero =>
    simp only [LongTails.Proofs.SeparableLogisticSimplexPath.path,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,inner_add_left,
      real_inner_smul_left,← Nat.cast_smul_eq_nsmul ℝ,hyy,hyz,hzz,hzy,coeff]
    constructor <;> ring
  | succ t ih =>
    dsimp only at ih ⊢
    let w := LongTails.Proofs.SeparableLogisticSimplexPath.path (fun _ : Fin k => y) z B t
    let A := B*((k : ℝ)+c)/2
    let Z := B*((k : ℝ)*c+d)/2
    let s := coeff B A Z c d k t
    change B*⟪w,y⟫=A+s.1+c*s.2 ∧ B*⟪w,z⟫=Z+c*s.1+d*s.2 at ih
    simp only [LongTails.Proofs.SeparableLogisticSimplexPath.path,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,inner_add_left,real_inner_smul_left,hyy,hyz,hzz,hzy,
      coeff]
    dsimp only [w,A,Z,s] at ih
    rw [ih.1,ih.2]
    constructor
    · linear_combination ih.1
    · linear_combination ih.2

end LongTails.Proofs.SeparableLogisticTwoTypes
