import LongTails.Proofs.SeparableLogisticPlanarDuration
import LongTails.Proofs.SeparableLogisticPlanePath
import LongTails.Proofs.SeparableLogisticActiveData

namespace LongTails.Proofs.SeparableLogisticPlanarInstance

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRareGeometry
open LongTails.Proofs.SeparableLogisticPlane
open LongTails.Proofs.SeparableLogisticPlanePath
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticStable
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticPlanarStrips
open LongTails.Proofs.SeparableLogisticPlanarWarmup
open LongTails.Proofs.SeparableLogisticPlanarBurn
open LongTails.Proofs.SeparableLogisticPlanarPath

lemma orbit_score (γ b r η B G v : ℝ) (hG : B*G=η*γ^2/2) (hv : B*v=η*b^2/2) (t : ℕ) :
    let o := orbit γ b (r*b) (1/2) 0 η t
    let z := path B G v r t
    o.1*γ=B*z.1 ∧ o.2*b=B*z.2 := by
  induction t with
  | zero => simp [orbit,path]
  | succ t ih =>
    let u := orbit γ b (r*b) (1/2) 0 η t
    let z := path B G v r t
    let p := q B (z.1+z.2)
    let m := q B (z.1-r*z.2)
    change u.1*γ=B*z.1 ∧ u.2*b=B*z.2 at ih
    have h₁ : u.1*γ+u.2*b=B*(z.1+z.2) := by linarith only [ih.1,ih.2]
    have h₂ : u.1*γ-u.2*(r*b)=B*(z.1-r*z.2) := by nlinarith only [ih.1,congrArg (r*·) ih.2]
    dsimp only; rw [orbit_succ]; dsimp only [move]
    change (u.1+η*γ*(1/2*Real.sigmoid (-(u.1*γ+u.2*b))+1/2*Real.sigmoid (-(u.1*γ-u.2*(r*b)))+0*_))*γ=
      B*(z.1+G*(p+m)) ∧
      (u.2+η*(1/2)*(b*Real.sigmoid (-(u.1*γ+u.2*b))-r*b*Real.sigmoid (-(u.1*γ-u.2*(r*b)))))*b=
      B*(z.2-v*(r*m-p))
    rw [h₁,h₂]
    change (u.1+η*γ*(1/2*p+1/2*m+0*_))*γ=B*(z.1+G*(p+m)) ∧
      (u.2+η*(1/2)*(b*p-r*b*m))*b=B*(z.2-v*(r*m-p))
    constructor
    · nlinarith only [ih.1,congrArg (·*p) hG,congrArg (·*m) hG]
    · nlinarith only [ih.2,congrArg (·*p) hv,congrArg (·*(r*m)) hv]

lemma realize {p : Params} (hn : (p.n:ℕ)=2) (hR : 0 < p.R) (hγ : 0 < p.γ)
    {η B G v r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hgap : p.γ^2 < p.R^2)
    (hG : B*G=η*p.γ^2/2) (hv : B*v=η*(p.R^2-p.γ^2)/2)
    (T : ℕ) (hε : 0 < p.ε) (hfail : failed B G v (3*p.ε) (T+1) r) :
    ∃ D : Instance p,∀ t ≤ T,p.ε < loss D.val ((stoppedStep D.val η)^[t] 0) := by
  let b := Real.sqrt (p.R^2-p.γ^2)
  have hb : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr hgap)
  have hb' : b^2=p.R^2-p.γ^2 := Real.sq_sqrt (sub_nonneg.mpr hgap.le)
  let index : Groups 1 0 ≃ Fin p.n := Fintype.equivOfCardEq (by simp [Groups,hn])
  let e : Fin 2 ↪ Fin p.n := Fin.castLEEmb hn.ge
  let D := rows index e p.γ b (r*b)
  refine ⟨⟨D,margin_rows index e (by decide) hγ.le hb (mul_pos hr hb),
    radius_rows index e (by decide) hR (mul_pos hr hb).le (by simpa using mul_le_mul_of_nonneg_right hr' hb.le)
      (by linarith only [hb'])⟩,?_⟩
  have hh (t : ℕ) (ht : t ≤ T) : p.ε < loss D ((step D η)^[t] 0) := by
    rw [show D=rows index e p.γ b (r*b) from rfl,actual_path,plane_loss]
    simp only [Nat.cast_one,Nat.cast_zero,hn,Nat.cast_ofNat,zero_div,zero_mul,add_zero]
    let u := orbit p.γ b (r*b) (1/2) 0 η t
    let z := path B G v r t
    obtain ⟨h₁,h₂⟩ := orbit_score p.γ b r η B G v hG (hb' ▸ hv) t
    change u.1*p.γ=B*z.1 at h₁
    change u.2*b=B*z.2 at h₂
    have hs : u.1*p.γ+u.2*b=B*(z.1+z.2) := by linarith only [h₁,h₂]
    have hs' : u.1*p.γ-u.2*(r*b)=B*(z.1-r*z.2) := by nlinarith only [h₁,congrArg (r*·) h₂]
    change _ < (1/2)*term (u.1*p.γ+u.2*b)+(1/2)*term (u.1*p.γ-u.2*(r*b))
    rw [hs,hs']
    have hw := hfail t (by omega)
    change 3*p.ε ≤ max (q B (z.1+z.2)) (q B (z.1-r*z.2)) at hw
    have hplus := sigmoid_le_loss (B*(z.1+z.2))
    have hminus := sigmoid_le_loss (B*(z.1-r*z.2))
    change q B (z.1+z.2) ≤ term _ at hplus
    change q B (z.1-r*z.2) ≤ term _ at hminus
    have hp : 0 ≤ q B (z.1+z.2) := Real.sigmoid_nonneg _
    have hm : 0 ≤ q B (z.1-r*z.2) := Real.sigmoid_nonneg _
    rcases le_max_iff.mp hw with h|h <;> linarith
  intro t ht
  change _ < loss D ((stoppedStep D η)^[t] 0)
  rw [stopped_of_miss D η t (fun j hj => hh j (hj.le.trans ht))]
  exact hh t ht

end LongTails.Proofs.SeparableLogisticPlanarInstance
