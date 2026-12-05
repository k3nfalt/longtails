import LongTails.Proofs.SeparableLogisticCriticalData
import LongTails.Proofs.SeparableLogisticCriticalPulse
import LongTails.Proofs.SeparableLogisticCriticalAngle
import LongTails.Proofs.SeparableLogisticCriticalExit

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticCriticalLocal

open SeparableLogisticTrajectory SeparableLogisticTriple SeparableLogisticCornerData
open SeparableLogisticCornerGeometry SeparableLogisticCornerBoxes SeparableLogisticCornerBounds
open SeparableLogisticCriticalRegion

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Localized := ∀ v mode,Fits v root → Facts v mode → mode=true ∧ neighborhood v

lemma region (L : Localized) (x : ι → E) {i j k : ι} (C : Triple i j k) (t : ℕ) (ht : 1≤t)
    {B θ c δ f : ℝ} (hB : 0<B) (hθ : 0<θ) (he : 1/(B*θ)≤δ) (hδ : δ≤(tol:ℝ)) (hh : (t:ℝ)*θ≤(tol:ℝ))
    (hc : 0<c) (hc' : c≤33/4+1/1000) (hf : 0≤f) (hle : f≤(tol:ℝ))
    (hslack : c-33/4≤(tol:ℝ)-f) (hC : Cone (x i) (x j) (x k) c) (hx : ∀ l,‖x l‖≤1) (hxy : ⟪x i,x j⟫≤f)
    (hi : 0≤score x B t i ∧ score x B t i≤2*f) (hj : 0≤score x B t j ∧ score x B t j≤2*f)
    (mode : Bool) (hfirst : if mode then score x B 1 k≤δ else score x B 1 i≤δ) :
    let q := coeff x B t k
    let a := coeff x B t i/q
    let b := coeff x B t j/q
    mode=true ∧ neighborhood (data (x i) (x j) (x k) a b) ∧ Estimates (x i) (x j) (x k) a b q := by
  obtain ⟨hq,ha,hb,hi',hj',hs⟩ := SeparableLogisticCriticalData.setup x C t ht hB hθ (he.trans hδ) hh hx hi hj
  obtain ⟨hr,hf⟩ := geometry (x i) (x j) (x k) hq ha hb hc (by linarith only [hc']) hf hle hslack hC (hx i) (hx j) (hx k)
    hxy hi' hj' hs mode (by cases mode <;> simp only [Bool.false_eq_true,↓reduceIte] at hfirst ⊢ <;>
      rw [C.first] at hfirst <;> linarith only [hfirst,hδ])
  obtain ⟨hm,hl⟩ := L _ _ hr hf
  have hi₀ := And.intro hi'.1 (hi'.2.trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
  have hj₀ := And.intro hj'.1 (hj'.2.trans (mul_le_mul_of_nonneg_left hle (by norm_num)))
  exact ⟨hm,hl,estimate (x i) (x j) (x k) (hx i) (hx j) hc' hC hl (hxy.trans hle) hi₀ hj₀ hs⟩

lemma returns (x : ι → E) {i j k : ι} (C : Triple i j k) (t : ℕ) (ht : 2≤t) {B θ δ m a b q : ℝ}
    (hB : 0<B) (hθ : 0<θ) (hm : 0<m) (hm' : m≤1/2) (he : 1/(B*θ)≤δ)
    (hθm : θ≤m/10000) (hδ : δ≤m/10000) (hround : (t:ℝ)*θ≤δ)
    (hx : ∀ l,‖x l‖≤1) (H : Estimates (x i) (x j) (x k) a b q) (hxy : -(1/40:ℝ)≤⟪x i,x j⟫)
    (hi : coeff x B t i=q*a) (hj : coeff x B t j=q*b)
    (h₁ : m≤∑ l,weight x B 1 l) (h₂ : m≤∑ l,weight x B 2 l)
    (s₀ : (∑ l,weight x B t l)≤(tol:ℝ)) (s₁ : (∑ l,weight x B (t+1) l)≤(tol:ℝ)) :
    coeff x B t k≤3/2+δ ∧ (∀ r,r≤2 → weight x B (t+r) k≤θ) ∧
      ∀ l,2≤l → l≤t → weight x B l k≤θ := by
  have hp := SeparableLogisticCriticalPulse.pulse x C hB hθ hm hm' he hθm hδ H hxy h₁ h₂
  have hh := SeparableLogisticCriticalPulse.positive x C t H hi hj hp
  have ht₂ : coeff x B 2 k≤3/2 := by
    have ea : coeff x B (1+1) k=coeff x B 1 k+weight x B 1 k := Finset.sum_range_succ _ _
    have eb : coeff x B 1 k=1/2 := by simp [coeff,weight,point,one_div]
    rw [ea,eb]; linarith only [show weight x B 1 k≤1 from Real.sigmoid_le_one _]
  have hq := coeff_interval_le x B θ 2 t ht k (fun l hl lh => cold x hB hθ he l k
    (by linarith only [hh l hl lh.le,hδ,hm']))
  constructor
  · have hr : ((t-2:ℕ):ℝ)≤t := by exact_mod_cast Nat.sub_le t 2
    linarith only [hq,ht₂,mul_le_mul_of_nonneg_right hr hθ.le,hround]
  constructor
  · intro r hr
    apply cold x hB hθ he
    have hv := (abs_le.mp (margin_move x B hx (Nat.le_add_right t r) k)).1
    have hmv := total_mono x B (Nat.add_le_add_left hr t)
    rw [show total x B (t+2)=total x B (t+1)+(∑ l,weight x B (t+1) l) from total_succ _ _ _,total_succ x B t] at hmv
    change -(total x B (t+r)-total x B t)≤score x B (t+r) k-score x B t k at hv
    have e : (tol:ℝ)≤1/1000 := by norm_num [tol]
    linarith only [hv,hmv,s₀,s₁,hh t ht le_rfl,hδ,hm',e]
  · intro l hl lh
    exact cold x hB hθ he l k (by linarith only [hh l hl lh,hδ,hm'])

end LongTails.Proofs.SeparableLogisticCriticalLocal
