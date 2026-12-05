import LongTails.Proofs.SeparableLogisticIsotonic.CoarseSplice
import LongTails.Proofs.SeparableLogisticIsotonic.RollingOuter
namespace LogisticRenewal.Motif
noncomputable section
open scoped RealInnerProductSpace
variable {n:ℕ}
open LogisticRenewal.Rolling

def flag (A : Fin n→ℝ) (Γ : ℝ) : Option (Fin n) → EuclideanSpace ℝ (Fin n)
  | none=>0
  | some i=>marker (fun j=>Real.sqrt (A j*Γ)) i

lemma flag_nonneg (A : Fin n→ℝ) (Γ : ℝ) (i j : Option (Fin n)):
    0≤⟪flag A Γ i,flag A Γ j⟫:=by
  cases i <;> cases j <;> simp only [flag,inner_zero_left,inner_zero_right,le_refl,marker_read]
  split <;> positivity

lemma flag_spend (A : Fin n→ℝ) {Γ:ℝ} (gn:0≤Γ) (ap:∀i,0<A i)
    (i : Fin n) (j : Option (Fin n)) (different:j≠some i):
    ⟪flag A Γ (some i),flag A Γ j-flag A Γ (some i)⟫= -(Γ*A i):=by
  have self : ⟪flag A Γ (some i),flag A Γ (some i)⟫=A i*Γ:=by
    unfold flag;rw [marker_read,ite_eq_left rfl,Real.sq_sqrt (mul_nonneg (ap _).le gn)]
  have off : ⟪flag A Γ (some i),flag A Γ j⟫=0:=by
    cases j with
    | none=>change ⟪_,(0:EuclideanSpace ℝ (Fin n))⟫=0;exact inner_zero_right _
    | some j=>have d:i≠j:=by rintro rfl;exact different rfl
              unfold flag;rw [marker_read,ite_eq_right d]
  rw [inner_sub_right,self,off,zero_sub,mul_comm]

lemma flag_away (A : Fin n→ℝ) (Γ : ℝ) (i:Fin n) (s j:Option (Fin n)) (d:s≠some i):
    0≤⟪flag A Γ s,flag A Γ j-flag A Γ (some i)⟫:=by
  have none : ⟪flag A Γ s,flag A Γ (some i)⟫=0:=by
    cases s with
    | none=>simp [flag]
    | some t=>have no:t≠i:=by rintro rfl;exact d rfl
              simp only [flag,marker_read,ite_eq_right no]
  rw [inner_sub_right,none,sub_zero];exact flag_nonneg ..

lemma fine_fee {base Γ p : ℝ} (bn : 0≤base) (pn : 0<p)
    (flagpart : ℝ) (slot:0≤flagpart) (gateNom gateNow gateDir : ℝ)
    (same : gateDir*(gateNow-gateNom)≥0) :
    Γ≤Γ+base+(flagpart+gateDir*(gateNow-gateNom))/p:=by
  linarith only [bn,div_nonneg (add_nonneg slot same) pn.le]

lemma outer_fee {base gatepart tagpart endtag Γ a : ℝ}
    (ap:0<a) (bn:0≤base) (fn:0≤endtag)
    (casewise: (0≤tagpart ∧ 0≤gatepart) ∨ (-(Γ*a)≤tagpart ∧ Γ*a≤gatepart)) :
    Γ≤Γ+base+(tagpart+gatepart+endtag)/a:=by
  rcases casewise with ⟨t,g⟩|⟨t,g⟩ <;>
    linarith only [bn,div_nonneg (show 0≤tagpart+gatepart+endtag by linarith only [t,g,fn]) ap.le]

lemma tag_cost (A : Fin n→ℝ) {Γ:ℝ} (gn:0≤Γ) (ap:∀i,0<A i) (i:Fin n)
    (j:Option (Fin n)) (dis:j≠some i) :
    ‖flag A Γ j-flag A Γ (some i)‖^2=Γ*(A i+j.elim 0 A):=by
  cases j with
  | none=>
    have self:=marker_read (fun j=>Real.sqrt (A j*Γ)) i i
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq,Real.sq_sqrt (mul_nonneg (ap _).le gn)] at self
    change ‖0-marker _ i‖^2=Γ*(A i+0);rw [zero_sub,norm_neg,self,add_zero,mul_comm]
  | some j=>
    have no:j≠i:=by rintro rfl;exact dis rfl
    have h:=outer_cost (fun j=>Real.sqrt (A j*Γ)) i j no
    rw [Real.sq_sqrt (mul_nonneg (ap _).le gn),Real.sq_sqrt (mul_nonneg (ap _).le gn)] at h
    change _=Γ*(A i+A j);rw [←add_mul,mul_comm,add_comm] at h;exact h
end
end LogisticRenewal.Motif
