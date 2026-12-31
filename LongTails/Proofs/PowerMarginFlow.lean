import LongTails.Proofs.PowerMarginStein
import Mathlib.Analysis.InnerProductSpace.Calculus

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginFlow

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def Flow (u : E) (f d : E → V) :=
  ∀ x, ∃ D : E →L[ℝ] V, HasFDerivAt f D x ∧ D u = d x

namespace Flow

variable {u : E} {f g d e : E → V}

lemma cont (h : Flow u f d) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h x).choose_spec.1.continuousAt

lemma eq (h : Flow u f d) (he : ∀ x, d x = e x) : Flow u f e :=
  (funext he : d = e) ▸ h

lemma const (u : E) (z : V) : Flow u (fun _ => z) (fun _ => 0) :=
  fun x => ⟨0,hasFDerivAt_const z x,rfl⟩

lemma linear (u : E) (L : E →L[ℝ] V) : Flow u L (fun _ => L u) :=
  fun _ => ⟨L,L.hasFDerivAt,rfl⟩

lemma add (h : Flow u f d) (k : Flow u g e) :
    Flow u (fun x => f x + g x) (fun x => d x + e x) := by
  intro x
  obtain ⟨D,hD,hd⟩ := h x
  obtain ⟨G,hG,hg⟩ := k x
  exact ⟨D+G,hD.add hG,by simp [hd,hg]⟩

lemma smul {f d : E → ℝ} (h : Flow u f d) (k : Flow u g e) :
    Flow u (fun x => f x • g x) (fun x => f x • e x + d x • g x) := by
  intro x
  obtain ⟨D,hD,hd⟩ := h x
  obtain ⟨G,hG,hg⟩ := k x
  exact ⟨_,hD.smul hG,by simp [hd,hg,add_comm]⟩

lemma mul {f d g e : E → ℝ} (h : Flow u f d) (k : Flow u g e) :
    Flow u (fun x => f x * g x) (fun x => f x * e x + d x * g x) := h.smul k

lemma apply {C B : E → V →L[ℝ] W} (h : Flow u C B) (k : Flow u f d) :
    Flow u (fun x => C x (f x)) (fun x => C x (d x) + B x (f x)) := by
  intro x
  obtain ⟨D,hD,hd⟩ := h x
  obtain ⟨G,hG,hg⟩ := k x
  exact ⟨_,hD.clm_apply hG,by simp [hd,hg]⟩

lemma still {C : E → V →L[ℝ] W} (h : Flow u C (fun _ => 0)) (k : Flow u f d) :
    Flow u (fun x => C x (f x)) (fun x => C x (d x)) :=
  (h.apply k).eq fun _ => by simp

lemma frozen_sum {ι : Type*} (s : Finset ι) {a : ι → E → V}
    (ha : ∀ i ∈ s, Flow u (a i) (fun _ => 0)) :
    Flow u (fun x => ∑ i ∈ s, a i x) (fun _ => 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const u 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact ((ha _ (mem_insert_self _ _)).add
      (ih fun j hj => ha j (mem_insert_of_mem hj))).eq (fun _ => zero_add _)

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {q r j k : E → H}

lemma dot (h : Flow u q j) (h' : Flow u r k) : Flow u (fun x => ⟪q x,r x⟫)
    (fun x => ⟪q x,k x⟫ + ⟪j x,r x⟫) := by
  intro x
  obtain ⟨D,hD,hd⟩ := h x
  obtain ⟨G,hG,hg⟩ := h' x
  refine ⟨_,hD.inner ℝ hG,?_⟩
  change ⟪q x,G u⟫ + ⟪D u,r x⟫ = _
  rw [hg,hd]

variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

lemma stein {z : H} {a b : H → ℝ} (h : Flow z a b)
    (ha : Integrable a (stdGaussian H)) (hb : Integrable b (stdGaussian H))
    (hc : Integrable (fun x => ⟪z,x⟫*a x) (stdGaussian H)) :
    (∫ x, ⟪z,x⟫*a x ∂stdGaussian H) = ∫ x, b x ∂stdGaussian H := by
  choose D hd he using h
  rw [← funext he]
  exact (PowerMarginStein.stein z hd ha (by simpa only [he] using hb) hc).symm

end
end Flow
end LongTails.Proofs.PowerMarginFlow
