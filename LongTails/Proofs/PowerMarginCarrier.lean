import LongTails.Proofs.PowerMarginMesh

open Real Finset
open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.PowerMarginCarrier

open PowerMarginHash PowerMarginMesh

variable {d m n b : ℕ} {h : ℝ}

lemma risk_nonneg (z : Fin b → Space d) (h : ℝ) (R : Sketch m d) : 0 ≤ risk h z R := by
  unfold risk overlap
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    ite_nonneg (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) le_rfl

lemma hits {z : Fin b → Space d} {u : Label m d n}
    (hh : 0 < h) {i j : Fin b} (hi : weight h (z i) u ≠ 0) (hj : weight h (z j) u ≠ 0)
    (hs : 4*h ≤ ‖z i-z j‖) : 1 ≤ risk h z u.1 := by
  exact risk_high z u.1 hs (meet (c:=u.2) hh (fun e => hi (by simp [weight,e]))
    (fun e => hj (by simp [weight,e])))

variable [NeZero b]

noncomputable def first (h : ℝ) (z : Fin b → Space d) (u : Label m d n) : Fin b :=
  if H : ∃ i, weight h (z i) u ≠ 0 then (Finset.univ.filter
    (fun i => weight h (z i) u ≠ 0)).min' (by
      obtain ⟨i,hi⟩ := H
      exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩) else 0

lemma reached (z : Fin b → Space d) (u : Label m d n) (i : Fin b)
    (hi : weight h (z i) u ≠ 0) :
    weight h (z (first h z u)) u ≠ 0 ∧ first h z u ≤ i := by
  have H : ∃ j, weight h (z j) u ≠ 0 := ⟨_,hi⟩
  simp only [first,dite_eq_left H]
  exact ⟨(mem_filter.mp (min'_mem (univ.filter fun k => weight h (z k) u ≠ 0) _)).2,min'_le _ _ (mem_filter.mpr ⟨mem_univ i,hi⟩)⟩

lemma first_equal {z y : Fin b → Space d} {i : Fin b} (hz : ∀ j ≤ i, z j = y j)
    (u : Label m d n) (hi : first h z u ≤ i) (ha : weight h (z (first h z u)) u ≠ 0) :
    first h z u = first h y u := by
  rw [hz _ hi] at ha
  obtain ⟨hb,hc⟩ := reached y u _ ha
  rw [← hz _ (hc.trans hi)] at hb
  exact le_antisymm (reached z u _ hb).2 hc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Path (b d : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : Fin b → E
  z : Fin b → Space d
  P : Fin b → E →ₗ[ℝ] E
  x_small : ∀ i, ‖x i‖ ≤ 1
  z_small : ∀ i, ‖z i‖ ≤ 1
  short : ∀ i y, ‖P i y‖ ≤ ‖y‖
  nested : ∀ i j, i ≤ j → ∀ y, P j (P i y) = P j y

variable {p : Path b d E} {L : ℝ}

def Stable (p : Path b d E) (L : ℝ) :=
  ∀ i j, ‖p.P (max i j) (p.x i-p.x j)‖ ≤ L * ‖p.z i-p.z j‖

noncomputable def cut (p : Path b d E) (h : ℝ) (i j : Fin b) :=
  if ‖p.z i-p.z j‖ ≤ 12*h then p.P (max i j) (p.x i-p.x j) else 0

omit [NeZero b] in
lemma cut_size (hh : 0 < h) (hL : 0 ≤ L) (hs : Stable p L) (i j : Fin b) :
    ‖cut p h i j‖ ≤ L * (12*h) := by
  unfold cut
  split
  next hc => exact (hs i j).trans (mul_le_mul_of_nonneg_left hc hL)
  rw [norm_zero]
  positivity

noncomputable def charge (p : Path b d E) (h : ℝ) (u v : Label m d n) :=
  cut p h (first h p.z u) (first (2*h) p.z v)

lemma missed (hh : 0 < h) (u v : Label m d n) (j : Fin b)
    (hu : weight h (p.z j) u ≠ 0) (hv : weight (2*h) (p.z j) v ≠ 0) :
    ‖p.P j (charge p h u v - (p.x (first h p.z u) - p.x (first (2*h) p.z v)))‖ ≤
      2*(risk h p.z u.1 + risk (2*h) p.z v.1) := by
  obtain ⟨h₁,ha⟩ := reached p.z u j hu
  obtain ⟨h₂,hb⟩ := reached p.z v j hv
  have hn := risk_nonneg p.z h u.1
  have hn' := risk_nonneg p.z (2*h) v.1
  let a := first h p.z u
  let b' := first (2*h) p.z v
  unfold charge cut
  split
  · rw [map_sub,p.nested _ j (max_le ha hb),sub_self,norm_zero]
    positivity
  next hc =>
    rw [zero_sub,map_neg,norm_neg]
    have he := (p.short j (p.x a - p.x b')).trans (norm_sub_le _ _)
    have hg : 1 ≤ risk h p.z u.1 + risk (2*h) p.z v.1 := by
      by_cases he : 4*h ≤ ‖p.z a - p.z j‖
      · exact le_add_of_le_of_nonneg (hits hh h₁ hu he) hn'
      have he' : 4*(2*h) ≤ ‖p.z b' - p.z j‖ := by
        have ht := norm_sub_le_norm_sub_add_norm_sub (p.z a) (p.z j) (p.z b')
        rw [norm_sub_rev (p.z j)] at ht
        change ¬ ‖p.z a - p.z b'‖ ≤ 12*h at hc
        linarith only [he,ht,hc]
      exact le_add_of_nonneg_of_le hn (hits (by positivity) h₂ hv he')
    exact he.trans (by linarith only [p.x_small a,p.x_small b',hg])

end LongTails.Proofs.PowerMarginCarrier
