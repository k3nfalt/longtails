import LongTails.Proofs.SeparableLogisticRareGeometry

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticRareGeometry
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPlane

noncomputable def plane {p : Params} (e : Fin 2 ↪ Fin p.n) (x y : ℝ) : Point p :=
  EuclideanSpace.single (e 0) x + EuclideanSpace.single (e 1) y

lemma inner_plane {p : Params} (e : Fin 2 ↪ Fin p.n) (x y z w : ℝ) :
    ⟪plane e x y,plane e z w⟫=x*z+y*w := by
  have hn : e 0 ≠ e 1 := e.injective.ne (by decide)
  simp [plane,inner_add_left,EuclideanSpace.inner_single_left,hn,hn.symm]

lemma plane_smul {p : Params} (e : Fin 2 ↪ Fin p.n) (c x y : ℝ) :
    c • plane e x y = plane e (c*x) (c*y) := by
  ext i; simp [plane,PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply,mul_ite]

lemma plane_add {p : Params} (e : Fin 2 ↪ Fin p.n) (x y z w : ℝ) :
    plane e x y + plane e z w = plane e (x+z) (y+w) := by simp only [plane,PiLp.single_add]; abel

noncomputable def rows {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n)
    (e : Fin 2 ↪ Fin p.n) (γ a b : ℝ) : Data p :=
  data index (plane e γ a) (plane e γ (-b)) (plane e γ 0)

lemma margin_rows {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n)
    (e : Fin 2 ↪ Fin p.n) (hk : 0 < k) {γ a b : ℝ} (hg : 0 ≤ γ) (ha : 0 < a) (hb : 0 < b) :
    margin (rows index e γ a b) = γ := by
  let D := rows index e γ a b
  let u := plane e 1 0
  let ind : Fin 2 → Fin p.n := ![index (.inl ⟨0,hk⟩),index (.inr (.inl ⟨0,hk⟩))]
  let q : Fin 2 → ℝ := ![b/(a+b),a/(a+b)]
  apply margin_of_barycenter D u ind q hg
  · have h := real_inner_self_eq_norm_sq u
    change ⟪plane e 1 0,plane e 1 0⟫=_ at h
    rw [inner_plane] at h
    nlinarith [norm_nonneg u]
  · intro j
    obtain ⟨s,rfl⟩ := index.surjective j
    rw [show signed D (index s)=_ from signed_at index _ _ _ s]
    cases s with
    | inl i => simp [row,u,inner_plane]
    | inr s => cases s <;> simp [row,u,inner_plane]
  · intro j
    fin_cases j
    · exact div_nonneg hb.le (by positivity)
    · exact div_nonneg ha.le (by positivity)
  · simp [q,Fin.sum_univ_two]; field_simp; ring
  · simp [D,rows,ind,q,Fin.sum_univ_two,signed_at,row,u,plane_smul,plane_add]
    congr 1 <;> field_simp <;> ring

lemma radius_rows {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n)
    (e : Fin 2 ↪ Fin p.n) (hk : 0 < k) {γ a b R : ℝ} (hR : 0 < R) (hb : 0 ≤ b)
    (hab : b ≤ a) (he : γ^2+a^2=R^2) : radius (rows index e γ a b)=R := by
  have hnorm (y : ℝ) : ‖plane e γ y‖^2=γ^2+y^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_plane]; ring
  have h₁ : ‖plane e γ a‖=R := by nlinarith [hnorm a,norm_nonneg (plane e γ a)]
  have h₂ : ‖plane e γ (-b)‖≤R := by nlinarith [hnorm (-b),pow_le_pow_left₀ hb hab 2]
  have h₃ : ‖plane e γ 0‖≤R := by nlinarith [hnorm 0,sq_nonneg a]
  refine radius_of_witness _ ?_ (index (.inl ⟨0,hk⟩)) ?_
  · intro j
    obtain ⟨s,rfl⟩ := index.surjective j
    rcases s with i | i | i
    · simpa [rows,data,row] using h₁.le
    · simpa [rows,data,row] using h₂
    · simpa [rows,data,row] using h₃
  · simpa [rows,data,row] using h₁.ge

lemma balanced_counts (n : ℕ) (hn : 2 ≤ n) :
    ∃ k r : ℕ, 0 < k ∧ k+k+r=n ∧ 1/3 ≤ (k : ℝ)/n ∧
      2*((k : ℝ)/n)+(r : ℝ)/n=1 := by
  let k := n/2
  let r := n%2
  have hk : 0 < k := by dsimp [k]; omega
  have he : k+k+r=n := by dsimp [k,r]; omega
  have hr : r ≤ 1 := by dsimp [r]; omega
  have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hs : (k : ℝ)+k+r=n := by exact_mod_cast he
  refine ⟨k,r,hk,he,?_,?_⟩
  · rw [le_div_iff₀ hn']
    have hnk : n ≤ 3*k := by omega
    exact_mod_cast (by linarith [show (n : ℝ) ≤ 3*k by exact_mod_cast hnk] : 1/(3:ℝ)*n ≤ k)
  · field_simp; linarith

end LongTails.Proofs.SeparableLogisticPlane
