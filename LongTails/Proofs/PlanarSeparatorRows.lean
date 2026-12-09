import LongTails.Setups.TunedSeparatorGD
import Mathlib.Tactic

open LongTails.Setups.TunedSeparatorGD
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PlanarSeparatorRows

lemma radius_of_witness {p : Params} (D : Data p) {R : ℝ} (h : ∀ i, ‖D i‖ ≤ R)
    (i : Fin p.n) (hi : R ≤ ‖D i‖) : radius D = R := by
  apply le_antisymm (ciSup_le h)
  exact hi.trans (le_ciSup (Finite.bddAbove_range (fun j => ‖D j‖)) i)

lemma margin_of_barycenter {p : Params} (D : Data p) (u : Point p) {ι : Type*} [Fintype ι]
    (ind : ι → Fin p.n) (q : ι → ℝ)
    {g : ℝ} (hg : 0 ≤ g) (hu : ‖u‖ = 1) (hsep : ∀ i, g ≤ ⟪u, D i⟫)
    (hq : ∀ i, 0 ≤ q i) (hsum : ∑ i, q i = 1)
    (hbary : ∑ i, q i • D (ind i) = g • u) : margin D = g := by
  let low := fun w : {w : Point p // ‖w‖ = 1} => ⨅ i, ⟪w.val, D i⟫
  have bound (w : {w : Point p // ‖w‖ = 1}) : low w ≤ g := by
    have hs (i : Fin p.n) : low w ≤ ⟪w.val, D i⟫ :=
      ciInf_le (Finite.bddBelow_range (fun j => ⟪w.val, D j⟫)) i
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hs (ind i)) (hq i)
    rw [← Finset.sum_mul, hsum, one_mul] at hh
    have he : (∑ i, q i * ⟪w.val, D (ind i)⟫) = g * ⟪w.val, u⟫ := by
      have h := congrArg (fun v => ⟪w.val, v⟫) hbary
      simpa only [inner_sum, real_inner_smul_right] using h
    rw [he] at hh
    have hle := real_inner_le_norm w.val u
    rw [w.property, hu, one_mul] at hle
    nlinarith [mul_le_mul_of_nonneg_left hle hg]
  have hbd : BddAbove (Set.range low) := ⟨g, by rintro _ ⟨w, rfl⟩; exact bound w⟩
  have : Nonempty {w : Point p // ‖w‖ = 1} := ⟨⟨u,hu⟩⟩
  exact le_antisymm (ciSup_le bound) ((le_ciInf hsep).trans (le_ciSup hbd ⟨u, hu⟩))


abbrev Groups (m r : ℕ) := Fin m ⊕ (Fin m ⊕ Fin r)

def row {p : Params} {m r : ℕ} (x y z : Point p) : Groups m r → Point p :=
  Sum.elim (fun _ => x) (Sum.elim (fun _ => y) (fun _ => z))

noncomputable def data {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) : Data p :=
  fun i => row x y z (index.symm i)

lemma data_at {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) (i : Groups m r) :
    (data index x y z) (index i) = row x y z i := by simp [data]

lemma sum_rows {p : Params} {m r : ℕ} (index : Groups m r ≃ Fin p.n)
    (x y z : Point p) {M : Type*} [AddCommMonoid M] (f : Point p → M) :
    ∑ i, f ((data index x y z) i) = m • f x + m • f y + r • f z := by
  rw [← index.sum_comp (fun i => f ((data index x y z) i))]
  simp [Groups, Fintype.sum_sum_type, data_at, row, add_assoc]

noncomputable def plane {p : Params} (e : Fin 2 ↪ Fin p.d) (x y : ℝ) : Point p :=
  EuclideanSpace.single (e 0) x + EuclideanSpace.single (e 1) y

lemma inner_plane {p : Params} (e : Fin 2 ↪ Fin p.d) (x y z w : ℝ) :
    ⟪plane e x y,plane e z w⟫=x*z+y*w := by
  have hn : e 0 ≠ e 1 := e.injective.ne (by decide)
  simp [plane,inner_add_left,EuclideanSpace.inner_single_left,hn,hn.symm]

lemma plane_smul {p : Params} (e : Fin 2 ↪ Fin p.d) (c x y : ℝ) :
    c • plane e x y = plane e (c*x) (c*y) := by
  ext i; simp [plane,PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply,mul_ite]

lemma plane_add {p : Params} (e : Fin 2 ↪ Fin p.d) (x y z w : ℝ) :
    plane e x y + plane e z w = plane e (x+z) (y+w) := by simp only [plane,PiLp.single_add]; abel

noncomputable def rows {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n)
    (e : Fin 2 ↪ Fin p.d) (γ a b : ℝ) : Data p :=
  data index (plane e γ a) (plane e γ (-b)) (plane e γ 0)

lemma margin_rows {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n)
    (e : Fin 2 ↪ Fin p.d) (hk : 0 < k) {γ a b : ℝ} (hg : 0 ≤ γ) (ha : 0 < a) (hb : 0 < b) :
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
    rw [show D (index s)=_ from data_at index _ _ _ s]
    cases s with
    | inl i => simp [row,u,inner_plane]
    | inr s => cases s <;> simp [row,u,inner_plane]
  · intro j
    fin_cases j
    · exact div_nonneg hb.le (by positivity)
    · exact div_nonneg ha.le (by positivity)
  · simp [q,Fin.sum_univ_two]; field_simp; ring
  · simp [D,rows,ind,q,Fin.sum_univ_two,data_at,row,u,plane_smul,plane_add]
    congr 1 <;> field_simp <;> ring

lemma radius_rows {p : Params} {k r : ℕ} (index : Groups k r ≃ Fin p.n)
    (e : Fin 2 ↪ Fin p.d) (hk : 0 < k) {γ a b R : ℝ} (hR : 0 < R) (hb : 0 ≤ b)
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

lemma balanced_counts (n : ℕ) (hn : 128 ≤ n) :
    ∃ k r : ℕ, 0 < k ∧ k+k+r=n ∧ 7/16 ≤ (k : ℝ)/n ∧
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
    have hnk : 7*n ≤ 16*k := by omega
    have hh : 7*(n : ℝ) ≤ 16*k := by exact_mod_cast hnk
    linarith
  · field_simp; linarith

end LongTails.Proofs.PlanarSeparatorRows
