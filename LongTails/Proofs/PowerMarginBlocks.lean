import LongTails.Proofs.PowerMarginWeave

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBlocks

open PowerMarginPrefix PowerMarginForest PowerMarginImpulse PowerMarginTriangle
  PowerMarginSpin PowerMarginFibre PowerMarginWeave

variable {E V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n l : ℕ} (F : Forest n E)

noncomputable def mix {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (u : ℕ → ℝ) (a : Fin n → X) := ∑ i : Fin n, u i • a i

noncomputable def row {X : Type*} [AddCommMonoid X] (a : Fin n → X) (j : Fin n) :=
  ∑ i, if i ≤ j then a i else 0

def Box (a : Fin n → Fin n → V) (B : ℝ) :=
  ∀ u v, Test u → Test v → ‖combine v (fun j => combine u (fun i => a i j))‖ ≤ B

lemma ordered {B : ℝ} (hl : n ≤ 2^l) {a : Fin n → Fin n → V} (h : Box a B) :
    Checked (fun j => row (fun i => a i j) j) ((l+1)*B) := by
  intro u hu
  let y := combine u (fun j => row (fun i => a i j) j)
  have hr : Bound (univ : Finset (Fin n × Fin n)) (fun p => p.1.val) (fun p => p.2.val)
      (fun p => u p.2 * ⟪a p.1 p.2,y⟫) (B*‖y‖) := by
    intro r s hr hs
    let z := combine (fun i => u i*s i) (fun j => combine r (fun i => a i j))
    have hz : ‖z‖ ≤ B := h _ _ hr (join hu hs)
    refine le_trans ?_ ((real_inner_le_norm z y).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
    simp only [Fintype.sum_prod_type,z,combine,sum_inner,real_inner_smul_left,mul_sum]
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
  have hx (p : Fin n × Fin n) (_ : p ∈ univ) := p.1.isLt.trans_le hl
  have hy (p : Fin n × Fin n) (_ : p ∈ univ) := p.2.isLt.trans_le hl
  have hh := weak hr l hx hy
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with he|he
  · rw [← he]
    have := (norm_nonneg _).trans (h u u hu hu)
    positivity
  apply le_of_mul_le_mul_right _ he
  rw [← sq,← real_inner_self_eq_norm_sq,mul_assoc]
  refine le_trans (le_of_eq ?_) hh
  conv_lhs => lhs; unfold y combine row
  simp only [sum_inner,real_inner_smul_left,Fintype.sum_prod_type,mul_sum,Fin.le_def]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp

variable {a : Fin n → Tape n → E → V}

omit [BorelSpace E] in
lemma nice_mix (ha : ∀ i, Nice (a i)) (u : ℕ → ℝ) : Nice (mix u a) :=
  Nice.sum _ (fun i _ => (ha i).scale (u i))

lemma pack_mix (ha : ∀ i, Nice (a i)) (u : ℕ → ℝ) :
    pack F (mix u a) = combine u (fun i => pack F (a i)) := by
  rw [mix,sum_pack F _ (fun i _ => (ha i).scale (u i))]
  exact sum_congr rfl fun i _ => by_scalar F (ha i) _

lemma pack_row (ha : ∀ i, Nice (a i)) (j : Fin n) :
    pack F (row a j) = row (fun i => pack F (a i)) j := by
  have hz : Nice (0 : Tape n → E → V) := fun _ => MemLp.zero
  have he : pack F (0 : Tape n → E → V) = 0 := by simpa using square F hz
  have hb (i : Fin n) (_ : i ∈ univ) : Nice (if i ≤ j then a i else 0) := by
    split
    · exact ha i
    exact hz
  rw [row,row,sum_pack F _ hb]
  exact sum_congr rfl fun i _ => by split <;> first | rfl | exact he

lemma restrict {b : Fin n → Fin n → Tape n → E → V}
    (hl : n ≤ 2^l) (hb : ∀ i j, Nice (b i j)) {B : ℝ}
    (h : ∀ u v, Test u → Test v →
      ‖pack F (mix v (fun j => mix u (fun i => b i j)))‖ ≤ B) :
    Checked (fun j => pack F (row (fun i => b i j) j)) ((l+1)*B) := by
  simp_rw [pack_row F (fun i => hb i _)]
  apply ordered hl
  intro u v hu hv
  have hh := h u v hu hv
  rw [pack_mix F (fun j => nice_mix (fun i => hb i j) u)] at hh
  simp_rw [pack_mix F (fun i => hb i _)] at hh
  exact hh

end LongTails.Proofs.PowerMarginBlocks

namespace LongTails.Proofs.PowerMarginBlocks

open PowerMarginPrefix PowerMarginForest PowerMarginImpulse PowerMarginTriangle
  PowerMarginSpin PowerMarginFibre PowerMarginWeave

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {n l : ℕ} (F : Forest n E)

noncomputable def operate (A : Tape n → E → V →L[ℝ] V) (q : Tape n → E → V)
    (t : Tape n) (x : E) := A t x (q t x)

variable {A : Loom n E V} {q : Fin n → Tape n → E → V}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma ops (A : Loom n E V) (q : Fin n → Tape n → E → V) (u v : ℕ → ℝ) :
    mix v (fun j => mix u (fun i => operate (A i) (q j))) =
      operate (mix u A) (mix v q) := by
  funext t x
  simp only [operate,mix,Finset.sum_apply,Pi.smul_apply,_root_.sum_apply,
    _root_.smul_apply,map_sum,map_smul,Finset.smul_sum]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma at_row (A : Loom n E V) (q : Fin n → Tape n → E → V) (j : Fin n) :
    row (fun i => operate (A i) (q j)) j = operate (row A j) (q j) := by
  funext t x
  simp only [operate,row,Finset.sum_apply,_root_.sum_apply]
  exact sum_congr rfl fun i _ => by split <;> rfl

lemma route (hl : n ≤ 2^l) (ha : ∀ i t, Stable (A i t)) (hq : ∀ i, Nice (q i)) {B : ℝ}
    (h : ∀ u v, Test u → Test v → ‖pack F (operate (mix u A) (mix v q))‖ ≤ B) :
    Checked (fun j => pack F (operate (row A j) (q j))) ((l+1)*B) := by
  simp_rw [← at_row]
  refine restrict F (b:=fun i j => operate (A i) (q j)) hl (fun i j t => (ha i t).map (hq j t)) ?_
  intro u v hu hv
  rw [ops]
  exact h u v hu hv

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma stable_mix (ha : ∀ i t, Stable (A i t)) (u : ℕ → ℝ) (t : Tape n) : Stable (mix u A t) := by
  choose c hc using (fun i => (ha i t).2)
  refine ⟨?_,∑ i : Fin n, ‖u i‖ * c i,fun x => ?_⟩
  · simp only [mix,Finset.sum_apply,Pi.smul_apply]
    simpa only [← Finset.sum_apply] using continuous_finsetSum univ (fun (i : Fin n) _ =>
      (ha i t).1.const_smul (u i))
  simp only [mix,Finset.sum_apply,Pi.smul_apply]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hc _ _) (norm_nonneg _))

end LongTails.Proofs.PowerMarginBlocks
