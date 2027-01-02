import LongTails.Proofs.MeanLogisticExpansion

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace LongTails.Proofs.MeanLogistic

noncomputable section

variable {p : Params} {m K T : ℕ}

def near (I : Instance p) (v : Point p) := ∃ i, |⟪v,I.val i⟫| ≤ H p

lemma near_cost (hp : spec.valid p) (I : Instance p) (mp : 0 < m) (T : ℕ) :
    let q := (m:ℝ)^8
    (vol p).real {v ∈ space p T q | near I v} ≤ p.n * unitCost p T q := by
  classical
  intro q
  let tag := fun v => if h : near I v then h.choose else 0
  conv_rhs => lhs; rw [← Fintype.card_fin p.n]
  apply cover_bound (measure_ne_top_of_subset (Set.sep_subset _ _) (finite_space _ _ _)) tag
  intro i
  apply le_trans _ (strip hp I i mp T)
  apply measureReal_mono _ (measure_ne_top_of_subset (Set.sep_subset _ _) (finite_space _ _ _))
  rintro v ⟨⟨hs,h⟩,rfl⟩
  refine ⟨hs,?_⟩
  rw [show tag v = h.choose from dite_eq_left h]
  exact h.choose_spec

lemma regular_bound (hp : spec.valid p) (I : Instance p) (kp : 0 < K) {J : ℝ}
    (jp : 0 ≤ J) (fit : ready p m K J)
    {S B : Set (Point p)} (hs : vol p S ≠ ∞) (hb : vol p B ≠ ∞)
    (ok : ∀ v ∈ S, good I m K v)
    (maps : Set.MapsTo (step I.val (p.n*(m:ℝ)^8)) S B)
    (h : ∀ v ∈ S, J = 0 ∨ near I v) :
    (vol p).real S ≤ factor p K / (1+J*(p.γ/2)^2) * (vol p).real B := by
  classical
  let q := (m:ℝ)^8
  let d := width p K
  let A := Fin p.n × Labels p d
  let tag : Point p → A := fun v =>
    (if e : near I v then e.choose else 0,label I.val q m d v)
  have count : factor p K = Fintype.card A * stretchCost p K^(p.d:ℕ) := by
    unfold A Labels
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin (bins d)]
    simp only [Fintype.card_fin,Fintype.card_bool,bins,factor,stretchCost,d,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    congr 3
    ring
  rw [count,mul_div_assoc,mul_assoc]
  apply cover_bound hs tag
  rintro ⟨i,l⟩
  have pick (v) (hv : v ∈ S) (ht : tag v = (i,l)) : J = 0 ∨ |⟪v,I.val i⟫| ≤ H p := by
    rcases h v hv with e|e
    · exact Or.inl e
    right
    have he := congrArg Prod.fst ht
    simp only [tag, dite_eq_left e] at he
    rw [← he]
    exact e.choose_spec
  let W := {v ∈ S | tag v = (i,l)}
  have cp : 0 ≤ stretchCost p K := by
    have rp := (controls hp kp).1
    have gp := (geom hp).2.1
    unfold stretchCost
    positivity
  have a : (1+J*‖I.val i‖^2) * (vol p).real W ≤
      stretchCost p K^(p.d:ℕ) * (vol p).real B := by
    refine image_bound hb (F := step I.val (p.n*q)) (fun _ hv => maps hv.1)
      jp cp ?_
    rintro v ⟨hv,hv'⟩ w ⟨hw,hw'⟩
    have eq := congrArg Prod.snd (hv'.trans hw'.symm)
    apply expansion hp I kp fit i (ok v hv) eq
    exact or_and_left.mpr ⟨pick v hv hv',pick w hw hw'⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have gp := (geom hp).1
  have r := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (row_min hp I i) 2) jp
  apply le_trans _ a
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg

lemma pull (hp : spec.valid p) (I : Instance p) (kp : 0 < K) {J : ℝ}
    (jp : 0 ≤ J) (fit : ready p m K J)
    {S B : Set (Point p)} (hs : S ⊆ space p T ((m:ℝ)^8)) (hb : vol p B ≠ ∞)
    (maps : Set.MapsTo (step I.val (p.n*(m:ℝ)^8)) S B)
    (h : ∀ v ∈ S, J = 0 ∨ near I v) :
    (vol p).real S ≤ errors p/K * unitCost p T ((m:ℝ)^8) +
      factor p K / (1+J*(p.γ/2)^2) * (vol p).real B := by
  classical
  let X := space p T ((m:ℝ)^8)
  let W := {v ∈ S | good I m K v}
  let Z := {v ∈ X | ¬good I m K v}
  have sf := measure_ne_top_of_subset hs (finite_space _ _ _)
  have wf : vol p W ≠ ∞ := measure_ne_top_of_subset (Set.sep_subset _ _) sf
  have zf : vol p Z ≠ ∞ := measure_ne_top_of_subset (Set.sep_subset _ _) (finite_space _ _ _)
  have sub : S ⊆ Z ∪ W := by
    intro v hv
    exact (em (good I m K v)).symm.imp (fun e => ⟨hs hv,e⟩) (fun e => ⟨hv,e⟩)
  apply (measureReal_mono sub (measure_union_ne_top zf wf)).trans
  apply (measureReal_union_le Z W).trans
  exact add_le_add (exceptional hp I kp fit.1 T)
    (regular_bound hp I kp jp fit wf hb (fun _ hv => hv.2)
      (fun _ hv => maps hv.1) (fun v hv => h v hv.1))

end

end LongTails.Proofs.MeanLogistic
