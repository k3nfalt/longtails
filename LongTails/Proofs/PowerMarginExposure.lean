import LongTails.Proofs.PowerMarginLogBook
import LongTails.Proofs.PowerMarginCarrier

open Real Set
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginExposure

open PowerMarginLogBook EuclideanGridNet

variable {n : ℕ} {A : Point n →L[ℝ] Point n}

open Classical in
noncomputable def record (A : Point n →L[ℝ] Point n) : List (Entry n) → List (Entry n)
  | [] => []
  | z::l =>
      let m := record A l
      if failure A (encode m) z then z::m else m

noncomputable def cold (A : Point n →L[ℝ] Point n) (l : List (Entry n)) :=
  live (encode (record A l))

lemma logs (l : List (Entry n)) :
    Bad A (record A l) ∧ ∀ z ∈ record A l, z ∈ l := by
  induction l with
  | nil => simp [record,Bad]
  | cons z l ih =>
    simp only [record]
    split
    next h =>
      refine ⟨⟨ih.1,h⟩,?_⟩
      intro u hu
      rw [List.mem_cons] at hu ⊢
      exact hu.imp_right (ih.2 u)
    exact ⟨ih.1,fun u hu => List.mem_cons_of_mem _ (ih.2 _ hu)⟩

lemma smaller {U V : Submodule ℝ (Point n)} (h : U ≤ V) (x : Point n) :
    U.starProjection (V.starProjection x) = U.starProjection x :=
  DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) x

lemma append (l r : List (Entry n)) : cold A (r ++ l) ≤ cold A l := by
  induction r with
  | nil => exact le_rfl
  | cons z r ih =>
    apply le_trans _ ih
    simp only [List.cons_append,cold,record]
    split
    · rw [encode]; exact nested _ _
    exact le_rfl

lemma all_bounded (l : List (Entry n)) (z : Entry n) (hz : z ∈ l) :
    ‖(cold A l).starProjection z.1‖ ≤ 1024*‖A z.1-z.2‖ := by
  induction l with
  | nil => simp at hz
  | cons x l ih =>
    rcases List.mem_cons.mp hz with he | hh
    · subst x
      simp only [cold,record]
      split
      next h =>
        simp only [encode]
        have hpos : 0 < ‖(cold A l).starProjection z.1‖ := lt_of_le_of_lt (by positivity) h
        have hm : z.1 ∈ Submodule.span ℝ
            (Prod.fst '' {p | p ∈ put (encode (record A l)) z :: encode (record A l)}) := by
          let c := 16/‖(cold A l).starProjection z.1‖
          have hp : 0 < c := by unfold c; positivity
          rw [← inv_smul_smul₀ hp.ne' z.1]
          apply Submodule.smul_mem
          exact Submodule.subset_span ⟨_,List.mem_cons_self,rfl⟩
        have he := congrArg norm (Submodule.starProjection_orthogonal_apply_eq_zero hm)
        exact he.le.trans (by rw [norm_zero]; positivity)
      next h => exact le_of_not_gt h
    have h : cold A (x::l) ≤ cold A l := append l [x]
    rw [← smaller h z.1]
    exact (Submodule.norm_starProjection_apply_le _ _).trans (ih hh)

lemma called (l : List (Entry n)) :
    Module.finrank ℝ (cold A l)ᗮ ≤ (record A l).length := by
  unfold cold
  simpa only [length] using small_rank (encode (record A l))

lemma take_last {l : List (Entry n)} (hl : Bad A l) (k : ℕ) (hk : k ≤ l.length) :
    ∃ m : List (Entry n), Bad A m ∧ m.length = k ∧ ∀ z ∈ m, z ∈ l := by
  induction l with
  | nil => exact ⟨[],hl,by simp_all,fun _ h => h⟩
  | cons x l ih =>
    by_cases he : k = (x::l).length
    · exact ⟨_,hl,he.symm,fun _ h => h⟩
    rw [Bad] at hl
    obtain ⟨m,hm,ha,hb⟩ := ih hl.1 (by simp only [List.length_cons] at hk he; omega)
    exact ⟨m,hm,ha,fun z h => List.mem_cons_of_mem _ (hb z h)⟩

variable {ι S T : Type} [Fintype ι] [Fintype S] [Fintype T]

omit [Fintype ι] in
lemma code {l : List (Entry n)} {k : ℕ} (hl : k ≤ (record A l).length)
    {x : ι → Entry n} (hx : ∀ z ∈ l, ∃ i, x i = z) :
    ∃ s : Fin k → ι, Bad A (List.ofFn fun i => x (s i)) := by
  obtain ⟨m,hm,hk,hh⟩ := take_last (logs (A:=A) l).1 k hl
  subst k
  have he (i : Fin m.length) : ∃ j, x j = m.get i :=
    hx _ ((logs l (A:=A)).2 _ (hh _ (List.get_mem m i)))
  choose s hs using he
  exact ⟨s,by simp_rw [hs,List.ofFn_get]; exact hm⟩

open Classical in
lemma choice (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (x : S → T → ι → Entry n) {k : ℕ} (hn : 1 ≤ n)
    (hc : (Fintype.card T:ℝ)*(Fintype.card ι:ℝ)^k * Real.exp (-(n:ℝ)*k/2) ≤ 1/64) :
    ∃ (A : Point n →L[ℝ] Point n) (B : S → Prop), ‖A‖ ≤ 1 ∧
      (∑ i, if B i then w i else 0) ≤ 1/16 ∧ ∀ i, ¬ B i → ∀ j (l : List (Entry n)),
        (∀ z ∈ l, ∃ u, x i j u = z) → Module.finrank ℝ (cold A l)ᗮ < k := by
  let L (i : S) (u : T × (Fin k → ι)) := List.ofFn fun t => x i u.1 (u.2 t)
  obtain ⟨A,ha,hb⟩ := avoid w hw hw' (k:=k) L (by simp [L]) hn
    (by simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
          using hc)
  refine ⟨A,fun i => ∃ u, Bad A (L i u),ha,by convert hb using 2; congr! 2,?_⟩
  intro i hi j l hl
  apply lt_of_le_of_lt (called l)
  apply lt_of_not_ge
  intro he
  obtain ⟨s,hs⟩ := code he hl
  exact hi ⟨(j,s),hs⟩

end LongTails.Proofs.PowerMarginExposure
