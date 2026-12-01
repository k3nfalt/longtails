import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

open Module Finset

namespace LongTails.Proofs.BatchedOrderNet

lemma finite_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ V : Finset E, V.card ≤ 5 ^ finrank ℝ E ∧ (∀ v ∈ V, ‖v‖ ≤ 1) ∧
      ∀ x : E, ‖x‖ ≤ 1 → ∃ v ∈ V, ‖x - v‖ ≤ 1 / 2 := by
  classical
  let good := fun s : Finset E => (∀ v ∈ s, ‖v‖ ≤ 2) ∧
    ∀ v ∈ s, ∀ w ∈ s, v ≠ w → 1 ≤ ‖v - w‖
  let Q := fun n => ∃ s : Finset E, s.card = n ∧ good s
  let N := 5 ^ finrank ℝ E
  have bdd {n : ℕ} (hn : Q n) : n ≤ N := by
    obtain ⟨s, rfl, hb, hs⟩ := hn
    exact Besicovitch.card_le_of_separated s hb hs
  have h0 : Q 0 := ⟨∅, rfl, by simp [good]⟩
  obtain ⟨s, hs, hgood⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le N) h0
  let halve := fun x : E => (1 / 2 : ℝ) • x
  refine ⟨s.image halve, card_image_le.trans (hs.le.trans (Nat.findGreatest_le _)), ?_, ?_⟩
  · intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
    have hy2 := hgood.1 y hy
    dsimp [halve]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  · intro x hx
    let y := (2 : ℝ) • x
    have hy : ‖y‖ ≤ 2 := by
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hc : ∃ v ∈ s, ‖v - y‖ ≤ 1 := by
      by_contra! h
      have hyn : y ∉ s := fun hy' => by simpa using (lt_trans zero_lt_one (h y hy'))
      have hp : good (insert y s) := by
        refine ⟨fun v hv => ?_, fun v hv w hw hne => ?_⟩
        · rcases mem_insert.mp hv with rfl | hv
          · exact hy
          · exact hgood.1 _ hv
        · rcases mem_insert.mp hv with rfl | hv <;> rcases mem_insert.mp hw with rfl | hw
          · exact (hne rfl).elim
          · simpa [norm_sub_rev] using (h _ hw).le
          · exact (h _ hv).le
          · exact hgood.2 _ hv _ hw hne
      have hc' : Q (s.card + 1) := ⟨insert y s, card_insert_of_notMem hyn, hp⟩
      have := Nat.le_findGreatest (bdd hc') hc'
      omega
    obtain ⟨v, hv, hvy⟩ := hc
    refine ⟨halve v, mem_image_of_mem _ hv, ?_⟩
    have he : x - halve v = (1 / 2 : ℝ) • (y - v) := by dsimp [halve, y]; module
    rw [he, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev y v]
    linarith

lemma finite_cover_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) : ∃ S : Finset E, S.card ≤ (5 ^ finrank ℝ E)^k ∧
      ∀ x : E, ‖x‖ ≤ 1 → ∃ v ∈ S, ‖x - v‖ ≤ 1 / (2 : ℝ)^k := by
  classical
  obtain ⟨V,hV,_,hcover⟩ := finite_cover (E := E)
  induction k with
  | zero =>
    exact ⟨{0},by simp, fun x hx => ⟨0,by simp,by simpa using hx⟩⟩
  | succ k ih =>
    obtain ⟨S,hS,hs⟩ := ih
    let join := fun p : E × E => p.1 + (1/2 : ℝ) • p.2
    refine ⟨(V ×ˢ S).image join, card_image_le.trans ?_, ?_⟩
    · rw [card_product, pow_succ']
      exact Nat.mul_le_mul hV hS
    · intro x hx
      obtain ⟨v,hv,hxv⟩ := hcover x hx
      have hz : ‖(2 : ℝ) • (x - v)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      obtain ⟨s,hs',hxs⟩ := hs _ hz
      refine ⟨join (v,s),mem_image_of_mem _ (mem_product.mpr ⟨hv,hs'⟩),?_⟩
      rw [show x - join (v,s) = (1/2 : ℝ) • ((2 : ℝ) • (x-v)-s) by dsimp [join]; module,
        norm_smul, Real.norm_of_nonneg (by norm_num), pow_succ]
      exact (mul_le_mul_of_nonneg_left hxs (by norm_num : 0 ≤ (1/2 : ℝ))).trans_eq (by ring)

lemma ball_candidates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : ℝ} (hR : 0 < R) (k : ℕ) : ∃ S : Finset E,
      S.card ≤ (5 ^ finrank ℝ E)^k ∧ (∀ v ∈ S, ‖v‖ ≤ R) ∧
      ∀ x : E, ‖x‖ ≤ R → ∃ v ∈ S, ‖x - v‖ ≤ 2 * R / (2 : ℝ)^k := by
  classical
  obtain ⟨V,hV,cover⟩ := finite_cover_pow (E := E) k
  let good := fun (v y : E) => ‖y‖ ≤ R ∧ ‖y - R • v‖ ≤ R / (2 : ℝ)^k
  let rep := fun v => if h : ∃ y, good v y then h.choose else 0
  have hrep v (h : ∃ y, good v y) : good v (rep v) := by
    simpa [rep,h] using h.choose_spec
  refine ⟨V.image rep,card_image_le.trans hV,?_,?_⟩
  · intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    by_cases hh : ∃ y, good v y
    · exact (hrep v hh).1
    · simpa [rep,hh] using hR.le
  · intro x hx
    have hx' : ‖R⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),← div_eq_inv_mul,
        div_le_one hR]
      exact hx
    obtain ⟨v,hv,hd⟩ := cover _ hx'
    have he : x - R • v = R • (R⁻¹ • x - v) := by rw [smul_sub,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    have hxv : good v x := ⟨hx,by
      rw [he,norm_smul,Real.norm_of_nonneg hR.le]
      exact (mul_le_mul_of_nonneg_left hd hR.le).trans_eq (by ring)⟩
    have hr := (hrep v ⟨x,hxv⟩).2
    refine ⟨rep v, mem_image_of_mem _ hv,(norm_sub_le_norm_sub_add_norm_sub x (R • v) (rep v)).trans ?_⟩
    rw [norm_sub_rev (R • v) (rep v)]
    exact (add_le_add hxv.2 hr).trans_eq (by ring)

end LongTails.Proofs.BatchedOrderNet
