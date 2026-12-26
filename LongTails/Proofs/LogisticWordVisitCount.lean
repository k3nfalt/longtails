import LongTails.Proofs.LogisticWordAges
import LongTails.Proofs.LogisticWordEnergy
import LongTails.Proofs.LogisticWordMasks

open scoped RealInnerProductSpace
open Finset
open LongTails.Proofs.SeparableLogisticCoverage
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.LogisticMissCounting
namespace LongTails.Proofs.LogisticVisits

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
variable {x : ι → E} {u : E} {B θ g m κ : ℝ} {N K : ℕ}

lemma visit_count (h : Control x u B θ g m N)
    (hc : 1 ≤ κ) (eq : g^2=1/κ) (top : total x B N < 2^K*m) :
    let n := Fintype.card ι
    (N:ℝ) ≤ 2*total x B N + ((K+⌊20*κ⌋₊+2*n).choose (2*n):ℝ) := by
  classical
  intro n
  let L := records (2*n) (K+⌊20*κ⌋₊) true
  let F := L.card
  suffices (N:ℝ) ≤ 2*total x B N + F from
    this.trans (add_le_add le_rfl (Nat.cast_le.mpr (records_card ..)))
  by_contra! large
  obtain ⟨σ,hσ,hN,good⟩ := SeparableLogisticFeasibleTimes.selected x h.bp.le N F large
  let S := fun i => total x B (σ i)
  have mono : Monotone S := fun _ _ hij => total_mono x B (hσ.monotone hij)
  have gap : ∀ i j, i<j → j≤F → m ≤ S j-S i :=
    fun _ _ l b => h.gap (hσ l) ((hσ.monotone b).trans hN)
  have span : S (0+F)-S 0<2^K*m := by
    rw [zero_add]
    have p : 0 ≤ S 0 := (norm_nonneg _).trans (norm_point_le x B h.norm _)
    exact (sub_le_self _ p).trans_lt ((total_mono x B hN).trans_lt top)
  obtain ⟨read,_,ph⟩ := paths S mono h.mp gap K 0 F (by omega) span
  have codes (t : ℕ) (ht : t ∈ range (F+1)) : t ∈ L.image read := by
    have tf := Nat.le_of_lt_succ (mem_range.mp ht)
    obtain ⟨P,sub,val,w⟩ := ph t (Nat.zero_le _) (by omega)
    apply mem_image.mpr
    refine ⟨bits P,?_,val⟩
    by_cases ne : P.Nonempty
    · choose! a ha using w
      obtain ⟨b,hb⟩ := ne
      have tp : 0 < σ t := Nat.zero_lt_of_lt (hσ (ha b hb).1)
      have tn := (hσ.monotone tf).trans hN
      obtain ⟨A,sz,ag⟩ := h.ages tp tn
      have ok (i) (hi : i ∈ P) : feasible x B (σ (a i)) :=
        good _ (by have := (ha i hi).1; omega)
      have ex (i) (hi : i ∈ P) := ag (σ (a i)) (hσ (ha i hi).1)
      choose! D hd using ex
      let W := fun i => S t-S (a i)
      let V := fun i => point x B (σ t)-point x B (σ (a i))
      have dp (i) (hi : i ∈ P) := h.mp.trans_le (hd i hi).2.1
      have dw (i) (hi : i ∈ P) : D i ≤ W i := (hd i hi).2.2.1
      have lo (i) (hi : i ∈ P) : 2^i*m ≤ W i := (ha i hi).2.1
      have hi (i) (hi : i ∈ P) : W i < 2^(i+1)*m := (ha i hi).2.2
      have est (i) (ii : i ∈ P) (j) (jj : j ∈ P) : ⟪V i,V j⟫ ≤ 2*D j*W j :=
        (hd j jj).2.2.2 _ (ok i ii)
      have sep (i) (ii : i ∈ P) : g*W i ≤ ⟪u,V i⟫ :=
        h.along (hσ.monotone (by have := (ha i ii).1; omega))
      have kp := zero_lt_one.trans_le hc
      have sum := ratio_sum h.mp h.gp eq kp h.unit dp lo hi est sep
      refine masks sub sz (W:=W) (D:=D) (fun i ii => (hd i ii).1) dp dw lo hi ?_
      rw [← mul_sum]
      linarith only [sum]
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simpa only [bits,sum_empty] using records_zero (2*n) (K+⌊20*κ⌋₊) true
  have bound : (range (F+1)).card ≤ L.card := (card_le_card codes).trans card_image_le
  rw [card_range] at bound
  exact Nat.not_succ_le_self F bound

end LongTails.Proofs.LogisticVisits
