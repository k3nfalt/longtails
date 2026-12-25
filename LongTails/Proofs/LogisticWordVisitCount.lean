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
variable {x : ι → E} {u : E} {B θ g m κ : ℝ} {N K J : ℕ}

lemma visit_count (h : Control x u B θ g m N) (n2 : 2 ≤ Fintype.card ι)
    (hc : 1 ≤ κ) (eq : g^2=1/κ) (top : total x B N < 2^K*m) (jp : 0 < J)
    (early : ∀ i : ℕ, (Fintype.card ι:ℝ)/(4*κ) < 2^(i+1)*m → K-i < J)
    (base : (Fintype.card ι:ℝ)/2 ≤ total x B 1) :
    let n := Fintype.card ι
    (N:ℝ) ≤ 2*total x B N +
      ((2*J*(K+(n-2)).choose (n-2)*(⌊64*κ⌋₊+(n-1)).choose (n-1) : ℕ) : ℝ) := by
  classical
  intro n
  let M := ⌊64*κ⌋₊
  let L := library n K J M
  let F := L.card
  have card : F = 2*J*(K+(n-2)).choose (n-2)*(M+(n-1)).choose (n-1) := by
    simp [F,L,library,card_product,card_powersetCard,mul_assoc]
  rw [← card]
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
  have codes (t : ℕ) (ht : t ∈ range (F+1)) : ∃ c ∈ L, Reads K M read c t := by
    have tf := Nat.le_of_lt_succ (mem_range.mp ht)
    obtain ⟨P,sub,val,w⟩ := ph t (Nat.zero_le _) (by omega)
    by_cases ne : P.Nonempty
    · choose! a ha using w
      obtain ⟨b,hb⟩ := ne
      have tp : 0 < σ t := Nat.zero_lt_of_lt (hσ (ha b hb).1)
      have tn := (hσ.monotone tf).trans hN
      obtain ⟨A,z,hz,sz,old,ag⟩ := h.ages tp tn n2
      have ok (i) (hi : i ∈ P) : feasible x B (σ (a i)) :=
        good _ (by have := (ha i hi).1; omega)
      have ex (i) (hi : i ∈ P) := ag (σ (a i))
        (lt_of_le_of_lt (Nat.succ_le_of_lt (hσ (Nat.lt_succ_self (a i)))) (hσ (ha i hi).1)) (ok i hi)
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
      refine masks sub val hz sz jp (W:=W) (D:=D) (fun i ii => (hd i ii).1) ?_ dp dw lo hi ?_
      · intro i ii e
        apply early
        apply lt_of_le_of_lt _ ((dw i ii).trans_lt (hi i ii))
        rw [e,div_le_iff₀ (by positivity)]
        rw [eq,one_div,← div_eq_inv_mul,div_le_iff₀ kp] at old
        linarith only [old,base.trans (total_mono x B tp)]
      · rw [← mul_sum]
        unfold M
        linarith only [sum,hc,Nat.lt_floor_add_one (64*κ)]
    · rw [not_nonempty_iff_eq_empty.mp ne] at val
      exact record val (B:=∅) (w:=fun _ => 0) (by simp)
        ⟨0,∅,jp,by simp⟩ (by simp) (by simp) (by simp [bits])
  choose! c cc using codes
  have bound : (range (F+1)).card ≤ L.card := card_le_card_of_injOn c
    (fun i hi => (cc i hi).1) (fun i hi j hj e =>
      reads_unique (show Reads K M read (c j) i by rw [← e]; exact (cc i hi).2) (cc j hj).2)
  rw [card_range] at bound
  exact Nat.not_succ_le_self F bound

end LongTails.Proofs.LogisticVisits
