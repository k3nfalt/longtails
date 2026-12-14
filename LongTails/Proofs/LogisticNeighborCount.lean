import LongTails.Proofs.LogisticNeighborPath
import Mathlib.Algebra.Order.Chebyshev

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open SeparableLogisticGraphFlux SeparableLogisticLogTransport Real

variable {d : ℕ} (C : Chain d)

def conductance (i j : Site d) : ℝ := C.π i * C.π j * edge i j

lemma conductance_nonneg (i j : Site d) : 0 ≤ conductance C i j :=
  mul_nonneg (mul_nonneg (C.pos i).le (C.pos j).le) (edge_nonneg i j)

lemma conductance_symm (i j : Site d) : conductance C i j = conductance C j i := by
  unfold conductance; rw [edge_symm i j,mul_comm (C.π i)]

lemma forward_energy (v : Site d → ℝ) :
    2*(∑ i, ∑ j, if i.val+1 = j.val then C.π i*C.π j*(v i - v j)^2 else 0) =
      energy (conductance C) v := by
  let F (i j : Site d) := if i.val+1 = j.val then C.π i*C.π j*(v i - v j)^2 else 0
  have pair (i j : Site d) : conductance C i j*(v i - v j)^2 = F i j + F j i := by
    unfold conductance edge F
    split_ifs <;> first | omega | ring
  change 2*(∑ i,∑ j,F i j) = _
  have symm : (∑ i,∑ j,F j i) = ∑ i,∑ j,F i j := Finset.sum_comm
  simp only [energy,pair,Finset.sum_add_distrib,symm,two_mul]

lemma resistance {U : ℝ} (hU : 0 < U) (hπ : ∀ i, 1/U ≤ C.π i)
    (v : Site d → ℝ) (i j : Site d) :
    (v i - v j)^2 ≤ (d * U^2 / 2) * energy (conductance C) v := by
  let p (k : ℕ) : Site d := ⟨min k d, by omega⟩
  let u (k : ℕ) := v (p k)
  let E (a b : Site d) := if a.val+1 = b.val then C.π a*C.π b*(v a - v b)^2 else 0
  have en (a b) : 0 ≤ E a b := by
    unfold E; split
    · exact mul_nonneg (mul_nonneg (C.pos a).le (C.pos b).le) (sq_nonneg _)
    · exact le_rfl
  have path (a b : ℕ) (ha : a ≤ b) (hb : b ≤ d) :
      (u b-u a)^2 ≤ (d * U^2 / 2)*energy (conductance C) v := by
    let S := Finset.Ico a b
    have inj : Set.InjOn p S := by
      intro k hk l hl he
      have hk' := (Finset.mem_Ico.mp hk).2
      have hl' := (Finset.mem_Ico.mp hl).2
      have h := congrArg Fin.val he
      dsimp only [p] at h
      omega
    have bound (k : ℕ) (hk : k ∈ S) :
        (u (k+1) - u k)^2 ≤ U^2 * ∑ l, E (p k) l := by
      have hk' := (Finset.mem_Ico.mp hk).2
      have eq : E (p k) (p (k+1)) = C.π (p k)*C.π (p (k+1))*(u (k+1)-u k)^2 := by
        unfold E u
        rw [ite_eq_left (by dsimp only [p]; omega),sub_sq_comm]
      have h := Finset.single_le_sum (f := E (p k)) (fun l _ => en _ _)
        (Finset.mem_univ (p (k+1)))
      have h1 : 1 ≤ U^2*(C.π (p k)*C.π (p (k+1))) := by
        have a := (div_le_iff₀ hU).mp (hπ (p k))
        have b := (div_le_iff₀ hU).mp (hπ (p (k+1)))
        nlinarith only [mul_le_mul a b zero_le_one (zero_le_one.trans a)]
      apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg U))
      rw [eq,← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) h1
    have sum := Finset.sum_le_sum bound
    rw [← Finset.mul_sum] at sum
    have sub : (∑ k ∈ S, ∑ l, E (p k) l) ≤ energy (conductance C) v / 2 := by
      rw [← forward_energy]
      change _ ≤ 2*(∑ i,∑ l,E i l)/2
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
        ← Finset.sum_image (f := fun i => ∑ l,E i l) inj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => Finset.sum_nonneg (fun j _ => en i j))
    have card : (S.card:ℝ) ≤ d := by
      have le : S.card ≤ d := by dsimp only [S]; rw [Nat.card_Ico]; omega
      exact_mod_cast le
    have h := sq_sum_le_card_mul_sum_sq (s := S) (f := fun k => u (k+1)-u k)
    rw [show (∑ k ∈ S, (u (k+1)-u k)) = u b - u a from Finset.sum_Ico_sub u ha] at h
    apply h.trans
    apply (mul_le_mul card (sum.trans (mul_le_mul_of_nonneg_left sub (sq_nonneg U)))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg d)).trans_eq
    ring
  have eq (k : Site d) : u k.val = v k := congrArg v (Fin.ext (min_eq_left (Nat.le_of_lt_succ k.isLt)))
  rw [← eq i,← eq j]
  rcases le_total i.val j.val with h|h
  · rw [sub_sq_comm]; exact path i.val j.val h (Nat.le_of_lt_succ j.isLt)
  · exact path j.val i.val h (Nat.le_of_lt_succ i.isLt)

namespace Path

variable {C} (P : Path C)

def ratio (i : Site d) := P.mass i / C.π i + C.B/C.s

lemma source (i : Site d) :
    0 ≤ current (conductance C) P.ratio i + C.s*C.π i*P.ratio i := by
  have h (j : Site d) :
      conductance C i j*(P.ratio i - P.ratio j) =
        P.mass i * (C.π j * edge i j) - C.π i * (edge i j * P.mass j) := by
    unfold conductance ratio
    rw [add_sub_add_right_eq_sub]
    field_simp [(C.pos i).ne',(C.pos j).ne']
  have ha : C.a i * P.mass i - (∑ j, edge i j * P.mass j) = P.f 0 i - P.f P.J i := by
    simpa only [Chain.A,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true] using P.relation i
  have hg : C.s*C.π i*P.ratio i = C.s*P.mass i + C.π i*C.B := by
    unfold ratio
    field_simp [(C.pos i).ne',C.s_pos.ne']
  rw [current,Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum, hg, eq_sub_iff_add_eq'.mpr (C.balance i).symm]
  have hl := mul_nonneg (C.pos i).le (show 0 ≤ P.f 0 i - P.f P.J i + C.B by
    linarith only [P.pos 0 (Nat.zero_le _) i, P.finish i])
  nlinarith only [hl,congrArg (fun z => C.π i*z) ha]


lemma terminal_lower {L X : ℝ} (hL : 128 ≤ L) (hX : 0 ≤ X) (hXL : X ≤ L/128)
    (hd : (d:ℝ) ≤ 5*L) (hp : ∀ i, 1/(105*L) ≤ C.π i)
    (small : C.B * exp (L/2) ≤ C.D) (dist : C.s*(5*L)*(105*L)^2 ≤ X^2) :
    C.D / (1000*C.s*exp X) ≤ P.mass (Fin.last d) := by
  have lp : 0 < L := by linarith
  have sp := C.s_pos
  have hdist : 2*C.s*(d*(105*L)^2/2) ≤ X^2 := by
    nlinarith only [dist,mul_le_mul_of_nonneg_right hd (show 0 ≤ C.s*(105*L)^2 by positivity)]
  have hpos (i) : 0 < P.ratio i :=
    add_pos_of_nonneg_of_pos (div_nonneg (P.mass_nonneg i) (C.pos i).le) (div_pos C.b_pos sp)
  have hcmp := compare (conductance C) C.π P.ratio hpos (conductance_nonneg C)
    (conductance_symm C) C.sum P.source (resistance C (by positivity : 0 < 105*L) hp)
    (by positivity) hX hdist
  have e1 : 1 ≤ exp X := one_le_exp hX
  have room : 44*exp X ≤ exp (L/2) := by
    have h : 44 ≤ exp (L/2-X) :=
      le_trans (by linarith : (44:ℝ) ≤ L/2-X+1) (add_one_le_exp _)
    rwa [exp_sub,le_div_iff₀ (exp_pos X)] at h
  have hsmall : exp X*(C.B/C.s) ≤ P.total/2 := by
    rw [← mul_div_assoc,div_le_iff₀ sp]
    nlinarith only [P.total_lower,small,mul_le_mul_of_nonneg_left room C.b_pos.le]
  have hm := (masses C.π P.mass e1 (div_pos C.b_pos sp).le C.pos C.sum P.sum_mass
    hsmall hcmp (Fin.last d)).1
  refine le_trans ?_ hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht : 0 ≤ C.s*P.total := (div_pos C.d_pos (by norm_num : (0:ℝ)<22)).le.trans P.total_lower
  rw [← mul_assoc C.D 2,← mul_assoc (C.π _ * P.total)]
  apply mul_le_mul_of_nonneg_right _ (exp_pos X).le
  nlinarith only [P.total_lower,mul_le_mul_of_nonneg_right C.last ht,C.d_pos]

lemma duration {H L κ X : ℝ} (hH : 0 < H) (hL : 128 ≤ L) (hk : 0 < κ)
    (hs : C.s = 4/κ) (hb : C.B = 8192*C.h*sqrt L/H)
    (hX : 0 ≤ X) (hXL : X ≤ L/128) (hd : (d:ℝ) ≤ 5*L) (hp : ∀ i, 1/(105*L) ≤ C.π i)
    (small : C.B * exp (L/2) ≤ C.D) (dist : C.s*(5*L)*(105*L)^2 ≤ X^2) :
    κ*H/(2^64*sqrt L*exp X) ≤ P.J := by
  have low := (P.terminal_lower hL hX hXL hd hp small dist).trans P.terminal_mass
  have b := C.b_pos
  have h := C.h_pos
  have lp : 0 < L := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 100*C.B)
  refine le_trans ?_ low
  rw [C.d_eq,hs,hb]
  field_simp
  norm_num

end Path

def attenuation (L κ : ℝ) := 500*L*sqrt L/sqrt κ

lemma attenuation_bounds {L κ : ℝ} (hL : 128 ≤ L) (hκ : 2^32*L ≤ κ) :
    0 ≤ attenuation L κ ∧ attenuation L κ ≤ L/128 ∧
    4/κ*(5*L)*(105*L)^2 ≤ (attenuation L κ)^2 := by
  have lp : 0 < L := by linarith
  have kp : 0 < κ := by linarith
  unfold attenuation
  have he : (500*L*sqrt L/sqrt κ)^2 = (500*L)^2*L/κ := by
    rw [div_pow,mul_pow,sq_sqrt kp.le,sq_sqrt lp.le]
  refine ⟨by positivity,?_,?_⟩
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [he,div_le_iff₀ kp]
    nlinarith only [mul_le_mul_of_nonneg_left hκ (sq_nonneg L),pow_pos lp 3]
  · rw [he]
    field_simp
    norm_num

end LongTails.Proofs.LogisticNeighbor
