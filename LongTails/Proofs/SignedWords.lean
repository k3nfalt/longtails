import LongTails.Proofs.SignedProfit
import LongTails.Proofs.SignedMix

noncomputable section

open Real LongTails.Proofs.SignedGate LongTails.Proofs.SignedPower
open LongTails.Proofs.SignedPair LongTails.Proofs.SignedWindow LongTails.Proofs.SignedMenu

namespace LongTails.Proofs.SignedWords

variable {m n : ℕ} {t τ : ℝ}

def word (s : Supply) (ht : 0 < t) (w : Fin n → Options m) : List Stage :=
  List.ofFn fun i => stage s ht (w i)

def mass (w : Fin n → Options m) : ℝ := ∏ i, prob (w i)

lemma mass_nn (w : Fin n → Options m) : 0 ≤ mass w :=
  Finset.prod_nonneg fun _ _ => prob_nn _

lemma mass_sum (m n : ℕ) : (∑ w : Fin n → Options m, mass w) ≤ 1 := by
  have he := Fintype.prod_sum (fun (_ : Fin n) (i : Options m) => prob i)
  unfold mass
  rw [← he]
  rw [Finset.prod_const]
  exact pow_le_one₀ (Finset.sum_nonneg fun i _ => prob_nn i) (prob_sum m)

lemma mult_pos (bs : List Stage) : 0 < multiplier bs := by
  induction bs with
  | nil => simp [multiplier]
  | cons b bs ih =>
    exact mul_pos (sq_pos_of_pos b.d.gain_pos) ih

lemma word_exists (s : Supply) (ht : 0 < t)
    (bs : List Block) (hb : ∀ b ∈ bs, fits t b) (hu : total t s.ζ bs ≤ 241*m)
    (suf : List ℝ) (hp : paid τ suf) :
    ∃ w : Fin bs.length → Options m, works τ (word s ht w) (bs.flatMap trace ++ suf) ∧
      exp (4*bs.length - total t s.ζ bs/1000) ≤ mass w * multiplier (word s ht w) := by
  induction bs with
  | nil =>
    refine ⟨Fin.elim0, ?_⟩
    simpa [word, total, mass, multiplier, works] using hp
  | cons b bs ih =>
    rw [List.forall_mem_cons] at hb
    have hl : 0 ≤ total t s.ζ bs := List.sum_nonneg fun _ hx => by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      exact price_nn s.hz u
    have hn := price_nn (t := t) s.hz b
    change price t s.ζ b + total t s.ζ bs ≤ _ at hu
    obtain ⟨i,hi,he⟩ := pick s ht m b hb.1 (by linarith)
    obtain ⟨w,hw,hg⟩ := ih hb.2 (by linarith)
    let v : Fin (bs.length+1) → Options m := Fin.cons i w
    have hv : word s ht v = stage s ht i :: word s ht w := by simp [v, word, List.ofFn_succ]
    have hm : mass v = prob i * mass w := by simp [mass, v, Fin.prod_univ_succ]
    rw [List.length_cons]
    refine ⟨v, ?_, ?_⟩
    · rw [hv, works, List.flatMap_cons, List.append_assoc]
      exact ⟨b.gap,b.jump,_,rfl,hi,hw⟩
    · rw [hv, hm, show total t s.ζ (b::bs) = price t s.ζ b + total t s.ζ bs from rfl,
        show multiplier (stage s ht i :: word s ht w) =
          (stage s ht i).d.gain^2 * multiplier (word s ht w) from rfl]
      push_cast
      rw [show (4:ℝ) * (bs.length+1) - (price t s.ζ b + total t s.ζ bs)/1000 =
        (4-price t s.ζ b/1000) + (4*bs.length-total t s.ζ bs/1000) by ring, exp_add]
      exact (mul_le_mul he hg (exp_pos _).le ((exp_pos _).le.trans he)).trans_eq (by ring)

def payout (s : Supply) (ht : 0 < t) (τ : ℝ) (m : ℕ) (o : Stage) (h : List ℝ) : ℝ :=
  ∑ w : Fin m → Options m, mass w * reward τ (o :: word s ht w) h

lemma payout_nn (s : Supply) (ht : 0 < t) (htau : 0 < τ) (m : ℕ) (o : Stage) (h : List ℝ) :
    0 ≤ payout s ht τ m o h := by
  apply Finset.sum_nonneg
  intro w _
  refine mul_nonneg (mass_nn _) ?_
  unfold reward
  split_ifs
  · exact mul_nonneg (mult_pos _).le (by positivity)
  · exact le_rfl

lemma payout_budget (s : Supply) (ht : 0 < t) (htau : 0 < τ) (m : ℕ) (o : Stage)
    (ho : Stage.ok (L s) (M s) (1/t^2) o)
    (hc : (m+(1:ℝ)) * (1/t^2 * overhead (L s) (M s)) + τ*33 ≤ 1) :
    provides (payout s ht τ m o) 1 := by
  refine provides.mix mass mass_nn (mass_sum m m)
    (fun w => reward τ (o :: word s ht w)) ?_
  intro w
  apply provides_chain htau (zero_le_one.trans (L1 s)) (r := 1/t^2) (M := M s)
  · rw [List.forall_mem_cons]
    refine ⟨ho,?_⟩
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact option_ok s ht (w i)
  · simpa [word] using hc

lemma payout_wins (s : Supply) (ht : 0 < t) (htau : 0 < τ) (m : ℕ) (o : Stage)
    (pre : List ℝ) (a : ℝ) (ho : o.d.sends pre a)
    (bs : List Block) (hb : ∀ b ∈ bs, fits t b) (hlen : bs.length = m)
    (hu : total t s.ζ bs ≤ 241*m) (suf : List ℝ) (hp : paid τ suf) :
    exp (3*m) * (o.d.gain^2 * (τ/2)) ≤
      payout s ht τ m o (pre ++ a :: (bs.flatMap trace ++ suf)) := by
  subst m
  obtain ⟨w,hw,he⟩ := word_exists s ht bs hb hu suf hp
  have hx : works τ (o :: word s ht w) (pre ++ a :: (bs.flatMap trace ++ suf)) :=
    ⟨pre,a,_,by simp,ho,hw⟩
  have hi : exp (3*bs.length) ≤ mass w * multiplier (word s ht w) :=
    (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) bs.length])).trans he
  unfold payout
  refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin bs.length → Options bs.length =>
    mass v * reward τ (o :: word s ht v) (pre ++ a :: (bs.flatMap trace ++ suf))) ?_
      (Finset.mem_univ w))
  · rw [reward, ite_eq_left hx, show multiplier (o :: word s ht w) =
        o.d.gain^2 * multiplier (word s ht w) from rfl]
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ o.d.gain^2 * (τ/2))).trans_eq
      (by ring)
  intro v _
  refine mul_nonneg (mass_nn _) ?_
  unfold reward
  split_ifs
  · exact mul_nonneg (mult_pos _).le (by positivity)
  · exact le_rfl

end LongTails.Proofs.SignedWords
