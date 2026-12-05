import LongTails.Proofs.SeparableLogisticScalarReceipt

namespace LongTails.Proofs.SeparableLogisticScalarGrouping

open LogisticRenewal.Isotonic SeparableLogisticScalarChunks SeparableLogisticScalarReceipt

noncomputable def cuts (I:Finset ℕ) (N:ℕ) : ℕ→ℕ
  | 0=>0
  | k+1=>if h:k<I.card then I.orderEmbOfFin rfl ⟨k,h⟩+1 else N+k+1

lemma stops (I:Finset ℕ) {N:ℕ} (sub:I⊆Finset.range N) :
    cuts I N 0=0 ∧ StrictMono (cuts I N) ∧ ∀k<I.card,∃i∈I,cuts I N (k+1)=i+1 := by
  have lookup k (h:k<I.card):I.orderEmbOfFin rfl ⟨k,h⟩∈I := Finset.orderEmbOfFin_mem _ _ _
  refine ⟨rfl,strictMono_nat_of_lt_succ (fun k=>?_ ),fun k h=>⟨_,lookup k h,by simp [cuts,h]⟩⟩
  cases k with
  | zero => simp only [cuts];split <;>omega
  | succ k=>
    by_cases hk:k<I.card
    · have hi:=Finset.mem_range.mp (sub (lookup k hk))
      by_cases hn:k+1<I.card
      · have more: I.orderEmbOfFin rfl ⟨k,hk⟩ < I.orderEmbOfFin rfl ⟨k+1,hn⟩ :=
          (I.orderEmbOfFin rfl).strictMono (show (⟨k,hk⟩:Fin I.card)<⟨k+1,hn⟩ from Nat.lt_succ_self k)
        simpa only [cuts,dite_eq_left hk,dite_eq_left hn,Nat.add_lt_add_iff_right] using more
      · simp only [cuts,dite_eq_left hk,dite_eq_right hn];omega
    · have hn:¬k+1<I.card:=by omega
      simp only [cuts,dite_eq_right hk,dite_eq_right hn];omega

def phase (f:ℕ→ℕ) (i:ℕ) := ((Finset.range (i+1)).filter (fun j=>f (j+1)≤ i)).card

lemma phases (f:ℕ→ℕ) (inc:StrictMono f) :
    Monotone (phase f) ∧ ∀j i,i∈Finset.Ico (f j) (f (j+1)) → phase f i=j := by
  constructor
  · intro i j ij;apply Finset.card_le_card;intro k hk
    obtain ⟨m,h⟩:=Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.range_mono (by omega) m,h.trans ij⟩
  · intro j i hi
    obtain ⟨lo,up⟩:=Finset.mem_Ico.mp hi
    have id:(Finset.range (i+1)).filter (fun k=>f (k+1)≤ i)=Finset.range j := by
      ext k;rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
      constructor
      · rintro ⟨_,z⟩
        by_contra! bad
        exact (not_lt_of_ge ((inc.monotone (Nat.succ_le_succ bad)).trans z)) up
      · intro z
        have ji:j≤ i:=(inc.id_le j).trans lo
        exact ⟨by omega,(inc.monotone z).trans lo⟩
    simp [phase,id]

lemma join (f:ℕ→ℕ) (inc:StrictMono f) (zero:f 0=0) (v:ℕ→ℝ) (l:ℕ) :
    (∑j∈Finset.range l,∑i∈Finset.Ico (f j) (f (j+1)),v i)=∑i∈Finset.range (f l),v i := by
  induction l with
  | zero=>simp [zero]
  | succ l ih=>rw [Finset.sum_range_succ,ih];exact Finset.sum_range_add_sum_Ico _ (inc.monotone (Nat.le_succ l))

lemma compress (a F:ℕ→ℝ) (f:ℕ→ℕ) (zero:f 0=0) (inc:StrictMono f) (L:ℕ) {C:ℝ} (cn:0≤C)
    (en:∀j<L,(∑i∈Finset.Ico (f j) (f (j+1)),F i*(a i)^2)≤(mass a (f j) (f (j+1)))^2)
    (cost:∀j<L,∀v:ℕ→ℝ,(∀i,0≤v i)→Monotone v→adjusted a F (f (j+1)) v≤C) :
    ∀l≤L,∀u:ℕ→ℝ,(∀i,0≤u i)→Monotone u→fee (fun j=>mass a (f j) (f (j+1))) l u≤C := by
  intro l hl u un um
  cases l with
  | zero=>simpa [fee] using cn
  | succ l=>
    let v:=fun i=>u (phase f i)
    have vm:Monotone v:=um.comp (phases f inc).1
    have old:=cost l (by omega) v (fun _=>un _) vm
    unfold adjusted at old
    rw [←join f inc zero] at old
    apply le_trans _ old
    apply Finset.sum_le_sum;intro j hj
    have owner i (hi:i∈Finset.Ico (f j) (f (j+1))):v i=u j:=congrArg u ((phases f inc).2 j i hi)
    have line i (hi:i∈Finset.Ico (f j) (f (j+1))):
      contact (v i*a i)-(F i-1)*(a i*v i)^2=(2*u j)*a i-(u j)^2*(F i*(a i)^2) := by rw [owner i hi];dsimp [contact];ring
    rw [Finset.sum_congr rfl line,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
    have e:=mul_le_mul_of_nonneg_left (en j (by have := Finset.mem_range.mp hj;omega)) (sq_nonneg (u j))
    dsimp only [contact,mass] at *
    nlinarith only [e]

end LongTails.Proofs.SeparableLogisticScalarGrouping
