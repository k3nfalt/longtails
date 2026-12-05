import LongTails.Proofs.SeparableLogisticRelay.RelayThresholdDose
namespace LogisticUniformRelay
open Real Set
lemma waiting_length {B y0 yref β βref:ℝ} (large:10^50≤B)
    (y:-(68/100)*Real.log B≤y0) (neg:y0≤0) (near:|y0-yref|≤1/50)
    (bref:βref∈Icc (1/2000:ℝ) (1/1000)) (close:|β-βref|≤1/B):
    let K:=⌈(40-yref)/βref⌉₊
    (K:ℝ)≤B/1000 ∧ y0+β*K∈Icc (39:ℝ) 41:=by
  intro K
  have bp:0<B:=by linarith only [large]
  have ref:0<βref:=by linarith only [bref.1]
  have num:0≤40-yref:=by linarith only [(abs_le.mp near).1,neg]
  have log:Real.log B≤B/10^8:=by
    have hh:=Real.log_le_sub_one_of_pos (div_pos bp (by norm_num:(0:ℝ)<10^10))
    rw [Real.log_div bp.ne' (by norm_num),Real.log_pow] at hh
    linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10),large]
  have ceil:40-yref≤(K:ℝ)*βref:=(div_le_iff₀ ref).mp (Nat.le_ceil _)
  have ceil':(K:ℝ)*βref≤40-yref+βref:=by
    have q:=mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg num ref.le)).le ref.le
    rw [add_mul,div_mul_cancel₀ _ ref.ne',one_mul] at q;exact q
  have cap:(K:ℝ)≤B/1000:=by nlinarith only [mul_le_mul_of_nonneg_left bref.1 (Nat.cast_nonneg (α:=ℝ) K),ceil',(abs_le.mp near).2,log,y,large,bref.2]
  have delta:|(β-βref)*(K:ℝ)|≤1/1000:=by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) K)]
    have v:=mul_le_mul close cap (Nat.cast_nonneg (α:=ℝ) K) (one_div_nonneg.mpr bp.le)
    calc _≤_:=v
         _=1/1000:=by field_simp
  exact ⟨cap,⟨by nlinarith only [ceil,(abs_le.mp near).1,(abs_le.mp delta).1],by nlinarith only [ceil',(abs_le.mp near).2,(abs_le.mp delta).2,bref.2]⟩⟩
lemma ignite {B β:ℝ} (b:0≤β) (bs:β≤1/1000) (bp:1≤B) (K:ℕ) (y r q v:ℕ→ℝ) (cap:(K:ℝ)≤B/1000)
    (tube:y 0+β*K∈Icc (39:ℝ) 41) (rise:∀i<K,y i≤y (i+1))
    (v0:∀i<K,v i∈Icc (0:ℝ) 4) (rate:∀i<K,q i=1/(1+Real.exp (y i)*v i))
    (leak:∀i<K,r i∈Icc (0:ℝ) (1/B)) (small:100≤B)
    (step:∀i<K,y (i+1)=y i+β*(q i-4*r i)) (top:y K≤41):y K∈Icc (0:ℝ) 41:=by
  refine ⟨?_,top⟩
  by_contra! neg
  have upto (i n:ℕ) (a:i≤n) (b:n≤K):y i≤y n:=by
    induction n with
    | zero=>have z:i=0:=by omega
            rw [z]
    | succ n ih=>
      rcases lt_or_eq_of_le a with t|rfl
      · exact (ih (by omega) (by omega)).trans (rise n (by omega))
      · exact le_rfl
  have lim (i:ℕ) (t:i<K):y i≤0:=(upto i K t.le le_rfl).trans neg.le
  have pos:0<B:=by linarith only [bp]
  have ok:1/B≤1/100:=one_div_le_one_div_of_le (by norm_num) small
  have loss (i:ℕ) (h:i≤K):β*i-(y i-y 0)≤32*(Real.exp (y i)-Real.exp (y 0))+4*β*i/B:=by
    induction i with
    | zero=>simp
    | succ i ih=>
      have t:i<K:=by omega
      obtain ⟨cost,_,_⟩:=captured_dose b (lim i t) (v0 i t) (rate i t) ⟨(leak i t).1,(leak i t).2.trans ok⟩ (step i t)
      have ghost:=mul_le_mul_of_nonneg_left (leak i t).2 (show 0≤4*β by positivity)
      have prev:=ih t.le
      rw [Nat.cast_succ]
      simp only [div_eq_mul_inv,one_mul] at prev ghost ⊢
      nlinarith only [cost,prev,ghost]
  have sum:=loss K le_rfl
  have tiny:4*β*K/B≤1:=by rw [div_le_iff₀ pos];nlinarith only [mul_le_mul_of_nonneg_right bs (Nat.cast_nonneg (α:=ℝ) K),cap,bp]
  linarith only [sum,tiny,Real.exp_le_one_iff.mpr neg.le,(Real.exp_pos (y 0)),tube.1,neg]
end LogisticUniformRelay
