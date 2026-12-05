import LongTails.Proofs.SeparableLogisticIsotonic.PeriodRegular
namespace LogisticRenewal.Motif.Ladder
noncomputable section
open LogisticRenewal.Thermal
lemma rungle {Q a:ℝ} (q:2≤Q) (ap:0≤a) {k l:ℕ} (hl:l≤k): rung Q a k l≤a:=by
  have qp:0<Q:=by linarith
  rw [←sum_rung (a:=a) qp k];change rung Q (∑i∈Finset.range (k+1),rung Q a k i) k l≤_
  rw [sum_rung qp]
  exact (Finset.single_le_sum (fun i _=>show 0≤rung Q a k i from div_nonneg (mul_nonneg ap (pow_nonneg qp.le _)) (geom_pos qp _).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans_eq (sum_rung qp k)
lemma monotone_rung {a Q:ℝ} (q:2≤Q) (ap:0≤a) (k:ℕ):Monotone (rung Q a k):=by
  intro i j h;unfold rung;exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith:1≤Q) h) ap) (geom_pos (by linarith:0<Q) _).le
lemma alternate {Q:ℝ} (q:2≤Q) (a:ℕ→ℝ) (ap:∀i,1≤a i) (k:ℕ→ℕ) (valid:∀j,Q^(k j)≤a j ∧ a j<Q^(k j+1)) :
    (∀t,1/2≤word Q a k t) ∧ (∀t,word Q a k (t+1)≤2*Q*word Q a k t) ∧
    ∀t,word Q a k t≤a (owner (ends (widths k)) t):=by
  let u:=ends (widths k)
  have inc:StrictMono u:=increasing _ fun _=>Nat.succ_pos _
  have x0:u 0=0:=empty _
  have eq(j:ℕ):u (j+1)=u j+k j+1:=by simp only [u,next,widths,Nat.add_assoc]
  have lo(t:ℕ):1/2≤word Q a k t:=by
    let j:=owner u t;have h:=owner_slot u x0 inc t
    exact (size_range q (ap j) (k j) (valid j)).1.trans (monotone_rung q (by linarith only [ap j]:0≤a j) (k j) (Nat.zero_le _))
  refine ⟨lo,fun t=>?_,fun t=>?_⟩
  · let j:=owner u t
    have ht:u j≤t ∧ t<u (j+1):=owner_slot u x0 inc t
    by_cases stay:t+1<u (j+1)
    · have id:owner u (t+1)=j:=owner_at _ x0 inc (by omega) stay
      have zz:word Q a k (t+1)=Q*word Q a k t:=by
        change rung _ _ _ (_-u (owner u (t+1))) = Q*rung _ _ _ (t-u j)
        rw [show owner (ends (widths k)) (t+1)=j from id]
        have delta:t+1-u j=t-u j+1:=by omega
        rw [delta];apply (size_range q (ap j) (k j) (valid j)).2.2
      rw [zz];nlinarith only [mul_nonneg (show 0≤Q by linarith) (show 0≤word Q a k t by linarith only [lo t])]
    · have done:t+1=u (j+1):=by omega
      have first:word Q a k (u (j+1))=rung Q (a (j+1)) (k (j+1)) 0:=by
        simpa using at_slot Q a k (j+1) 0 (Nat.zero_le _)
      rw [done,first];have upper:=(size_range q (ap (j+1)) (k _) (valid _)).2.1
      nlinarith only [upper,mul_le_mul_of_nonneg_left (lo t) (show 0≤Q by linarith)]
  · let j:=owner u t;have ht:u j≤t ∧ t<u (j+1):=owner_slot u x0 inc t
    apply rungle q (by linarith only [ap j]);rw [eq] at ht;change t-u j≤k j;omega

lemma last {Q H:ℝ} (q:16≤Q) (hp:0<H) (a:ℕ→ℝ) (k:ℕ→ℕ) (N:ℕ) (top:a N=3*H)
    (prior:(∑i∈Finset.range N,a i)=H) :
    let t:=ends (widths k) N+k N
    2*(∑i∈Finset.range t,word Q a k i) ≤ word Q a k t:=by
  let t:=ends (widths k) N+k N
  have qp:0<Q:=by linarith
  have last:word Q a k t=rung Q (a N) (k N) (k N):=at_slot _ _ _ _ _ le_rfl
  have big:=prefix_head (by linarith only [hp,top]:0≤a N) (by linarith:2≤Q) (k N) (k N)
  rw [sum_rung qp,←last,top] at big
  have cut':8/9≤cut Q:=by unfold cut;linarith only [one_div_le_one_div_of_le (by norm_num:0<(16:ℝ)) q]
  have m1:=mass Q qp a k (N+1)
  rw [next,Finset.sum_range_succ,top,prior] at m1
  change (∑i∈Finset.range (ends (widths k) N+(k N+1)),word Q a k i)=_ at m1
  rw [←Nat.add_assoc,Finset.sum_range_succ] at m1
  change 2*(∑i∈Finset.range t,word Q a k i)≤_
  change (∑i∈Finset.range t,word Q a k i)+word Q a k t=H+3*H at m1
  linarith only [m1,big,mul_le_mul_of_nonneg_right cut' (show 0≤3*H by positivity)]
end
end LogisticRenewal.Motif.Ladder
