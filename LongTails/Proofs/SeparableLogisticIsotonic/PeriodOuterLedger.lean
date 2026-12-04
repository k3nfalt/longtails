import LongTails.Proofs.SeparableLogisticIsotonic.PeriodOuterPrice
namespace LogisticRenewal.Motif.Segments.Groups
noncomputable section
open LogisticRenewal.Isotonic LogisticRenewal.Thermal
variable {a:ℕ→ℝ} {b A M:ℝ} {T:ℕ} (G:Groups a b A M T)

lemma layoutMass {U:ℝ} (pos:∀i<T,0≤a i) (cap:(∑i∈Finset.range T,a i)≤U):
    (∑j∈Finset.range G.J,G.S j)≤U:=by
  have cmp:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono G.stop)
    (f:=a) (fun i hi _=>pos i (Finset.mem_range.mp hi))
  rw [←join] at cmp;exact cmp.trans cap

lemma distinct {U:ℝ} (bp:0<b) (ba:b≤A) (pos:∀i<T,0≤a i) (cap:(∑i∈Finset.range T,a i)≤U):
    (G.N:ℝ)≤G.J+U/A:=by
  have ap:=bp.trans_le ba
  have z:=G.layoutMass pos cap
  have one (j:ℕ) (hj:j∈Finset.range G.J):(G.copies j:ℝ)≤1+G.S j/A:=by
    obtain ⟨p,q⟩:=G.donor j (Finset.mem_range.mp hj)
    have s:0≤G.S j:=bp.le.trans (p.trans q)
    cases st:G.sel j with
    | true=>simp [copies,st,div_nonneg s ap.le]
    | false=>simp only [copies,st,Bool.false_eq_true,↓reduceIte]
             exact (repeat_bounds bp ba (p.trans q) (V:=0) (sq_nonneg _) (mul_nonneg ap.le s)).2.1
  have l:=Finset.sum_le_sum one
  have ek:(ends G.copies G.J:ℝ)=(∑i∈Finset.range G.J,(G.copies i:ℝ)):=by
    induction G.J with
    | zero=>simp [empty]
    | succ j ih=>rw [next,Nat.cast_add,Finset.sum_range_succ,ih]
  rw [N,ek]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,←Finset.sum_div] at l
  exact l.trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right z ap.le))

lemma virtualMass {U:ℝ} (pos:∀i<T,0≤a i) (cap:(∑i∈Finset.range T,a i)≤U):
    (∑i∈Finset.range G.N,G.p i)≤64*U:=by
  have em:(∑i∈Finset.range G.N,G.p i)=64*∑j∈Finset.range G.J,G.S j:=by
    unfold N;rw [←join,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j hj
    have block (i:ℕ) (hi:i∈Finset.range (G.copies j)):G.p (ends G.copies j+i)=G.lin j:=by
      have ub:ends G.copies j+i<ends G.copies (j+1):=by rw [next];exact Nat.add_lt_add_left (Finset.mem_range.mp hi) _
      have under:ends G.copies j+i<G.N:=ub.trans_le ((increasing _ G.copies_pos).monotone (Finset.mem_range.mp hj))
      rw [p,ite_eq_left under]
      exact congrArg G.lin (owner_at _ (empty _) (increasing _ G.copies_pos) (Nat.le_add_right ..) ub)
    rw [Finset.sum_congr rfl block,Finset.sum_const,Finset.card_range,nsmul_eq_mul,lin]
    have nz:(G.copies j:ℝ)≠0:=by exact_mod_cast (G.copies_pos j).ne'
    field_simp
  rw [em];exact mul_le_mul_of_nonneg_left (G.layoutMass pos cap) (by norm_num)

end
end LogisticRenewal.Motif.Segments.Groups
