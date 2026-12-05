import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousVariance
noncomputable section
namespace LogisticRenewal.Simultaneous
variable {ι β:Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
lemma retained (b:β) (w:ι→ℝ) (U:ℝ) (nw:∀i,0≤w i) (sw:∀i,w i≤U)
    (credit:16*cardR β*U≤∑i,w i) (wp:0<∑i,w i) (guard:Finset ι) (small:4*(guard.card:ℝ)≤cardR β):
    cardR (ι→β)≤2*(∑s:ι→β,if (∀i∈guard,s i≠b) ∧ (∑i,w i)≤2*cardR β*gain b w s then (1:ℝ) else 0):=by
  classical
  let G:=gain b w
  let total:=∑i,w i
  let u:=fun s:ι→β=>if ∀i∈guard,s i≠b then (0:ℝ) else 1
  let v:=fun s:ι→β=>if total≤2*cardR β*G s then (0:ℝ) else 1
  let sides:=fun s:ι→β=>if (∀i∈guard,s i≠b) ∧ total≤2*cardR β*G s then (1:ℝ) else 0
  have singleBound (s:ι→β):u s≤∑i∈guard,if s i=b then (1:ℝ) else 0:=by
    unfold u;split
    · exact Finset.sum_nonneg fun _ _=>ite_nonneg zero_le_one le_rfl
    · rename_i no;push Not at no;obtain ⟨i,ii,eq⟩:=no
      have z:=Finset.single_le_sum (f:=fun j=>if s j=b then (1:ℝ) else 0) (fun j hj=>ite_nonneg zero_le_one le_rfl) ii
      simpa only [eq,ite_true] using z
  have guards:cardR β*∑s,u s≤(guard.card:ℝ)*cardR (ι→β):=by
    apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _=>singleBound s)) (Nat.cast_nonneg _)).trans
    rw [Finset.sum_comm,Finset.mul_sum];
    calc
      _ = ∑_i∈guard,cardR (ι→β)*1:=Finset.sum_congr rfl (fun i _=>single i b (1:ℝ))
      _ ≤ (guard.card:ℝ)*cardR (ι→β) := by simp
  have large(s:ι→β):v s*total^2≤4*(cardR β*G s-total)^2:=by
    unfold v;split
    · rw [zero_mul];positivity
    · rename_i no;rw [one_mul]
      have k:=lt_of_not_ge no
      nlinarith only [mul_nonneg (sub_nonneg.mpr k.le) (show 0≤3*total-2*cardR β*G s by linarith only [k,wp])]
  have second:=Finset.sum_le_sum (s:=Finset.univ) (fun s _=>large s)
  rw [←Finset.sum_mul,←Finset.mul_sum] at second
  have cap:=centered (b:=b) w U nw sw
  have cd:0≤cardR (ι→β):=Nat.cast_nonneg _
  have d:0<cardR β:=by have :Nonempty β:=⟨b⟩;unfold cardR;exact_mod_cast (Fintype.card_pos (α:=β))
  have wt:4*(∑s,v s)≤cardR (ι→β):=by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos wp)).mp
    change ∑s,(cardR β*G s-total)^2≤cardR (ι→β)*cardR β*(U*total) at cap
    have receipt:=mul_le_mul_of_nonneg_left credit (mul_nonneg cd wp.le)
    nlinarith only [second,cap,receipt]
  have gg:4*(∑s,u s)≤cardR (ι→β):=by
    apply (mul_le_mul_iff_left₀ d).mp;nlinarith only [guards,mul_le_mul_of_nonneg_right small cd]
  have all (s:ι→β):(1:ℝ)≤sides s+u s+v s:=by
    let p:Prop:=∀i∈guard,s i≠b
    let q:Prop:=total≤2*cardR β*G s
    change (1:ℝ)≤(if p ∧ q then 1 else 0)+(if p then 0 else 1)+(if q then 0 else 1)
    by_cases hp:p <;> by_cases hq:q <;> norm_num [hp,hq]
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun s _=>all s)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at sum
  change cardR (ι→β)≤2*∑s,sides s
  change cardR (ι→β)≤_ at sum
  linarith only [sum,wt,gg]
end LogisticRenewal.Simultaneous
end
