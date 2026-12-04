import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousReserve
namespace LogisticRenewal.Simultaneous
open LongTails.Proofs.SeparableLogisticScalarReserve
lemma rounds {a:ℕ→ℝ} {N J:ℕ} {A C:ℝ} (jp:0<J) (ap:0<A) (room:16777216*(J:ℝ)≤C)
    (word:ValidWord a N A C) (d:ℕ) (fit:(2:ℝ)^d*(A*C)<(2:ℝ)^J) (size:(d:ℝ)≤128*(J:ℝ)) :
    ∃L:ℕ,∃b:ℕ→ℝ,(N:ℝ)≤(4:ℝ)^d*L ∧
      (∑i∈Finset.range L,b i)≤(2:ℝ)^d*(A*C) ∧
      ValidWord b L ((2:ℝ)^d*(A*C)) (C-(d:ℝ)*(C/(256*J))) := by
  have jr:0<(J:ℝ):=by exact_mod_cast jp
  have j1:1≤(J:ℝ):=by exact_mod_cast jp
  have c1:1≤C:=by linarith only [room,j1]
  have cp:0<C:=by linarith
  have gp:0<(4:ℝ):=by positivity
  let δ:=C/(256*J)
  have dp:0<δ:=by dsimp [δ];positivity
  have id:256*(J:ℝ)*δ=C:=by dsimp [δ];field_simp
  induction d with
  | zero=>
    use N,a
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,sub_zero]
    exact ⟨le_rfl,mass_budget ap word,fun i hi=>⟨(word.1 i hi).1,((word.1 i hi).2.trans (by nlinarith only [mul_le_mul_of_nonneg_left c1 ap.le]))⟩,word.2⟩
  | succ d ih=>
    have ds:(d:ℝ)≤128*(J:ℝ):=by push_cast at size;linarith
    have prior:(2:ℝ)^d*(A*C)<(2:ℝ)^J:=by
      rw [pow_succ] at fit
      linarith only [fit,show 0≤(2:ℝ)^d*(A*C) by positivity,
        show (2:ℝ)^d*2*(A*C)=2*((2:ℝ)^d*(A*C)) by ring]
    obtain ⟨K,v,count,total,w⟩:=ih prior ds
    have slack:C/2≤C-(d:ℝ)*δ:=by nlinarith only [mul_le_mul_of_nonneg_right ds dp.le,id]
    obtain ⟨L,b,len,mt,allowed⟩:=LogisticRenewal.Simultaneous.reserve jp (by positivity) prior (by linarith only [room,slack] : 8388608*(J:ℝ)≤C-(d:ℝ)*δ) w
    have size':(∑i∈Finset.range L,b i)≤(2:ℝ)^(d+1)*(A*C) := by
      apply mt.trans
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_left total (by norm_num : (0:ℝ)≤2),
        show (2:ℝ)^d*2*(A*C)=2*((2:ℝ)^d*(A*C)) by ring]
    refine ⟨L,b,?_,size',?_,?_⟩
    · rw [pow_succ,mul_assoc];exact count.trans (mul_le_mul_of_nonneg_left len (pow_nonneg gp.le _))
    · intro i hi
      refine ⟨(allowed.1 i hi).1,?_⟩
      exact (Finset.single_le_sum (s:=Finset.range L) (fun j hj=>zero_le_one.trans (allowed.1 j (Finset.mem_range.mp hj)).1) (Finset.mem_range.mpr hi)).trans size'
    · intro t ht z zn zm
      apply (allowed.2 t ht z zn zm).trans
      have ratio:δ≤(C-(d:ℝ)*δ)/(128*J):=by rw [le_div_iff₀ (by positivity)];nlinarith only [slack,id]
      change C-(d:ℝ)*δ-(C-(d:ℝ)*δ)/(128*J)≤C-(↑(d+1):ℝ)*δ
      push_cast;linarith only [ratio]

end LogisticRenewal.Simultaneous
