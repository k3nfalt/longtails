import LongTails.Proofs.SeparableLogisticLiftedInverse

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarInverse
open SeparableLogisticPhysicalInverse SeparableLogisticRankInverse SeparableLogisticSecants
open scoped RealInnerProductSpace

variable {ι E:Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma secant_norm (x:ι→E) (m:ι→ℝ) (hm:∀i,0<m i) (hx:∀i,‖x i‖=1)
    (o u v:E) (j:ι) {b:ℝ} (hu:‖u‖≤1/8) (hv:‖v‖≤1/8)
    (hot:16≤curvature x m o j) (cold:(∑i∈Finset.univ.erase j,curvature x m o i)≤b):
    (1-2*b)*‖u-v‖≤‖forward x m (o+u)-forward x m (o+v)‖ := by
  obtain ⟨a,ha,e⟩:=friction x m hm hx o u v hu hv
  have cn i:0≤curvature x m o i:=mul_nonneg (hm _).le (positive _).le
  have an i:0≤a i:=(mul_nonneg (by norm_num) (cn i)).trans (ha i).1
  have aa:2≤a j:=by linarith only [hot,(ha j).1]
  let z:=u-v
  let q:=forward x m (o+u)-forward x m (o+v)
  let r:=∑i∈Finset.univ.erase j,(a i*⟪z,x i⟫) • x i
  have sum:=Finset.sum_le_sum (s:=Finset.univ.erase j) (fun i _=>(ha i).2)
  rw [←Finset.mul_sum] at sum
  have b0:0≤b:=(Finset.sum_nonneg (fun i _=>cn i)).trans cold
  have rbound:‖r‖≤(2*b)*‖z‖:=(rest_bound x hx a an j _).trans
    (mul_le_mul_of_nonneg_right (by linarith only [sum,cold,b0]) (norm_nonneg _))
  have eq:=decompose x m o u v a j (a j) e
  simp only [sub_self,zero_mul,zero_smul,zero_add] at eq
  change rank (x j) (a j) z-q=r at eq
  have inv:=norm_le (x j) (a j) (hx _) aa (rank (x j) (a j) z)
  rw [(cancel _ _ (hx _) (by linarith only [aa]) _).1] at inv
  have triangle:=norm_add_le r q
  rw [sub_eq_iff_eq_add.mp eq] at inv
  change (1-2*b)*‖z‖≤‖q‖
  linarith only [inv,triangle,rbound]

lemma follow [CompleteSpace E] (x:ι→E) (m:ι→ℝ) (hm:∀i,0<m i) (hx:∀i,‖x i‖=1)
    (o:ℕ→E) (j:ℕ→ι) {δ b:ℝ} (dp:0≤δ) (bp:0≤b) (T:ℕ)
    (small:64*(T+1:ℝ)*δ≤1) (flat:64*(T+1:ℝ)*b≤1)
    (hot:∀k<T,16≤curvature x m (o k) (j k))
    (cold:∀k<T,(∑i∈Finset.univ.erase (j k),curvature x m (o k) i)≤b)
    (error:∀k<T,‖forward x m (o k)-o (k+1)‖≤δ) :
    ∃v:E,∀k≤T,‖(forward x m)^[k] v-o k‖≤2*((T-k:ℕ):ℝ)*δ := by
  let F:=forward x m
  have bt:0≤(T:ℝ)*b:=mul_nonneg (Nat.cast_nonneg _) bp
  have dt:0≤(T:ℝ)*δ:=mul_nonneg (Nat.cast_nonneg _) dp
  have back:∀s≤T,∃v:E,∀k≤s,‖F^[k] v-o (T-s+k)‖≤2*((s-k:ℕ):ℝ)*δ:=by
    intro s;induction s with
    | zero=>intro _;use o T;intro k hk;have e:k=0:=by omega
            simp [e]
    | succ s ih=>
      intro le
      obtain ⟨v,vh⟩:=ih (by omega)
      let i:=T-(s+1)
      have it:i<T:=by dsimp only [i];omega
      have nx:i+1=T-s:=by dsimp only [i];omega
      have sv:=vh 0 (Nat.zero_le s)
      simp only [Function.iterate_zero_apply,Nat.add_zero,Nat.sub_zero] at sv
      rw [←nx] at sv
      have residual:=error i it
      have rad:‖v-F (o i)‖≤(2*(s:ℝ)+1)*δ:=by
        have h:=dist_triangle v (o (i+1)) (F (o i))
        simp only [dist_eq_norm] at h
        rw [norm_sub_rev (o (i+1))] at h;change ‖F (o i)-_‖≤δ at residual;linarith only [h,residual,sv]
      have st:(s:ℝ)+1≤T:=by exact_mod_cast le
      have rs:‖v-F (o i)‖≤1/16:=by nlinarith only [rad,small,dt,dp,mul_le_mul_of_nonneg_right st dp]
      obtain ⟨u,uu,hit⟩:=solve x m hm hx (o i) (v-F (o i)) (j i) rs (hot i it) ((cold i it).trans (by linarith only [flat,bt]))
      have actual:F (o i+u)=v:=by change F _=F (o i)+(v-F (o i)) at hit;rw [hit];abel
      have lip:=secant_norm x m hm hx (o i) u 0 (j i) uu (by simp) (hot i it) (cold i it)
      simp only [sub_zero,add_zero] at lip
      change (1-2*b)*‖u‖≤‖F (o i+u)-F (o i)‖ at lip
      rw [actual] at lip
      have delta:‖u‖≤2*((s:ℝ)+1)*δ:=by
        by_contra! bad
        have strict:=mul_lt_mul_of_pos_left bad (show 0<1-2*b by linarith only [flat,bt])
        have spent:=mul_le_mul_of_nonneg_right (show 4*((s:ℝ)+1)*b≤1 by nlinarith only [flat,mul_le_mul_of_nonneg_right st bp,bp,bt]) dp
        nlinarith only [spent,strict,lip,rad]
      refine ⟨o i+u,?_⟩
      intro k hk;cases k with
      | zero=>simpa [i] using delta
      | succ k=>
        have b:=vh k (by omega)
        rw [Function.iterate_succ_apply,actual]
        rw [show T-(s+1)+(k+1)=T-s+k by omega,Nat.succ_sub_succ_eq_sub];exact b
  obtain ⟨v,all⟩:=back T le_rfl
  exact ⟨v,by simpa only [Nat.sub_self,Nat.zero_add] using all⟩

end LongTails.Proofs.SeparableLogisticIsotonic.CalendarInverse
