import LongTails.Proofs.SeparableLogisticIsotonic.CalendarLogistic
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarShooting

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarTracking
noncomputable section
open CalendarJacobian CalendarLogistic SeparableLogisticPhysicalInverse
open Metric
variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma follow [CompleteSpace E] (F : E→E) (o : ℕ→E) {δ b:ℝ} (dp:0≤δ) (bp:0≤b) (T:ℕ)
    (small:64*(T+1:ℝ)*δ≤1) (flat:64*(T+1:ℝ)*b≤1)
    (chart:∀k<T,Local F (o k) b)
    (error:∀k<T,‖F (o k)-o (k+1)‖≤δ) :
    ∃v:E,∀k≤T,‖F^[k] v-o k‖≤2*((T-k:ℕ):ℝ)*δ := by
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
      obtain ⟨u,uu,actual⟩:=preimage (chart i it) (by linarith only [flat,bt]) v rs
      have lip:=stable (chart i it) u 0 uu (by simp)
      simp only [sub_zero,add_zero,actual] at lip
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


lemma fromZero [FiniteDimensional ℝ E] (T : ℕ) (o : ℕ → E) {δ b : ℝ} (dp : 0 ≤ δ) (bp : 0 ≤ b)
    (small : 64*(T+1:ℝ)*δ ≤ 1) (flat : 64*(T+1:ℝ)*b ≤ 1)
    (x : closedBall (o 0) (2*T*δ) → I → E) (m : I → ℝ) (j : ℕ → I)
    (cont : ∀ i, Continuous (fun v => x v i)) (hm : ∀ i, 0 < m i) (unit : ∀ v i, ‖x v i‖ ≤ 1)
    (start : ∀ v, forward (x v) m 0 = v.val)
    (hot : ∀ v k, k < T → 16 ≤ curvature (x v) m (o k) (j k)*‖x v (j k)‖^2)
    (cold : ∀ v k, k < T → (∑i∈Finset.univ.erase (j k),curvature (x v) m (o k) i) ≤ b)
    (error : ∀ v k, k < T → ‖forward (x v) m (o k)-o (k+1)‖ ≤ δ) :
    ∃ v, ∀ k ≤ T, ‖(forward (x v) m)^[k+1] 0-o k‖ ≤ 2*((T-k:ℕ):ℝ)*δ := by
  let B:=closedBall (o 0) (2*T*δ)
  let radius:=fun k=>2*((T-k:ℕ):ℝ)*δ
  have zero : radius 0=2*T*δ:=by simp [radius]
  let F (v:B):=forward (x v) m
  have continuousF : Continuous (fun p:B×E => F p.1 p.2):=by
    unfold F forward grad
    apply continuous_snd.add
    apply continuous_finsetSum
    intro i _
    have row:Continuous (fun p:B×E=>x p.1 i):=(cont i).comp continuous_fst
    exact (continuous_const.mul (continuous_sigmoid.comp (continuous_snd.inner row).neg)).smul row
  have ch (v:B) (k:ℕ) (hk:k<T):Local (F v) (o k) b:=
    jacobian _ _ hm (unit v) _ _ (hot v k hk) (cold v k hk)
  have existsV (v:B):∃a,∀k≤T,dist ((F v)^[k] a) (o k) ≤ radius k:=by
    simpa only [dist_eq_norm] using follow (F v) o dp bp T small flat (ch v) (error v)
  have inj (v:B) (k:ℕ) (hk:k<T) : Set.InjOn (F v) (closedBall (o k) (radius k)) := by
    intro a ha d hd eq
    have kT : ((T-k:ℕ):ℝ)≤(T:ℝ):=by exact_mod_cast Nat.sub_le T k
    have rad:radius k≤1/8:=by dsimp only [radius];nlinarith only [small,mul_le_mul_of_nonneg_right kT dp,dp]
    have ea:‖a-o k‖≤1/8:=by simpa only [dist_eq_norm] using (show dist a (o k)≤radius k from ha).trans rad
    have ed:‖d-o k‖≤1/8:=by simpa only [dist_eq_norm] using (show dist d (o k)≤radius k from hd).trans rad
    have diff:=stable (ch v k hk) _ _ ea ed
    rw [show o k+(a-o k)=a by abel,show o k+(d-o k)=d by abel,eq,sub_self,norm_zero] at diff
    have left:0<1-2*b:=by nlinarith only [flat,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) bp]
    have z:=le_of_mul_le_mul_left (diff.trans_eq (mul_zero (1-2*b)).symm) left
    rw [norm_le_zero_iff,sub_eq_zero] at z
    exact sub_left_injective z
  let R:=fun k=>if k=0 then 2*T*δ else radius k
  have r0:R 0=2*T*δ:=by simp [R]
  have re:R=radius:=by funext k;by_cases e:k=0 <;> simp [R,e,zero]
  have terminal:R T=0:=by simp [re,radius]
  have non:0≤R 0:=r0 ▸ mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) dp
  let cast (v:closedBall (o 0) (R 0)):B:=⟨v.val,by simpa only [B,r0] using v.property⟩
  obtain ⟨v,hit⟩:=CalendarShooting.shoot T o R non terminal (fun v=>F (cast v)) (by
    have cc:Continuous cast:=continuous_subtype_val.subtype_mk _
    exact continuousF.comp ((cc.comp continuous_fst).prodMk continuous_snd))
    (fun v=>start (cast v)) (fun v=>by simpa only [re] using existsV (cast v))
    (fun v k hk=>by simpa only [re] using inj (cast v) k hk)
  exact ⟨cast v,by simpa only [re,dist_eq_norm] using hit⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarTracking
