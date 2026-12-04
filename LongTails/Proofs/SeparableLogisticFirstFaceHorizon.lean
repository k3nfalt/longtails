import LongTails.Proofs.SeparableLogisticFirstFaceAngle

namespace LongTails.Proofs.SeparableLogisticFirstFaceHorizon

open SeparableLogisticTrajectory SeparableLogisticWeakPairs SeparableLogisticFirstFaceAngle
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma impossible {n : ℕ} (x : Fin n → E) (u : E) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) {g c B θ m κ τ : ℝ}
    (gp : 0<g) (cp : 0<c) (cg : c*g^2=1) (sep : ∀ k,g≤⟪u,x k⟫)
    (large : (10:ℝ)^6≤n) (bp : 0<B) (tp : 0<θ) (mp : 0<m) (tau : 0<τ) (tau1 : τ≤1)
    (price : 10^5*τ≤2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)-c)
    (kp : 0<κ) (ku : κ≤1) (smallK : n*κ≤1/100) (kt : κ≤τ) (heat : 2*n≤B*m)
    (window : 1/(B*θ)≤1/128) (therm : (n:ℝ)*θ+1/(B*θ)≤τ)
    (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    {T : ℕ} (time : T=4096*n+3) (budget : (n:ℝ)*(T:ℝ)*θ≤τ)
    (hmass : ∀ t<T,m≤∑ i,weight x B t i) : False := by
  have np : 0<(n:ℝ) := by linarith only [large]
  let C:=2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)
  have cu:=(SeparableLogisticFirstFacePrice.geometry large cp cg (by linarith only [price,tau] : c≤C)).2.2.2.2.1
  have bound:=total_bound x u B gp hu sep hx mp (by linarith only [heat,large]) T hmass
  rw [Fintype.card_fin,show 2*(n:ℝ)/g^2=2*(n:ℝ)*c from by rw [div_eq_iff (sq_pos_of_pos gp).ne',mul_assoc (2*(n:ℝ)) c,cg,mul_one]] at bound
  have cap : total x B T≤32*(n:ℝ) := by nlinarith only [bound,mul_le_mul_of_nonneg_left cu np.le,np]
  let L:=4096*n+1
  have endTime : T=L+2 := by dsimp only [L];omega
  have pastCap:=total_mono x B (show L+1≤T by omega)
  have start : 0≤total x B 1 := Finset.sum_nonneg fun i _=>coeff_nonneg x B _ i
  have len : (L:ℝ)=4096*(n:ℝ)+1 := by simp [L]
  have final : total x B (L+1)-total x B 1<(L:ℝ)*(1/128) := by linarith only [len,cap,start,pastCap]
  obtain ⟨k,early,hk⟩:=SeparableLogisticWindowHorizon.short_mass L (S:=fun k=>total x B (k+1))
    (M:=1/128) (by simpa using final)
  let t:=k+1
  have ht : 1≤t:=by dsimp only [t];omega
  have endT : t+1<T:=by dsimp only [t];omega
  change total x B (t+1)-total x B t<1/128 at hk
  rw [total_succ] at hk
  have small : (∑ i,weight x B t i)≤1/128 := by linarith only [hk]
  have feasible i : 0≤⟪point x B t,x i⟫ := by
    by_contra! neg
    have sig:=Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le neg.le))
    have hot : 1/2≤weight x B t i := by simpa [weight] using sig
    have single:=Finset.single_le_sum (f:=weight x B t) (fun j _=>Real.sigmoid_nonneg _) (Finset.mem_univ i)
    linarith only [small,hot,single]
  have tr : (t:ℝ)≤T:=by exact_mod_cast (show t≤T by omega)
  have pay : (n:ℝ)*(t:ℝ)*θ≤τ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tr np.le) tp.le).trans budget
  apply acute_step x t hx bp tp mp kp ku (by simpa using size) coal feasible (hmass _ (by omega)) (hmass _ endT)
  intro i hi j hj
  rw [real_inner_comm]
  exact angle x u hu hx gp cp cg sep large bp tp tau tau1 price kp.le smallK kt heat window therm
    t ht (fun s _ st=>hmass _ (by omega)) pay small i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

end LongTails.Proofs.SeparableLogisticFirstFaceHorizon
