import LongTails.Proofs.SeparableLogisticModerateFaceProfile
import LongTails.Proofs.SeparableLogisticFirstFaceCount

namespace LongTails.Proofs.SeparableLogisticModerateFaceTerminal

open SeparableLogisticTrajectory SeparableLogisticWeakPairs SeparableLogisticModerateFaceProfile
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma horizon {n : ℕ} (x : Fin n → E) (u : E) (hu : ‖u‖=1) (hx : ∀ i,‖x i‖≤1) {g c B θ m κ τ e : ℝ}
    (gp : 0<g) (cp : 3≤c) (upper : c≤16/5) (cg : c*g^2=1) (sep : ∀ k,g≤⟪u,x k⟫)
    (large : (14:ℝ)≤n) (bp : 0<B) (tp : 0<θ) (mp : 0<m) (tau : 0<τ) (tau1 : τ≤1/2048)
    (price : (n:ℝ)*(c-(2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)))≤1/100)
    (reserve : 1000*(max 0 (c-(2+(n:ℝ)^2/(((n:ℝ)-2)^2-2)))+τ)≤e)
    (eu : e≤1/64) (err : τ≤e*m)
    (kp : 0<κ) (ku : κ≤1) (smallK : n*κ≤1/1000) (kt : κ≤τ) (heat : 200*n≤B*m)
    (window : 1/(B*θ)≤1/2048) (therm : (n:ℝ)*θ+1/(B*θ)≤τ)
    (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    {K T : ℕ} (time : T=32784*n+K+8) (budget : (n:ℝ)*(T:ℝ)*θ≤τ)
    (count : 8*(n:ℝ)<(1+1/(64*e))^K*m)
    (hmass : ∀ t<T,m≤∑ i,weight x B t i) : False := by
  have nr : 0<(n:ℝ) := by linarith only [large]
  have cpos : 0<c := by linarith only [cp]
  have cu : c≤4 := by linarith only [upper]
  have bound:=total_bound x u B gp hu sep hx mp (by linarith only [heat,large]) T hmass
  rw [Fintype.card_fin,show 2*(n:ℝ)/g^2=2*(n:ℝ)*c from by rw [div_eq_iff (sq_pos_of_pos gp).ne',mul_assoc (2*(n:ℝ)) c,cg,mul_one]] at bound
  have cap : total x B T≤8*(n:ℝ) := by nlinarith only [bound,mul_le_mul_of_nonneg_left cu nr.le]
  let J:=16*n+K+5
  let L:=32768*n+1
  have endTime : T=J+L+2 := by dsimp only [J,L];omega
  have pastCap:=(total_mono x B (show J+L≤T by omega)).trans cap
  have start : 0≤total x B J := Finset.sum_nonneg fun i _=>coeff_nonneg x B _ i
  have len : (L:ℝ)=32768*(n:ℝ)+1 := by simp [L]
  obtain ⟨k,early,hk⟩:=SeparableLogisticWindowHorizon.short_mass L (S:=fun k=>total x B (J+k))
    (M:=1/4096) (by simp only [Nat.add_zero];linarith only [len,pastCap,start])
  let t:=J+k
  have ht : 1≤t:=by dsimp only [t,J];omega
  have endT : t+1<T:=by dsimp only [t];omega
  change total x B (t+1)-total x B t<1/4096 at hk
  rw [total_succ] at hk
  have small : (∑ i,weight x B t i)≤1/4096 := by linarith only [hk]
  have feasible i : 0≤⟪point x B t,x i⟫ := by
    by_contra! neg
    have sig:=Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp.le neg.le))
    have hot : 1/2≤weight x B t i := by simpa [weight] using sig
    have single:=Finset.single_le_sum (f:=weight x B t) (fun j _=>Real.sigmoid_nonneg _) (Finset.mem_univ i)
    linarith only [small,hot,single]
  have tr : (t:ℝ)≤T:=by exact_mod_cast (show t≤T by omega)
  have pay : (n:ℝ)*(t:ℝ)*θ≤τ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tr nr.le) tp.le).trans budget
  have weak : ∃ i j, θ≤weight x B (t+1) i ∧ θ≤weight x B t j ∧ ⟪x i,x j⟫<κ := by
    by_contra! no
    apply acute_step x t hx bp tp mp kp ku (by simpa using size) coal feasible (hmass _ (by omega)) (hmass _ endT)
    intro i hi j hj
    rw [real_inner_comm]
    exact no i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  obtain ⟨i,j,hi,hj,weak⟩:=weak
  obtain ⟨ij,_,cold,angle⟩:=profile x u hu hx gp cp upper cg sep large bp tp tau tau1 price kp.le smallK kt heat
    window therm t ht (fun s _ st=>hmass s (by omega)) pay small i j hi hj weak
  let b:=max 0 (-⟪x i,x j⟫)
  have bn : 0≤b:=le_max_left _ _
  have cross : -b≤⟪x j,x i⟫ := by
    rw [real_inner_comm]
    linarith only [le_max_right 0 (-⟪x i,x j⟫)]
  have ep : 0<e := by by_contra! no;linarith only [mul_nonpos_of_nonpos_of_nonneg no mp.le,err,tau]
  have self k : 1/4≤‖x k‖^2 := by
    have norm:=real_inner_le_norm u (x k)
    rw [hu,one_mul] at norm
    nlinarith only [cg,mul_le_mul_of_nonneg_right cu (sq_nonneg g),pow_le_pow_left₀ gp.le ((sep k).trans norm) 2]
  have thetaOne := mul_le_mul_of_nonneg_right (show (1:ℝ)≤n by linarith only [large]) tp.le
  have u := SeparableLogisticFirstFaceCount.count x hx ij bp tp bn (angle.trans reserve) ep eu mp
    (by nlinarith only [size,mul_le_mul_of_nonneg_right ku mp.le,thetaOne,mp]) cross self
    (by linarith only [therm,err,mul_nonneg nr.le tp.le])
    (by linarith only [therm,err,show 0≤1/(B*θ) by positivity]) t K
    (by linarith only [pay,err]) ((total_mono x B (show t≤T by omega)).trans cap)
    (by dsimp only [t,J];push_cast;linarith only [(Nat.cast_nonneg k : (0:ℝ)≤k)]) cold (fun s hs=>hmass _ (by omega))
  exact (not_le_of_gt count) u

end LongTails.Proofs.SeparableLogisticModerateFaceTerminal
