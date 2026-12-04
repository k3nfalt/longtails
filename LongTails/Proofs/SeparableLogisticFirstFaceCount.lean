import LongTails.Proofs.SeparableLogisticFirstFaceGrowth
import LongTails.Proofs.SeparableLogisticFeasibleTimes

namespace LongTails.Proofs.SeparableLogisticFirstFaceCount

open SeparableLogisticTrajectory SeparableLogisticFeasibleTimes
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma count {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) {i j : Fin n} (ij : i≠j)
    {b B θ e m U : ℝ} (hB : 0<B) (hp : 0<θ) (hn : 0≤b) (ratio : b≤e)
    (ep : 0<e) (eu : e≤1/64) (hm : 0<m) (hot : θ≤m/4)
    (cross : -b≤⟪x j,x i⟫) (self : ∀ k,1/4≤‖x k‖^2)
    (heat : 1/(B*θ)≤e*m) (ghost : (n:ℝ)*θ≤e*m)
    (t K : ℕ) (dt : (n:ℝ)*((t:ℝ)*θ)≤e*m) (cap : total x B t≤U)
    (time : 2*U+(K+3:ℕ)<(t:ℝ))
    (cold : ∀ k,i≠k → j≠k → ∀ s,1≤s → s≤t → weight x B s k≤θ)
    (mass : ∀ s≤t,m≤∑ k,weight x B s k) : (1+1/(64*e))^K*m≤U := by
  obtain ⟨σ,order,last,feas⟩:=selected x hB.le t (K+3) (by linarith only [cap,time])
  let v:=σ 1
  let A:=fun l=>total x B (σ (l+2))-total x B v
  let R:=1+1/(64*e)
  have vp : 1≤v := order.id_le 1
  have terminal (l : ℕ) (hl : l≤K) : σ (l+2)<t := (order (show l+2<K+3 by omega)).trans_le last
  have jump (l) : total x B (σ l)+(∑ k,weight x B (σ l) k) ≤ total x B (σ (l+1)) := by
    rw [←total_succ]
    exact total_mono x B (order (Nat.lt_succ_self _))
  have inductionBound (l : ℕ) (hl : l≤K) : R^l*m≤A l := by
    induction l with
    | zero =>
      have vv : v≤t := (order.monotone (show 1≤K+3 by omega)).trans last
      have step := jump 1
      change total x B v+(∑ k,weight x B v k)≤total x B (σ 2) at step
      dsimp only [A,pow_zero,one_mul]
      linarith only [mass v vv,step]
    | succ l ih =>
      let s:=σ (l+2)
      have st : s<t := terminal l (by omega)
      have vs : v≤s := order.monotone (by omega : 1≤l+2)
      have fee := SeparableLogisticFirstFaceGrowth.read x hx ij hB hp hn ratio ep eu hm hot cross self
        heat ghost vs st dt (feas 1 (by omega)) (feas (l+2) (by omega))
        (fun k ik jk z vz zt=>cold k ik jk z (vp.trans vz) zt) (mass _ st.le) (mass _ (by omega))
      have frac : A l/(64*e)≤∑ k,weight x B s k := (div_le_iff₀ (by positivity)).mpr (by
        change total x B s-total x B v≤_;nlinarith only [fee])
      have increase := jump (l+2)
      have rpos : 0≤R := by dsimp only [R];positivity
      have lift := mul_le_mul_of_nonneg_left (ih (by omega)) rpos
      rw [pow_succ',mul_assoc]
      apply lift.trans
      have factor : R*A l=A l+A l/(64*e) := by dsimp only [R];ring
      rw [factor]
      dsimp only [A,s] at frac increase ⊢
      linarith only [frac,increase]
  have z:=total_mono x B (terminal K le_rfl).le
  have nn : 0≤total x B v := Finset.sum_nonneg fun k _=>coeff_nonneg x B v k
  apply (inductionBound K le_rfl).trans
  dsimp only [A]
  linarith only [z,cap,nn]

end LongTails.Proofs.SeparableLogisticFirstFaceCount
