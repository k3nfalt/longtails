import LongTails.Proofs.SeparableLogisticFirstFaceTerminal
import LongTails.Proofs.SeparableLogisticFirstFaceExecution
import LongTails.Proofs.SeparableLogisticBinomialHitting

namespace LongTails.Proofs.SeparableLogisticFirstFaceJoint

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open SeparableLogisticExecution SeparableLogisticTrajectory SeparableLogisticNormalization
open scoped RealInnerProductSpace

noncomputable def count (p : Params) : ℕ :=
  let n:ℝ:=p.n
  let C:=2+n^2/((n-2)^2-2)
  let m:=min (1/2) (n*p.ε/2)
  let Z:=8*n/m
  let e:=1000*max 0 ((p.R/p.γ)^2-C)+1/(10^6*Z)
  1040*(p.n:ℕ)+⌊Real.log Z/Real.log (1+1/(64*e))⌋₊+9

noncomputable def scale (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let Z:=8*n/m
  let τ:=m/(10^9*Z)
  let κ:=min τ (1/(100*n))
  let θ:=min (κ*m/(8*n)) (τ/(4*n*((count p:ℝ)+1)))
  max (2*n/m) (max (128/θ) (max (4/(θ*κ*m)) (4/(θ*τ))))

lemma success {p : Params} (D : Instance p) (hγ : 0<p.γ) (hε : 0<p.ε)
    (large : (10:ℝ)^6≤p.n) (base : 1≤(p.R/p.γ)^2)
    (band : (p.n:ℝ)*((p.R/p.γ)^2-(2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2)))≤1/100)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O) :
    let η := scale p*(p.n:ℝ)/p.R^2
    0<η ∧ ∀ (s : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k),
      loss D.val (execute O (gd p η) (fun _=>count p) s ξ) ≤ p.ε := by
  obtain ⟨hR,x,_,_,hx,_,hr⟩ := rows_scaled D hγ
  obtain ⟨u,hu,sep⟩ := SeparableLogisticFirstFaceSeparator.exact_margin D hγ
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let C:=2+n^2/((n-2)^2-2)
  let m:=min (1/2) (n*p.ε/2)
  let Z:=8*n/m
  let d:=max 0 (c-C)
  let e:=1000*d+1/(10^6*Z)
  let K:=⌊Real.log Z/Real.log (1+1/(64*e))⌋₊+1
  let T:=count p
  let τ:=m/(10^9*Z)
  let κ:=min τ (1/(100*n))
  let θ:=min (κ*m/(8*n)) (τ/(4*n*((T:ℝ)+1)))
  let B:=scale p
  have np : 0<n := by dsimp [n];exact_mod_cast p.n.pos
  have mp : 0<m := lt_min (by norm_num) (by positivity)
  have mu : m≤1/2 := min_le_left _ _
  have zp : 0<Z := by dsimp only [Z];positivity
  have zl : 1≤Z := (le_div_iff₀ mp).mpr (by linarith only [mu,large])
  have tiny : 0<τ := by dsimp only [τ];positivity
  have small : τ≤1/128 := (div_le_iff₀ (by positivity)).mpr (by linarith only [mu,zl])
  have dn : 0≤d := le_max_left _ _
  have ep : 0<e := by dsimp only [e];positivity
  have dBound : n*d≤1/100 := by
    dsimp only [d]
    rcases le_total 0 (c-C) with pos|neg
    · rw [max_eq_right pos];exact band
    · rw [max_eq_left neg,mul_zero];norm_num
  have du : 10^6*d≤1/100 := (mul_le_mul_of_nonneg_right large dn).trans dBound
  have fine : 1/((10:ℝ)^6*Z)≤1/10^6 := (div_le_iff₀ (by positivity)).mpr (by linarith only [zl])
  have eu : e≤1/64 := by dsimp only [e];linarith only [du,fine]
  have reserve : 1000*(d+τ)≤e := by
    dsimp only [e,τ]
    field_simp
    linarith only [mu]
  have fee : τ≤e*m := by
    have lower : 1/(10^6*Z)≤e := by dsimp only [e];linarith only [dn]
    apply le_trans _ (mul_le_mul_of_nonneg_right lower mp.le)
    dsimp only [τ];field_simp;linarith only [mp]
  have tuned := SeparableLogisticFirstFaceTuning.tune (by linarith only [large] : 1≤n)
    (show (0:ℝ)<10^5*τ by positivity) mp (Nat.cast_nonneg T : 0≤(T:ℝ))
  have normalize : min (1/128) (((10:ℝ)^5*τ-0)/10^5)=τ := by
    rw [sub_zero,show (10:ℝ)^5*τ/10^5=τ by ring,min_eq_right small]
  dsimp only at tuned
  rw [normalize] at tuned
  obtain ⟨bp,tp,_,tau1,_,kp,ku,smallK,kt,heat,window,therm,size,coal,paid⟩ := tuned
  change 0<B at bp
  have length : T=1040*(p.n:ℕ)+K+8 := by dsimp only [T,count,K,e,d,Z,C,c,n,m];omega
  have kbound := SeparableLogisticBinomialHitting.grow (δ:=1/(64*e))
    (show 0<8*n by positivity) mp (by positivity)
  intro η
  refine ⟨by change 0<B*n/p.R^2;positivity,fun s ξ=>?_⟩
  rw [execute_stopped p D η O hO]
  suffices hit : ∃ j<T,loss D.val ((step D.val η)^[j] 0) ≤ p.ε by
    obtain ⟨j,hj,hs⟩ := hit
    exact stopped_reaches _ _ hj.le hs
  by_contra! miss
  have mass (t : ℕ) (ht : t<T) : m≤∑ i,weight x B t i := by
    have h := miss t ht
    rw [path_scaled D.val x hR.ne' hr B t] at h
    unfold loss at h
    simp_rw [score_scaled D.val x hR.ne' hr B] at h
    rw [lt_div_iff₀ np] at h
    simpa [m,n,Fintype.card_fin] using mass_of_failure x B p.ε t (by simpa [mul_comm] using h)
  have sep' (i) : p.γ/p.R≤⟪u,x i⟫ := by
    have h := sep i
    rw [hr i,real_inner_smul_right] at h
    exact (div_le_iff₀ hR).mpr (by linarith only [h])
  exact SeparableLogisticFirstFaceTerminal.horizon x u hu hx (div_pos hγ hR) base (by field_simp)
    sep' large bp tp mp tiny tau1 band reserve eu fee kp ku smallK kt heat window therm size coal length paid kbound mass

end LongTails.Proofs.SeparableLogisticFirstFaceJoint
