import LongTails.Proofs.SeparableLogisticThermalEntrance
import LongTails.Proofs.SeparableLogisticThermalGlobal

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticThermalHorizon

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticTrajectory SeparableLogisticExecution

lemma root {c g : ℝ} (gp : 0<g) (cp : 32^64≤c) (eq : c*g^2=1) :
    ∃ y : ℝ,32≤y ∧ y^64=c ∧ g=1/y^32 := by
  have pos : 0<c := (by norm_num : (0:ℝ)<32^64).trans_le cp
  let y := c^((64:ℝ)⁻¹)
  have yp : 0<y := Real.rpow_pos_of_pos pos _
  have pow : y^64=c := Real.rpow_inv_natCast_pow pos.le (by decide : (64:ℕ)≠0)
  have large : 32≤y := by
    by_contra! small
    have low := pow_lt_pow_left₀ small yp.le (by decide : (64:ℕ)≠0)
    linarith only [cp,pow,low]
  have s : g^2*(y^32)^2=1 := by rw [←pow_mul,show 32*2=64 by decide,pow,mul_comm,eq]
  have plus := mul_pos gp (pow_pos yp 32)
  refine ⟨y,large,pow,(eq_div_iff (pow_pos yp 32).ne').mpr ?_⟩
  apply (sq_eq_sq₀ plus.le zero_le_one).mp
  simpa only [mul_pow,one_pow] using s

lemma upper {p : Params} (D : Instance p) (R : 0<p.R) (γ : 0<p.γ) (ε : 0<p.ε) (hn : (p.n:ℕ)=3)
    (c B : ℝ) (eq : c=4*(p.R/p.γ)^2) (large : 32^64≤c) (low : c≤B) (high : B≤c^3)
    (tuned : B*(c*p.ε)=1) :
    ∃ t≤⌈2^56*c^2*(1+Real.log (1+B/c))⌉₊,loss D.val ((step D.val (B*(p.n:ℝ)/p.R^2))^[t] 0)≤p.ε := by
  let g:=p.γ/(2*p.R)
  have gp : 0<g := by dsimp only [g];positivity
  have norm : c*g^2=1 := by dsimp only [g];rw [eq];field_simp;ring
  obtain ⟨y,yp,ypow,gy⟩ := root gp large norm
  have cp : 1≤c := (by norm_num : (1:ℝ)≤32^64).trans large
  have Bp := (zero_lt_one.trans_le cp).trans_le low
  have np : (0:ℝ)<p.n := by exact_mod_cast p.n.pos
  have n3 : (p.n:ℝ)=3 := by exact_mod_cast hn
  let h := B*(p.n:ℝ)
  have hp : 0<h := mul_pos Bp np
  have hbig : (p.n:ℝ)≤h := by dsimp only [h];nlinarith only [mul_le_mul_of_nonneg_right (cp.trans low) np.le]
  let L := 1+Real.log (1+B/c)
  have ln : 0≤Real.log (1+B/c) := Real.log_nonneg (by linarith only [div_nonneg Bp.le (zero_le_one.trans cp)] )
  have lp : 1≤L := by dsimp only [L];linarith only [ln]
  let A := 2^54*c^2*L
  have entrance : ∃ j≤⌊A⌋₊,h*loss D.val ((step D.val (h/p.R^2))^[j] 0)≤1/8 := by
    by_contra! miss
    let k := ⌊A⌋₊+1
    obtain ⟨x,z,Z,cap,act⟩ := SeparableLogisticThermalEntrance.prefix_run D γ hn yp (ypow ▸ low) (ypow ▸ high) gy k
      (fun j hj => miss j (by change j<⌊A⌋₊+1 at hj;omega))
    have bound := SeparableLogisticThermalGlobal.duration Z (finCongr hn.symm) k cap act
    rw [ypow] at bound
    exact (not_lt_of_ge bound) (by simpa only [k,A,L,Nat.cast_add_one] using Nat.lt_floor_add_one A)
  obtain ⟨j,jA,good⟩ := entrance
  have tail := SeparableLogisticStableTail.after D R γ ε hp hbig good
  let K := ⌈32*(p.R/p.γ)^2/(h*p.ε)⌉₊
  have ratio : 32*(p.R/p.γ)^2/(h*p.ε)≤8*c^2 := by
    rw [div_le_iff₀ (mul_pos hp ε)]
    change _≤8*c^2*(B*(p.n:ℝ)*p.ε)
    rw [n3]
    nlinarith only [eq,congrArg (fun q : ℝ => c*q) tuned,cp]
  have jc := (Nat.cast_le.mpr jA).trans (Nat.floor_le (by dsimp only [A];positivity [zero_le_one.trans lp]))
  refine ⟨K+j,?_,by simpa only [K,Function.iterate_add_apply,h] using tail⟩
  rw [show K+j=⌈(j:ℝ)+32*(p.R/p.γ)^2/(h*p.ε)⌉₊ by dsimp only [K];rw [add_comm (j:ℝ),Nat.ceil_add_natCast (by positivity)]]
  apply Nat.ceil_mono
  change _≤2^56*c^2*L
  dsimp only [A] at jc
  nlinarith only [jc,ratio,mul_le_mul_of_nonneg_right lp (sq_nonneg c),sq_nonneg c]

end LongTails.Proofs.SeparableLogisticThermalHorizon
