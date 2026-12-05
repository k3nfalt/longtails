import LongTails.Proofs.SeparableLogisticFirstFaceRadial

namespace LongTails.Proofs.SeparableLogisticCenteredFacePrice

open scoped RealInnerProductSpace

lemma reserve {n c : ℝ} (hn : 4≤n) (window : c≤3+8/(2*n-3)) :
    let h:=n-6/5
    1/250≤h^2/2+h*n/2+1/2-c*h^2/4-((n-2)/2)^2 := by
  intro h
  have den : 0<2*n-3 := by linarith
  have up := (le_div_iff₀ den).mp (show c-3≤8/(2*n-3) by linarith only [window])
  apply (mul_le_mul_iff_left₀ den).mp
  have price:=mul_le_mul_of_nonneg_right up (sq_nonneg h)
  dsimp only [h] at price ⊢
  nlinarith only [price,hn]

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma exclude (x y w u:E) {n S c g : ℝ} (hn : 4≤n) (nu : n≤21) (sp : 0≤S) (su : S≤10*n)
    (gp : 0<g) (cg : c*g^2=1) (cu : c≤3+8/(2*n-3)) (hu : ‖u‖=1)
    (hx : ‖x‖≤1) (hy : ‖y‖≤1) (sx : g≤⟪u,x⟫) (sy : g≤⟪u,y⟫) (sw : g*S≤⟪u,w⟫)
    (weak : ⟪x,y⟫≤1/65536) (contact : ⟪w,x+y⟫≤1/65536)
    (energy : ‖w-(1/2:ℝ) • (x+y)‖^2≤((n-2)/2)^2+(n-6/5+1/10^6)*(S-n/2)) : False := by
  let h:=n-6/5
  have hp : 1≤h := by dsimp only [h];linarith only [hn]
  have hn' : 0≤h := by linarith only [hp]
  have limit : h≤20 := by dsimp only [h];linarith only [nu]
  have reserve:=reserve hn cu
  change 1/250≤h^2/2+h*n/2+1/2-c*h^2/4-((n-2)/2)^2 at reserve
  have cone:=SeparableLogisticFirstFaceRadial.cone x y w u sp gp.le (show 0≤h/2 by positivity) hu sx sy sw
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤h/2 by positivity),real_inner_smul_right] at cone
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),real_inner_smul_right] at energy
  have pair : ‖x+y‖^2≤2+2/65536 := by
    rw [norm_add_sq_real];nlinarith only [weak,pow_le_pow_left₀ (norm_nonneg _) hx 2,pow_le_pow_left₀ (norm_nonneg _) hy 2]
  have price:=mul_le_mul_of_nonneg_left pair (show 0≤h^2-1 by nlinarith only [hp,sq_nonneg (h-1)])
  have touch:=mul_le_mul_of_nonneg_left contact (show 0≤h+1 by linarith only [hp])
  have low : h*(S+h)-c*h^2/4≤(g*(S+h))^2 := by
    have pos:=mul_nonneg (sq_nonneg g) (sq_nonneg (S+h-c*h/2))
    have eq z := congrArg (fun a:ℝ=>a*z) cg
    nlinarith only [pos,eq (h*S),eq (h^2),eq (c*h^2)]
  change ‖w‖^2-2*(1/2*⟪w,x+y⟫)+(1/2*‖x+y‖)^2≤_ at energy
  change _≤((n-2)/2)^2+(h+1/10^6)*(S-n/2) at energy
  nlinarith only [price,touch,low,cone,energy,reserve,pow_le_pow_left₀ hn' limit 2,limit,su,nu,hn]

end LongTails.Proofs.SeparableLogisticCenteredFacePrice
