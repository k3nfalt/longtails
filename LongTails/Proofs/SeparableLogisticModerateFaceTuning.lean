import LongTails.Proofs.SeparableLogisticFirstFacePrice

namespace LongTails.Proofs.SeparableLogisticModerateFaceTuning

lemma tune {n C c m T : ℝ} (np : 1≤n) (gap : c<C) (mp : 0<m) (time : 0≤T) :
    let τ:=min (1/128) ((C-c)/10^5)
    let κ:=min τ (1/(1000*n))
    let θ:=min (κ*m/(8*n)) (τ/(4*n*(T+1)))
    let B:=max (200*n/m) (max (2048/θ) (max (4/(θ*κ*m)) (4/(θ*τ))))
    0<B ∧ 0<θ ∧ 0<τ ∧ τ≤1 ∧ 10^5*τ≤C-c ∧ 0<κ ∧ κ≤1 ∧ n*κ≤1/1000 ∧ κ≤τ ∧
    200*n≤B*m ∧ 1/(B*θ)≤1/2048 ∧ n*θ+1/(B*θ)≤τ ∧ n*θ≤κ*m/8 ∧ 1/(B*θ)≤κ*m/4 ∧ n*T*θ≤τ := by
  intro τ κ θ B
  have nn : 0<n:=by linarith only [np]
  have positive : 0<τ := lt_min (by norm_num) (div_pos (sub_pos.mpr gap) (by norm_num))
  have tp : τ≤1/128 := min_le_left _ _
  have reserve : 10^5*τ≤C-c := by have h:=min_le_right (1/128:ℝ) ((C-c)/10^5);dsimp only [τ];linarith only [h]
  have kp : 0<κ := lt_min positive (by positivity)
  have kt : κ≤τ := min_le_left _ _
  have kn : κ≤1/(1000*n) := min_le_right _ _
  have tk0 : 0<θ := lt_min (by positivity) (by positivity)
  have smallK:=(le_div_iff₀ (by positivity : 0<1000*n)).mp kn
  have s:= (le_div_iff₀ (by positivity : 0<8*n)).mp (show θ≤κ*m/(8*n) from min_le_left _ _)
  have gh:= (le_div_iff₀ (by positivity : 0<4*n*(T+1))).mp (show θ≤τ/(4*n*(T+1)) from min_le_right _ _)
  have base : 200*n/m≤B := le_max_left _ _
  have w : 2048/θ≤B := (le_max_left _ _).trans (le_max_right _ _)
  have sharp : 4/(θ*κ*m)≤B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have temp : 4/(θ*τ)≤B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have bp : 0<B := (div_pos (by positivity) mp).trans_le base
  have H:=(div_le_iff₀ tk0).mp w
  have A:=(div_le_iff₀ (mul_pos tk0 positive)).mp temp
  have K:=(div_le_iff₀ (mul_pos (mul_pos tk0 kp) mp)).mp sharp
  have drift : 0≤n*T*θ:=by positivity
  refine ⟨bp,tk0,positive,by linarith only [tp],reserve,kp,by linarith only [kt,tp],
    by linarith only [smallK],kt,(div_le_iff₀ mp).mp base,(div_le_iff₀ (mul_pos bp tk0)).mpr (by linarith only [H]),?_,
    by linarith only [s],(div_le_iff₀ (mul_pos bp tk0)).mpr (by nlinarith only [K]),?_⟩
  · have q : 1/(B*θ)≤τ/4 := (div_le_iff₀ (mul_pos bp tk0)).mpr (by nlinarith only [A])
    nlinarith only [q,gh,drift,positive]
  · nlinarith only [gh,mul_nonneg nn.le tk0.le,positive]

end LongTails.Proofs.SeparableLogisticModerateFaceTuning
