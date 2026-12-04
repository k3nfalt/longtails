import LongTails.Proofs.SeparableLogisticThermalStretch

namespace LongTails.Proofs.SeparableLogisticThermalInteriorCount

lemma count {δ D μ U C : ℝ} (dp : 0<δ) (du : δ≤2) (mp : 0<μ) (up : 0≤U) (cp : 0≤C)
    (k : ℕ) (A V : ℕ→ℝ) (mono : ∀ j<k,A j≤A (j+1)) (spent : Monotone V)
    (early : ∀ i≤k,A i≤D → δ*i≤C)
    (cap : ∀ r<k,D≤A r → V k-V (r+1)≤U)
    (grow : ∀ j<k,(1+δ/4)*(A j-D+μ)≤A (j+1)-D+μ ∧ A (j+1)-A j≤2*δ*(V (j+1)-V j)) :
    δ*k≤C+4+8*Real.log (1+2*δ*U/μ) := by
  classical
  have non := Real.log_nonneg (by linarith only [show 0≤2*δ*U/μ by positivity] : 1≤1+2*δ*U/μ)
  by_cases hot : ∃ i,i≤k ∧ D≤A i
  · let r := Nat.find hot
    obtain ⟨bound,hit⟩ := Nat.find_spec hot
    change r≤k at bound
    change D≤A r at hit
    have start : δ*r≤C+δ := by
      cases e : r with
      | zero => simp only [Nat.cast_zero,mul_zero];linarith only [cp,dp]
      | succ n =>
        have cold : A n≤D := by
          by_contra! hi
          exact Nat.find_min hot (show n<r by omega) ⟨by omega,hi.le⟩
        rw [Nat.cast_succ]
        linarith only [early n (by omega) cold]
    by_cases endOnly : r=k
    · rw [endOnly] at start;linarith only [start,du,non]
    have rk : r+1≤k := by omega
    let n := r+1
    have nk : n≤k := rk
    have inc := SeparableLogisticThermalStretch.length dp du mp (k:=k-n)
      (fun j => A (n+j)) (fun j => V (n+j)) (by simpa only [Nat.add_zero] using hit.trans (mono r (by omega)))
      (by intro j hj;simpa only [←Nat.add_assoc] using grow (n+j) (by omega))
    rw [Nat.add_sub_of_le nk,Nat.add_zero] at inc
    have pay := cap r (by omega) hit
    let X := V k-V n
    have pos : 0<1+2*δ*X/μ := by
      by_contra! bad
      have extra := spent nk
      have xp : 0≤X := sub_nonneg.mpr extra
      linarith only [div_nonneg (mul_nonneg (by positivity : 0≤2*δ) xp) mp.le,bad]
    have cmp : 1+2*δ*X/μ≤1+2*δ*U/μ :=
      add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pay (by positivity)) mp.le) _
    have lg := Real.log_le_log pos cmp
    change δ*((k-n:ℕ):ℝ)≤8*Real.log (1+2*δ*X/μ) at inc
    rw [Nat.cast_sub nk] at inc
    dsimp only [n] at inc
    rw [Nat.cast_succ] at inc
    linarith only [lg,inc,start,du]
  · have cold : A k≤D := by by_contra! h;exact hot ⟨k,le_rfl,h.le⟩
    linarith only [early k le_rfl cold,non]

end LongTails.Proofs.SeparableLogisticThermalInteriorCount
