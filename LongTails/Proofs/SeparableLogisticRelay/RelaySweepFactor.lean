import LongTails.Proofs.SeparableLogisticRelay.RelayOldSecant
namespace LogisticUniformCollision.Param
open Replay RelayLip Set
noncomputable def sweepLog (B:ℝ) (j:ℕ):ℝ:=
  if j≤shell (rounds B) then 1/10^20 else
    if 100*(Real.log B+11)≤((rounds B:ℕ):ℝ)-(j:ℝ) then 23 else Real.log B+3
lemma sweep_update {B c e v ρ U:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (ee:|e|≤μ) (vv:|v|≤μ)
    {j:ℕ} (l:j≤rounds B) (safe:∀a:ℝ,a=e ∨ a=v→∀t≤rounds B,danger B (frame (V (rounds B)) c a) t≤1/1000)
    (t:Fin 11):
    let F:=frame (V (rounds B)) c e;let G:=frame (V (rounds B)) c v
    let w:=orbit B F (run B F j) t.val;let p:=orbit B G (run B G j) t.val
    RelayLip.Close F G ρ→(∀i,|scores F w i-scores G p i|≤U)→
    ∀i,|scores F (realStep B F w) i-scores G (realStep B G p) i|≤Real.exp (sweepLog B j)*U+3*ρ:=by
  intro F G w p geom init i
  have b:0<B:=by linarith only [large]
  have up:0≤U:=(abs_nonneg _).trans (init 0)
  have rp:0≤ρ:=(abs_nonneg _).trans (geom.matrix 0 0)
  have corr:=seed_corridor large lg cp ee
  have go (ν:ℝ) (np:0≤ν) (rate:1+3*B*ν≤Real.exp (sweepLog B j))
      (th:∀ i,(weights B F w i≤ν ∧ weights B G p i≤ν) ∨ (1-weights B F w i≤ν ∧ 1-weights B G p i≤ν)) : |scores F (realStep B F w) i-scores G (realStep B G p) i|≤Real.exp (sweepLog B j)*U+3*ρ :=
    (score_step b.le up rp np (unit_gram corr) geom.matrix init th i).trans (add_le_add (mul_le_mul_of_nonneg_right rate up) le_rfl)
  by_cases far:j≤shell (rounds B)
  · apply go ((3/10^22)/B) (by positivity)
    · rw [sweepLog,ite_eq_left far];have h:=Real.add_one_le_exp (1/10^20:ℝ)
      have id:B*((3/10^22)/B)=(3/10^22:ℝ):=by field_simp
      nlinarith only [h,id]
    · exact same_sweep large cp ee vv l (fun a x t ht=>safe a x t (ht.trans l)) (fun a h=>by
        rw [le_div_iff₀ b];rcases h with rfl|rfl <;> simpa only [mul_comm] using far_cut large cp (by assumption) far) t
  by_cases mid:100*(Real.log B+11)≤((rounds B:ℕ):ℝ)-(j:ℝ)
  · apply go ((2^20+10)/B) (by positivity)
    · rw [sweepLog,ite_eq_right far,ite_eq_left mid]
      have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) Real.exp_one_gt_two.le 23
      rw [←Real.exp_nat_mul] at h;norm_num at h
      have id:B*((2^20+10)/B)=(2^20+10:ℝ):=by field_simp
      nlinarith only [h,id]
    · apply same_sweep large cp ee vv l (fun a x t ht=>safe a x t (ht.trans l)) _ t
      intro a h;have ah:|a|≤μ:=by rcases h with rfl|rfl <;> assumption
      obtain ⟨x,y⟩:=damp_window large cp ah (by linarith only [lg]) (safe a h) j (not_le.mp far).le l mid
      have sm:=Real.exp_le_exp.mpr (show -B/1000≤ -(B*m) by dsimp [m,μ];linarith only [b])
      have err:=error large
      change B*Real.exp (-(B*m))≤1/10^22 at err
      rw [le_div_iff₀ b]
      nlinarith only [x,y,mul_le_mul_of_nonneg_left sm b.le,err]
  · apply go 1 zero_le_one
    · rw [sweepLog,ite_eq_right far,ite_eq_right mid,Real.exp_add,Real.exp_log b]
      have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) Real.exp_one_gt_two.le 3
      rw [←Real.exp_nat_mul] at h;norm_num at h
      nlinarith only [mul_le_mul_of_nonneg_right h b.le,large]
    · intro j;exact Or.inl ⟨(Reset.probabilities B F w j).2,(Reset.probabilities B G p j).2⟩
end LogisticUniformCollision.Param
