import LongTails.Proofs.SeparableLogisticCorrectedTrace
import LongTails.Proofs.SeparableLogisticShiftedScores

namespace LongTails.Proofs.SeparableLogisticGuardedJunction

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle SeparableLogisticMixedGates
open SeparableLogisticMixedStages (Timing)
open SeparableLogisticShiftedShape SeparableLogisticShiftedStages SeparableLogisticShiftedOutput
open SeparableLogisticCorrectedTrace SeparableLogisticShiftedScale
open SeparableLogisticNominalScores (Action)
open SeparableLogisticMixedPivots (Gate)

lemma cert_of_start {δ r τ : ℝ} {K P : ℕ} {N : ℤ} {w : Trace K P} (hn : 100000≤N)
    (posK : 0<K) (S : Scale δ r ((N:ℝ)/2)) (T : Timing δ τ P K)
    (box : w.inside τ)
    (start : w.state δ r ((N:ℝ)/2) K = (frame δ r w.β w.κ).advance ⟨0,0,0⟩
      (8*((N:ℝ)/2)-1/2) (7*((N:ℝ)/2)) ((N:ℝ)/2)) :
    SeparableLogisticShiftedScores.Cert (frame δ r w.β w.κ) N δ (((1-δ)^2)^P) := by
  let f := frame δ r w.β w.κ
  let p := w.state δ r ((N:ℝ)/2)
  let ρ := ((1-δ)^2)^P
  have C := (S.bounds box.1 box.2.1).1
  have inv (j : ℕ) (hj : j≤K) : Near (p j) δ τ :=
    (invariants S T box.1 box.2.1 box.2.2.1 w.inputs box.2.2.2 j hj).2
  have rp : 0<ρ := pow_pos (sq_pos_of_pos (by linarith only [S.tiny])) _
  have aa : |f.a|≤1 := abs_le.mpr
    ⟨by change -1≤1-δ;linarith only [S.tiny],by change 1-δ≤1;linarith only [S.pos]⟩
  have zpos : SeparableLogisticMixedBurnScores.pos f ⟨-1,7*N,N⟩=p K := by
    rw [show p K=w.state δ r ((N:ℝ)/2) K by rfl,start]
    dsimp only [SeparableLogisticMixedBurnScores.pos]
    congr 1 <;> push_cast <;> ring
  have yend : ρ*δ-2*τ≤(p K).y ∧ (p K).y≤10*ρ*δ+2*τ := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt posK)
    let A := (f.reset (p j) (w.inputs j).pivot₃ (w.inputs j).pivot₁).y
    have b := (C.reset_bounds (inv j (by omega)) (by linarith only [T.small,S.pos]) (box.2.2.2 j)).2.2.1
    change δ≤A ∧ A≤10*δ at b
    have er := abs_le.mp (decay f (p j) (w.inputs j) (box.2.2.2 j) aa P)
    change -(2*τ*(1-ρ))≤(p (j+1)).y-ρ*A ∧ (p (j+1)).y-ρ*A≤2*τ*(1-ρ) at er
    constructor <;> nlinarith only [er.1,er.2,mul_le_mul_of_nonneg_left b.1 rp.le,
      mul_le_mul_of_nonneg_left b.2 rp.le,mul_nonneg T.noise.le rp.le]
  have near := inv K le_rfl
  have ax := (mul_le_mul aa near.horizontal (abs_nonneg _) zero_le_one)
  rw [←abs_mul,one_mul] at ax
  have sec : f.score₂ (p K)=(p K).y-f.a*(p K).x := rfl
  have inc := T.floor
  change 100*τ≤ρ*δ at inc
  have pitchEq : δ*(107*(N:ℝ)+1)=1 := by nlinarith only [S.normal]
  have B := baseline S.pos S.tiny
  have bbase : f.b=base δ+δ^2*w.β := rfl
  have β := abs_le.mp box.1
  have b₀ : 1-100*δ-109*δ^2≤f.b := by rw [bbase];nlinarith only [B.1,mul_le_mul_of_nonneg_left β.1 (sq_nonneg δ)]
  have b₁ : f.b≤1-100*δ+δ^2 := by rw [bbase];nlinarith only [B.2,mul_le_mul_of_nonneg_left β.2 (sq_nonneg δ)]
  have diag := S.lip box.1 box.2.1 (β':=0) (κ':=0) (by norm_num) (by norm_num)
    zero_le_one (by simpa using box.1) (by simpa using box.2.1)
  have zlo : 1-δ≤f.z := by nlinarith only [(abs_le.mp diag.diag).1,S.base_diag.1,mul_le_mul_of_nonneg_left S.tiny S.pos.le]
  have km : f.b-f.d=δ*f.b+f.k*(1-(1-δ)^2) := by change _-((1-δ)*f.b-f.k*(1-(1-δ)^2))=_;ring
  have mu : 1-(1-δ)^2≤2*δ := by nlinarith only [sq_nonneg δ]
  have ml : 0≤1-(1-δ)^2 := by nlinarith only [mul_nonneg S.pos.le (show 0≤2-δ by linarith only [S.tiny])]
  have ku : f.k≤7+δ := by
    change 7+δ*w.κ≤7+δ
    nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp box.2.1).2 S.pos.le]
  have gapHi : f.b-f.d≤16*δ := by
    nlinarith only [km,mul_le_mul ku mu ml (by positivity [S.pos] : 0≤7+δ),
      mul_le_mul_of_nonneg_left C.first.2 S.pos.le,mul_le_mul_of_nonneg_left S.tiny S.pos.le,S.pos]
  refine ⟨hn,S.pos,S.tiny,pitchEq,C.angle,rp,T.tail,?_,?_,?_,C.first.1,
    ⟨by linarith only [gapHi],by linarith only [C.gap.1]⟩,?_,?_⟩
  · rw [zpos,abs_mul];norm_num only [show |(2:ℝ)|=2 by norm_num]
    nlinarith only [near.horizontal,inc,T.noise]
  · rw [zpos,sec];nlinarith only [yend.1,(abs_le.mp ax).2,inc,T.noise]
  · rw [zpos,sec];nlinarith only [yend.2,(abs_le.mp ax).1,inc,T.noise]
  · nlinarith only [zlo,b₁,mul_le_mul_of_nonneg_left S.tiny S.pos.le,S.pos]
  · nlinarith only [C.diag.2,b₀,mul_le_mul_of_nonneg_left S.tiny S.pos.le,S.pos]

lemma cert {δ r τ B d ξ : ℝ} {J K P : ℕ} {word : Fin J→Fin 3→Action K P} {loc : Fin K×Gate P→Fin J×Fin 3} {e : Fin J→Fin 3→ℝ} {N : ℤ} {w : Trace K P} (hn : 100000≤N)
    (posK : 0<K) (S : Scale δ r ((N:ℝ)/2)) (T : Timing δ τ P K)
    (M : Matched word loc w e δ r ((N:ℝ)/2) τ B d ξ) :
    SeparableLogisticShiftedScores.Cert (frame δ r w.β w.κ) N δ (((1-δ)^2)^P) :=
  cert_of_start hn posK S T M.box M.start

end LongTails.Proofs.SeparableLogisticGuardedJunction
