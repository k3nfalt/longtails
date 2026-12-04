import LongTails.Proofs.SeparableLogisticMixedSensitivity

namespace LongTails.Proofs.SeparableLogisticShiftedScale

open SeparableLogisticMixedEpoch SeparableLogisticMixedSensitivity SeparableLogisticMixedPerturbation

noncomputable def base (δ : ℝ) := 1-100*δ-107*δ^2/(1-δ)

noncomputable def frame (δ r β κ : ℝ) := shape (1-δ) (base δ+δ^2*β) (7+δ*κ) r

lemma pitch {N δ : ℝ} (np : 0<N) (eq : δ*(107*N+1)=1) :
    δ*(N/2)=(1-δ)/214 ∧ (1-base δ)*N=1-7*δ*N := by
  have p : 0<δ := pos_of_mul_pos_left (eq.trans_gt one_pos) (by positivity)
  have u : 0<1-δ := by nlinarith only [eq,mul_pos p np]
  refine ⟨by linarith only [eq],?_⟩
  rw [base]
  field_simp [u.ne']
  nlinarith only [eq,congrArg (fun q : ℝ => δ*q) eq]

lemma baseline {δ : ℝ} (p : 0<δ) (tiny : δ≤1/10^7) :
    1-100*δ-108*δ^2≤base δ ∧ base δ≤1-100*δ := by
  have qp : 0<1-δ := by linarith only [tiny]
  have lo : 107*δ^2/(1-δ)≤108*δ^2 := (div_le_iff₀ qp).mpr (by
    nlinarith only [mul_nonneg (sq_nonneg δ) (show 0≤1-108*δ by linarith only [tiny])])
  unfold base
  constructor <;> linarith only [lo,div_nonneg (show 0≤107*δ^2 by positivity) qp.le]

lemma select_size {c : ℝ} (hc : 10^9≤c) :
    ∃ M : ℕ, let N : ℝ := 2*M+1
             100000 ≤ N ∧ 4520/1000 ≤ c/(107*N+1) ∧ c/(107*N+1) ≤ 4524/1000 := by
  let K : ℝ := 107*(4522/1000)
  let m := ⌊c/(2*K)⌋₊
  have hp : 0 ≤ c/(2*K) := by dsimp only [K]; positivity
  have lo := Nat.floor_le hp
  have hi := Nat.lt_floor_add_one (c/(2*K))
  change (m:ℝ) ≤ c/(2*K) at lo
  change c/(2*K) < m+1 at hi
  have dpos : 0 < 2*K := by norm_num [K]
  have left := (le_div_iff₀ dpos).mp lo
  have right := (div_lt_iff₀ dpos).mp hi
  dsimp only [K] at left right
  refine ⟨m, ?_⟩
  dsimp only
  have nlo : (100000:ℝ) ≤ 2*m+1 := by linarith only [hc,right]
  have npos : 0 < 107*(2*(m:ℝ)+1)+1 := by linarith only [nlo]
  exact ⟨nlo,(le_div_iff₀ npos).mpr (by linarith only [left,nlo]),
    (div_le_iff₀ npos).mpr (by linarith only [right,nlo])⟩

lemma geometry {δ c : ℝ} (δp : 0<δ) (δu : δ≤1/10^7)
    (c1 : 4520/1000≤c*δ) (c2 : c*δ≤4524/1000) :
    let r := 1/(c-2/δ)
    let f := frame δ r 0 0
    r∈Set.Icc (0:ℝ) (δ/2) ∧ f.z∈Set.Icc (1-7*δ/10) (1-3*δ/10) ∧
      f.s∈Set.Icc (100*δ) (102*δ) := by
  intro r f
  have den : 0 < c*δ-2 := by linarith only [c1]
  have iden : (c-2/δ)*δ = c*δ-2 := by field_simp
  have hp : 0 < c-2/δ := pos_of_mul_pos_left (iden.trans_gt den) δp.le
  have rp : 0<r := one_div_pos.mpr hp
  have ru : r≤δ/2 := (div_le_iff₀ hp).mpr (by linarith only [iden,c1])
  let b := base δ
  have ⟨bl,bu⟩ := baseline δp δu
  change 1-100*δ-108*δ^2≤b at bl
  change b≤1-100*δ at bu
  have sq := mul_le_mul_of_nonneg_left δu δp.le
  have bp : 0<b := by nlinarith only [bl,sq,δu]
  let A := 1+b+7*(1+(1-δ))
  have al : (15999/1000:ℝ)≤A := by dsimp only [A];nlinarith only [bl,sq,δu]
  have au : A≤16 := by dsimp only [A];linarith only [bu,δp]
  have se : f.s=r*A^2 := by dsimp only [f,frame,shape,A,b];ring
  have sp : 0<f.s := se ▸ mul_pos rp (sq_pos_of_pos (by linarith only [al]))
  have sid : f.s*(c*δ-2)=δ*A^2 := by
    rw [se,←iden];dsimp only [r];field_simp
  have lo := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15999/1000) al 2) δp.le
  have hi := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ A by linarith only [al]) au 2) δp.le
  have sl : 1014/10*δ≤f.s := by nlinarith only [sid,lo,mul_le_mul_of_nonneg_left c2 sp.le,δp]
  have su : f.s≤1016/10*δ := by nlinarith only [sid,hi,mul_le_mul_of_nonneg_left c1 sp.le,δp]
  have bz : f.z=b^2+49*(1-(1-δ)^2)+f.s := by dsimp only [f,frame,shape,Frame.z,Frame.m,b];ring
  have bll : 1-200*δ-216*δ^2≤b^2 := by nlinarith only [sq_nonneg (b-1),bl]
  have buu := pow_le_pow_left₀ bp.le bu 2
  exact ⟨⟨rp.le,ru⟩,⟨by nlinarith only [bz,sl,bll,sq,δp],by nlinarith only [bz,su,buu,sq,δp]⟩,
    ⟨by linarith only [sl,δp],by linarith only [su,δp]⟩⟩

end LongTails.Proofs.SeparableLogisticShiftedScale
