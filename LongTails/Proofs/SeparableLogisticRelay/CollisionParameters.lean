import LongTails.Proofs.SeparableLogisticRelay.CollisionWarm
import LongTails.Proofs.SeparableLogisticRelay.CollisionEnvelope
namespace LogisticUniformCollision
namespace Param
noncomputable def μ:ℝ:=1/10^12
noncomputable def V (j:ℕ):ℝ:=1.5+4*j
noncomputable def r (j J:ℕ):ℝ:=V j/V J
noncomputable def frame (N c e:ℝ):Frame :=
  let δ:=(1/152+e)/N
  let θ:=3/4-(2/19)/N
  ⟨δ,θ,4,(1+θ+8)^2/(c-2/δ)⟩
lemma main {N c e:ℝ} (n:10^27≤N) (cp:10^24*N≤c) (ep:|e|≤μ) :
    let f:=frame N c e
    0<f.δ ∧ f.δ≤1/N ∧ 1/200≤N*f.δ ∧
      f.θ∈Set.Icc (74/100:ℝ) (3/4) ∧ |f.θ-3/4|≤1/N ∧
      0<f.s ∧ f.s≤f.δ ∧ (2*N+20)*f.s≤μ/10000 ∧
      f.k=4 ∧ Coeff f := by
  intro f
  have np:0<N:=by linarith only [n]
  have vv:=abs_le.mp ep
  dsimp only [μ] at vv
  have D : f.δ*N=1/152+e := by dsimp [f,frame];field_simp
  have T : (3/4-f.θ)*N=2/19 := by dsimp [f,frame];field_simp;ring
  have δp:0<f.δ := by by_contra! neg;nlinarith only [D,vv.1,mul_nonpos_of_nonpos_of_nonneg neg np.le]
  have δu:f.δ≤1/N := (le_div_iff₀ np).mpr (by linarith only [D,vv.2])
  have δt:(1/200:ℝ)≤N*f.δ :=by nlinarith only [D,vv.1]
  have θ1:f.θ≤3/4 :=by by_contra! ht;have z:=mul_neg_of_neg_of_pos (show 3/4-f.θ<0 by linarith only [ht]) np;nlinarith only [z,T]
  have θ2:(74/100:ℝ)≤f.θ :=by by_contra! ht;nlinarith only [T,n,mul_lt_mul_of_pos_right ht np]
  have θt:|f.θ-3/4|≤1/N :=by
    rw [abs_of_nonpos (by linarith only [θ1]),le_div_iff₀ np];nlinarith only [T]
  have n1 : 1≤N:=by linarith only [n]
  have sm : 1/N≤1/1000000 := by rw [div_le_div_iff₀ np (by norm_num : (0:ℝ)<1000000)];linarith only [n]
  have two : 2/f.δ≤400*N := (div_le_iff₀ δp).mpr (by nlinarith only [δt])
  have big : 10^23*N≤c-2/f.δ := by nlinarith only [np,cp,two]
  have den : 0<c-2/f.δ:=(mul_pos (by norm_num : (0:ℝ)<10^23) np).trans_le big
  have S : f.s=(1+f.θ+8)^2/(c-2/f.δ) := rfl
  have sp : 0<f.s :=by rw [S];exact div_pos (sq_pos_of_pos (by linarith only [θ2])) den
  have top : (1+f.θ+8)^2≤100 := by nlinarith only [mul_nonneg (show 0≤10-(1+f.θ+8) by linarith only [θ1]) (show 0≤10+(1+f.θ+8) by linarith only [θ2])]
  have strong : f.s*(10^23*N)≤100 := (mul_le_mul_of_nonneg_left big sp.le).trans (by rw [S,div_mul_cancel₀ _ den.ne'];exact top)
  have sn : f.s*N≤1/10^20:=by nlinarith only [strong]
  have sd : f.s≤f.δ :=by by_contra! ht;nlinarith only [mul_lt_mul_of_pos_right ht np,δt,sn]
  have s1 := mul_le_mul_of_nonneg_left n1 sp.le
  have qual:Coeff f := by
    constructor
    · dsimp [Frame.a];constructor <;> linarith only [δp,δu,sm]
    · dsimp only [Frame.b];change _≤f.θ+4*f.δ ∧ f.θ+4*f.δ≤_;constructor <;> linarith only [θ2,θ1,δp,δu,sm]
    · dsimp only [Frame.K];change _≤f.θ+2*4 ∧ f.θ+2*4≤_;constructor <;> linarith only [θ2,θ1]
  refine ⟨δp,δu,δt,⟨θ2,θ1⟩,θt,sp,sd,?_,rfl,qual⟩
  dsimp only [μ];nlinarith only [sn,s1]
lemma position {N c e:ℝ} (_n:0<N) (j:ℕ) :
    let f:=frame N c e
    let a:=V j/N
    (State.nominal f j).lam=(2/19)*a-1/8 ∧ (State.nominal f j).E= -3*(1/152+e)*a ∧ (State.nominal f j).h=V j*f.s := by
  intro f a
  obtain ⟨l,E,h⟩:=State.position f j
  unfold V
  rw [l,E,h];dsimp only [f,frame,a,V];refine ⟨?_,?_,?_⟩ <;> ring
end Param
end LogisticUniformCollision
