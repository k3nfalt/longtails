import LongTails.Proofs.SeparableLogisticRelay.CollisionReference
namespace LogisticUniformCollision
namespace Param
noncomputable def rounds (B:ℝ) := ⌈2*B⌉₊
noncomputable def shell (J:ℕ) := J-⌈250*μ*V J⌉₊
lemma counts {B:ℝ} (large:10^50≤B) :
    let J:=rounds B
    8*B≤V J ∧ V J≤9*B ∧ 10^27≤V J ∧ 250*μ*V J≤(J-shell J:ℕ)∧
      ((J-shell J:ℕ):ℝ)≤251*μ*V J ∧ shell J≤J ∧
      (∀ j≤J+1, r j J≤1+μ) ∧
      (∀ j≤shell J,r j J≤1-1000*μ) ∧ 1-1001*μ≤r (shell J) J := by
  intro J
  have bp:0<B:=by linarith only [large]
  have j0:2*B≤(J:ℝ):=Nat.le_ceil _
  have j1:(J:ℝ)<2*B+1:=Nat.ceil_lt_add_one (by positivity)
  have v0:8*B≤V J :=by dsimp only [V];linarith only [j0]
  have v1:V J≤9*B:=by dsimp only [V];linarith only [j1,large]
  have n:10^27≤V J:=by linarith only [v0,large]
  have np:0<V J:=by linarith only [n]
  let m:=⌈250*μ*V J⌉₊
  have mp:0≤μ:=by dsimp [μ];norm_num
  have t:=Nat.le_ceil (250*μ*V J)
  have t1:(m:ℝ)<250*μ*V J+1:=Nat.ceil_lt_add_one (by positivity)
  have le:m≤J:=by
    apply_mod_cast (show (m:ℝ)≤J from ?_)
    dsimp only [μ] at t1;linarith only [t1,v1,j0,large]
  have sh:J-shell J=m := by dsimp only [shell,m] at *;omega
  have sj:shell J≤J:=Nat.sub_le ..
  have dm:((J-shell J:ℕ):ℝ)=(J:ℝ)-(shell J:ℝ):=Nat.cast_sub sj
  have cap:((J-shell J:ℕ):ℝ)≤251*μ*V J:=by rw [sh];dsimp only [μ] at *;linarith only [t1,n]
  have exactV : V J-V (shell J)=4*((J-shell J:ℕ):ℝ) :=by dsimp only [V];rw [dm];ring
  refine ⟨v0,v1,n,sh ▸ t,cap,sj,?_,?_,?_⟩
  · intro j hj;dsimp only [r];rw [div_le_iff₀ np]
    have sub:(j:ℝ)≤(J:ℝ)+1:=by exact_mod_cast hj
    dsimp only [V,μ] at *;nlinarith only [sub,n]
  · intro j hj;dsimp only [r];rw [div_le_iff₀ np]
    have sub:V j≤V (shell J):=by
      dsimp only [V]
      have p:(j:ℝ)≤shell J:=by exact_mod_cast hj
      linarith only [p]
    rw [sh] at exactV
    nlinarith only [exactV,sub,t]
  · dsimp only [r];rw [le_div_iff₀ np]
    have sharp:((J-shell J:ℕ):ℝ)≤250*μ*V J+1:=by rw [sh];exact t1.le
    dsimp only [μ] at *;nlinarith only [exactV,sharp,n]
lemma error {B:ℝ} (large:10^50≤B) : B*Real.exp (-(B*(μ/4)))≤1/10^22 := by
  let y:=B*μ/8
  have bp:0<B:=by linarith only [large]
  have yp:0≤y:=by dsimp [y,μ];positivity
  have p:y≤Real.exp y:=by linarith only [Real.add_one_le_exp y]
  have z:=mul_le_mul p p yp (Real.exp_pos _).le
  rw [←Real.exp_add] at z
  have eq:y+y=B*(μ/4):=by dsimp only [y];ring
  rw [eq] at z
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have h:=mul_le_mul_of_nonneg_right large bp.le
  dsimp only [y,μ] at z ⊢
  nlinarith only [z,h,bp]
end Param
end LogisticUniformCollision
