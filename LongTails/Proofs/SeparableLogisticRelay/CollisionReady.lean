import LongTails.Proofs.SeparableLogisticRelay.CollisionScales
import LongTails.Proofs.SeparableLogisticRelay.CollisionTail
namespace LogisticUniformCollision
namespace Param
open Replay
noncomputable def m:ℝ:=μ/4
noncomputable def η:ℝ:=300*μ
lemma setup {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) :
    let J:=rounds B
    let f:=frame (V J) c e
    Control B η f ∧
    (∀ j≤J+1,11*(3*(time j:ℝ)*Real.exp (-(B*m)))≤μ/10000) ∧
    (∀ j≤J+1,(run B f j).h+11*f.s≤1/1000000) ∧
    (3/5:ℝ)≤f.d ∧ f.d≤1 ∧ 10^24*V J≤c := by
  intro J f
  obtain ⟨vlow,vhi,vl,_,_,_,_,_,_⟩:=counts large
  change 8*B≤V J at vlow;change V J≤9*B at vhi
  have cv:10^24*V J≤c:=by linarith only [vhi,cp,large]
  obtain ⟨δp,δu,δl,θ,θu,sp,sd,sn,k,C⟩:=main vl cv ep
  change 0<f.δ at δp;change f.δ≤1/V J at δu;change (1/200:ℝ)≤V J*f.δ at δl
  change f.θ∈Set.Icc _ _ at θ;change |f.θ-3/4|≤1/V J at θu
  change 0<f.s at sp;change f.s≤f.δ at sd;change (2*V J+20)*f.s≤μ/10000 at sn
  change f.k=4 at k;change Coeff f at C;change 10^27≤V J at vl
  have bp:0<B:=by linarith only [large]
  have np:0<V J:=by linarith only [vl]
  have sz:1/V J≤1/1000000:=by rw [div_le_div_iff₀ np (by norm_num : (0:ℝ)<1000000)];linarith only [vl]
  have soft:=error large
  change B*Real.exp (-(B*m))≤1/10^22 at soft
  have hard : Real.exp (-B/1000)≤Real.exp (-(B*m)) := by
    apply Real.exp_le_exp.mpr;dsimp [m,μ];linarith only [bp]
  have hs0:=Real.exp_pos (-B/1000)
  have hl:=mul_le_mul_of_nonneg_left hard bp.le
  have e0 :Real.exp (-B/1000)≤1/10^22 :=by
    have cmp:=mul_le_mul_of_nonneg_right (show 1≤B by linarith only [large]) hs0.le
    nlinarith only [cmp,hl,soft]
  have bd:1/200≤9*B*f.δ:=(δl.trans (mul_le_mul_of_nonneg_right vhi δp.le))
  have ghost:440*Real.exp (-B/1000)≤f.δ/1000 :=by
    apply (mul_le_mul_iff_left₀ bp).mp
    nlinarith only [bd,hl,soft]
  have fa:0≤f.a:=by linarith only [C.aa.1]
  have ap:0≤State.A f B :=by
    unfold State.A;rw [k];exact mul_nonneg bp.le (by nlinarith only [mul_nonneg fa (show 0≤3-4*f.θ by linarith only [θ.2]),δp])
  obtain ⟨_,_,dl,du,_⟩:=stiffness k ⟨δp.le,(δu.trans sz).trans (by norm_num)⟩ ⟨sp.le,sd⟩ θ
  refine ⟨⟨C,bp,⟨δp.le,δu.trans sz⟩,⟨sp.le,sd⟩,θ,θu.trans sz,k,by dsimp [η,μ];norm_num,ghost,by dsimp [η,μ];linarith only [e0],ap⟩,?_,?_,dl,du,cv⟩
  · intro j hj
    have qt:(j:ℝ)≤(J:ℝ)+1:=by exact_mod_cast hj
    have t:(time j:ℝ)≤40*B:=by dsimp [time];push_cast;dsimp only [V] at vhi;linarith only [qt,vhi,bp,large]
    have h:=mul_le_mul_of_nonneg_right t (Real.exp_pos (-(B*m))).le
    dsimp only [μ];nlinarith only [h,soft]
  · intro j hj
    have qt:(j:ℝ)≤(J:ℝ)+1:=by exact_mod_cast hj
    have t:(time j:ℝ)+12≤4*V J+40:=by dsimp [time,V];push_cast;linarith only [qt,Nat.cast_nonneg J (α:=ℝ)]
    have h:=height f B (State.start f) (time j) sp.le
    have hh:(run B f j).h≤f.s/2+(time j:ℝ)*f.s :=h.2
    dsimp only [μ] at sn
    nlinarith only [hh,mul_le_mul_of_nonneg_right t sp.le,sn,sp]
end Param
end LogisticUniformCollision
