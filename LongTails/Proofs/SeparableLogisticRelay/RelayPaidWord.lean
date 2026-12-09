import LongTails.Proofs.SeparableLogisticRelay.RelayWord
import LongTails.Proofs.SeparableLogisticRelay.RelayBlockBand
import LongTails.Proofs.SeparableLogisticRelay.RelayPivotMode
namespace LogisticUniformCollision.Warm
open Replay Set
def activation (up spin:Bool) (i:ℕ):Bool:=if i=0 then spin else if i=1 then !spin else if i=2 then up else true
lemma cost {B:ℝ} {f:Frame} (w:State) (up spin:Bool):
    let p:=fun j:ℕ=>orbit B f w (3*j)
    (∀j<10,Corridor B f (p j))→ (∀j≤10,|(p j).X f B|≤8) →
    (∀j<10,r B f (p j) 0 1∈Icc (if activation up spin j then 55/100 else 14/100:ℝ) (if activation up spin j then 86/100 else 37/100)) →
    0<f.δ→f.s≤f.δ/100→
    |W (p 10) f-W w f|≤1500*f.δ ∧ (p 10).h≥w.h+f.s ∧
      (up=true→W (p 10) f≤W w f-f.δ) ∧ (up=false→W (p 10) f≥W w f+f.δ):=by
  intro p band raw mark dp cap
  have C:=band 0 (by decide)
  have step (j:ℕ):p (j+1)=orbit B f (p j) 3:=by dsimp only [p];rw [show 3*(j+1)=3*j+3 by omega,orbit_add]
  let d:=fun j=>(p (j+1)).E-(p j).E
  let y:=fun j=>(p (j+1)).h-(p j).h
  have dose (j:ℕ) (lt:j<10):
      y j≥f.s/8 ∧ y j≤3*f.s ∧
        (if activation up spin j then 398/1000 else -(2752/1000):ℝ)*f.δ≤d j ∧
        d j≤(if activation up spin j then 435/1000 else -(2748/1000):ℝ)*f.δ:=by
    have G:=band j lt
    have B0:0<B:=by linarith only [G.large]
    have t:=mark j lt
    have qt:r B f (p j) 0 1∈Icc (1/8:ℝ) (7/8):=by cases e:activation up spin j <;> simp only [e,Bool.false_eq_true,ite_true,ite_false] at t <;> exact ⟨by linarith only [t.1],by linarith only [t.2]⟩
    have ne:=corridor_near G (raw j lt.le) qt
    have o:|(orbit B f (p j) 3).X f B|≤8:=step j ▸ raw (j+1) (by omega)
    have drift:=actual_drift G.large (by norm_num : (1/1000000:ℝ)≤1/1000000) (G.noise.trans (by norm_num)) G.angle1 G.connection G.angle2 G.radius ne G.pitch (raw j lt.le) G.center o dp
    have mo:=pivot_mode G (raw j lt.le) qt o
    let Q:=r B f (p j)
    have ny: Q 1 2≥1/8:=by
      cases e:activation up spin j with
      | true=>simp only [e,ite_true] at t; exact (mo.1 t).1
      | false=>
        simp only [e,Bool.false_eq_true,ite_false] at t
        have k:=mo.2 t
        have bb:1/(10^8*B)≤1/2:=by rw [div_le_div_iff₀ (by positivity :0<10^8*B) (by norm_num:(0:ℝ)<2)];nlinarith only [G.large]
        linarith only [k,bb]
    have np (t:ℕ) (i:Fin 3):Q t i∈Icc (0:ℝ) 1:=Reset.probabilities B f (orbit B f (p j) t) i
    have hv:y j=f.s*(Q 1 2+Q 0 2+Q 2 2):=by dsimp only [y];rw [step,(three (p j) f B).2.2];dsimp only [Q,e₃];ring
    have qlo:f.s/8≤y j:=by rw [hv];nlinarith only [mul_le_mul_of_nonneg_left ny G.axial,mul_nonneg G.axial (np 0 2).1,mul_nonneg G.axial (np 2 2).1]
    have qhi:y j≤3*f.s:=by rw [hv];nlinarith only [mul_le_mul_of_nonneg_left (np 1 2).2 G.axial,mul_le_mul_of_nonneg_left (np 0 2).2 G.axial,mul_le_mul_of_nonneg_left (np 2 2).2 G.axial]
    refine ⟨qlo,qhi,?_⟩
    dsimp only [d];rw [step]
    cases e:activation up spin j with
    | true=>
      simp only [e,ite_true] at t ⊢
      obtain ⟨lo,hi⟩:=drift.1 t
      exact ⟨(le_div_iff₀ dp).mp lo,(div_le_iff₀ dp).mp hi⟩
    | false=>
      simp only [e,Bool.false_eq_true,ite_false] at t ⊢
      obtain ⟨lo,hi⟩:=drift.2 t
      exact ⟨(le_div_iff₀ dp).mp lo,(div_le_iff₀ dp).mp hi⟩
  have low:=Finset.sum_le_sum (s:=Finset.range 10) (fun j hj=>(dose j (Finset.mem_range.mp hj)).2.2.1)
  have upp:=Finset.sum_le_sum (s:=Finset.range 10) (fun j hj=>(dose j (Finset.mem_range.mp hj)).2.2.2)
  have yl:=Finset.sum_le_sum (s:=Finset.range 10) (fun j hj=>(dose j (Finset.mem_range.mp hj)).1)
  have yu:=Finset.sum_le_sum (s:=Finset.range 10) (fun j hj=>(dose j (Finset.mem_range.mp hj)).2.1)
  dsimp only [d,y] at low upp yl yu
  rw [Finset.sum_range_sub (fun i=>(p i).E) 10] at low upp
  rw [Finset.sum_range_sub (fun i=>(p i).h) 10] at yl yu
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] at yl yu
  have a:0<f.a:=by linarith only [C.angle1.1]
  have r:f.b/f.a∈Icc (0:ℝ) 2:=⟨div_nonneg (by linarith only [C.angle2.1]) a.le,(div_le_iff₀ a).mpr (by linarith only [C.angle1.1,C.angle2.2])⟩
  let c:=f.K+f.b/f.a
  have cl:8≤c:=by dsimp only [c,Frame.K];rw [C.pitch];linarith only [C.theta.1,r.1]
  have cu:c≤11:=by dsimp only [c];linarith only [C.coeff.kk.2,r.2]
  have eq:W (p 10) f-W w f=((p 10).h-(p 0).h)-c*((p 10).E-(p 0).E):=by rw [show (p 0).h=w.h from rfl,show (p 0).E=w.E from rfl];dsimp only [W,c];ring
  have rl:=mul_le_mul_of_nonneg_left low (show 0≤c by linarith only [cl]);have rh:=mul_le_mul_of_nonneg_left upp (show 0≤c by linarith only [cl])
  have zp:(p 0).h=w.h:=rfl
  cases up <;> cases spin <;> norm_num [activation,Finset.sum_range_succ] at rl rh ⊢ <;>
    rw [abs_le]
  all_goals refine ⟨⟨?_,?_⟩,?_,?_⟩
  all_goals
    nlinarith only [rl,rh,yl,yu,cap,C.axial,eq,zp,dp,mul_le_mul_of_nonneg_right cl dp.le,mul_le_mul_of_nonneg_right cu dp.le]
end LogisticUniformCollision.Warm
