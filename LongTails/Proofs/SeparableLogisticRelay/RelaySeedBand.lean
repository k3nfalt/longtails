import LongTails.Proofs.SeparableLogisticRelay.RelaySeedSlow
import LongTails.Proofs.SeparableLogisticRelay.RelayWarmAlgebra
namespace LogisticUniformCollision
namespace Param
open Replay Set
lemma seed_band {B c e:ℝ} (large:10^50≤B) (cp:10^25*B≤c) (ep:|e|≤μ) :
    let J:=rounds B;let f:=frame (V J) c e;let p:=run B f (J+1)
    Warm.W p f∈Icc (1873/10000:ℝ) (1877/10000) ∧
      f.a∈Icc (99999/100000:ℝ) 1 ∧ f.b∈Icc (74999/100000:ℝ) (75001/100000) ∧
      f.d∈Icc (74999/100000:ℝ) (75001/100000) :=by
  intro J f p
  obtain ⟨E,h⟩:=end_slow large cp ep
  obtain ⟨C,_,_,_,_,cv⟩:=setup large cp ep
  obtain ⟨_,_,n,_,_,_,_,_,_⟩:=counts large
  obtain ⟨dd,du,_,θ,th,_,_,_,k,_⟩:=main n cv ep
  have sm:1/V J≤1/10^8:=by rw [div_le_div_iff₀ (by linarith only [n]:0<V J) (by norm_num : (0:ℝ)<10^8)];linarith only [n]
  have delt:f.δ≤1/10^8:=du.trans sm
  have thet:|f.θ-3/4|≤1/10^8:=th.trans sm
  have a:f.a∈Icc (9999999/10000000:ℝ) 1:=by dsimp only [Frame.a];constructor <;> linarith only [delt,dd]
  have b:f.b∈Icc (7499999/10000000:ℝ) (7500001/10000000):=by
    dsimp only [Frame.b];rw [k];constructor <;> linarith only [(abs_le.mp thet).1,(abs_le.mp thet).2,delt,dd]
  have d:f.d∈Icc (74999/100000:ℝ) (75001/100000):=by
    have zl: (7499999/10000000:ℝ)≤f.θ:=by linarith only [(abs_le.mp thet).1]
    have x:=mul_le_mul a.1 zl (by norm_num) (by linarith only [a.1]:0≤f.a)
    have y:=mul_le_mul a.2 θ.2 (by linarith only [θ.1]:0≤f.θ) zero_le_one
    dsimp only [Frame.d];rw [k];constructor <;> nlinarith only [x,y,delt,dd]
  have ad:0<f.a:=by linarith only [a.1]
  have t:f.b/f.a∈Icc (74999/100000:ℝ) (75001/100000):=by
    refine ⟨(le_div_iff₀ ad).mpr ?_,(div_le_iff₀ ad).mpr ?_⟩ <;> nlinarith only [b.1,b.2,a.1,a.2]
  have K:f.K=f.θ+8:=by dsimp [Frame.K];rw [k];ring
  have F:f.K+f.b/f.a∈Icc (94999/10000:ℝ) (95001/10000):=by rw [K];constructor <;> linarith only [t.1,t.2,(abs_le.mp thet).1,(abs_le.mp thet).2]
  have en:-p.E∈Icc (3/152-1/100000:ℝ) (3/152+1/100000):=by constructor <;> linarith only [(abs_le.mp E).1,(abs_le.mp E).2]
  have l:=mul_le_mul F.1 en.1 (by norm_num : (0:ℝ)≤3/152-1/100000) (by linarith only [F.1]:0≤f.K+f.b/f.a)
  have r:=mul_le_mul F.2 en.2 (by linarith only [en.1]:0≤ -p.E) (by norm_num : (0:ℝ)≤95001/10000)
  refine ⟨?_,⟨by linarith only [a.1],a.2⟩,⟨by linarith only [b.1],by linarith only [b.2]⟩,d⟩
  dsimp only [Warm.W];constructor <;> nlinarith only [l,r,h.1,h.2]
end Param
end LogisticUniformCollision
