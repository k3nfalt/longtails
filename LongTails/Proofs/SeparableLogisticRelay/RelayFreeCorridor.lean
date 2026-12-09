import LongTails.Proofs.SeparableLogisticRelay.RelaySeedCorridor
namespace LogisticUniformCollision.Param
open Replay Set
lemma free_corridor {B c e:ℝ} (large:10^50≤B) (lg:220≤Real.log B) (cp:10^25*B≤c) (ep:|e|≤μ) (j:ℕ) (le:(j:ℝ)≤B/1000):
    let J:=rounds B;let f:=frame (V J) c e;let w:=run B f (J+1)
    Warm.Corridor B f (orbit B f w j) :=by
  intro J f w
  let p:=orbit B f w j
  have base:=seed_corridor large lg cp ep
  change Warm.Corridor B f w at base
  obtain ⟨qE,qH⟩:=end_slow large cp ep
  obtain ⟨qW,_,_,_⟩:=seed_band large cp ep
  change |w.E+3/152|≤_ at qE
  change Warm.W w f∈Icc _ _ at qW
  obtain ⟨vl,_,n,_,_,_,_,_,_⟩:=counts large
  have vn:0<V J:=by linarith only [n]
  have de:f.δ*V J=1/152+e:=by dsimp only [f,frame];field_simp [vn.ne']
  have bδ:B*f.δ≤1/1000:=by
    have u:=mul_le_mul_of_nonneg_right vl base.delta.1
    dsimp only [μ] at ep
    nlinarith only [u,de,(abs_le.mp ep).2]
  have tδ:(j:ℝ)*f.δ≤1/1000000:=by nlinarith only [mul_le_mul_of_nonneg_right le base.delta.1,bδ]
  have C:=(setup large cp ep).1
  have h:=height f B w j base.axial
  have e0:=energy_drift B f w base.pitch base.delta.1 j
  change |p.E-w.E|≤_ at e0
  have cz:=mul_le_mul_of_nonneg_left C.scale.2 (Nat.cast_nonneg j (α:=ℝ))
  have ht:|p.h-w.h|≤1/1000000:=abs_le.mpr ⟨by linarith only [h.1],by nlinarith only [h.2,cz,tδ]⟩
  have et:|p.E-w.E|≤4/1000000:=by nlinarith only [e0,tδ]
  have cf:|f.K+f.b/f.a|≤11:=by
    have pp:0<f.a:=by linarith only [base.angle1.1]
    have rat:f.b/f.a∈Icc (0:ℝ) 2:=⟨div_nonneg (by linarith only [base.angle2.1]) pp.le,(div_le_iff₀ pp).mpr (by linarith only [base.angle1.1,base.angle2.2])⟩
    rw [abs_le];constructor <;> linarith only [rat.1,rat.2,base.coeff.kk.1,base.coeff.kk.2]
  have we:|Warm.W p f-Warm.W w f|≤45/1000000:=by
    have EQ:Warm.W p f-Warm.W w f=(p.h-w.h)-(f.K+f.b/f.a)*(p.E-w.E):=by dsimp only [Warm.W];ring
    rw [EQ];apply (abs_sub _ _).trans
    rw [abs_mul];nlinarith only [ht,mul_le_mul cf et (abs_nonneg _) (by norm_num : (0:ℝ)≤11)]
  have en:p.E≤ -1/100:=by linarith only [(abs_le.mp qE).2,(abs_le.mp et).2]
  have bp:0<B:=by linarith only [large]
  have lg0:=Real.log_le_sub_one_of_pos (div_pos bp (by norm_num : (0:ℝ)<1000))
  rw [Real.log_div bp.ne' (by norm_num : (1000:ℝ)≠0)] at lg0
  have logb:Real.log B≤B/500:=by linarith only [lg0,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000),large]
  exact {base with thermal:=by nlinarith only [mul_le_mul_of_nonneg_left en bp.le,logb,bp]
                   height:=base.height.trans h.1,energy:=⟨by linarith only [(abs_le.mp et).1,(abs_le.mp qE).1],by linarith only [en]⟩
                   center:=⟨by linarith only [qW.1,(abs_le.mp we).1],by linarith only [qW.2,(abs_le.mp we).2]⟩}
end LogisticUniformCollision.Param
