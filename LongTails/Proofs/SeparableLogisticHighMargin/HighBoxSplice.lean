import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxIgnite
import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxSeed
namespace LogisticUniformCollision.HighBox
open Real Set Replay Adjustable HighWarm
noncomputable def preTap (f:Frame) (t:ℝ):=1/6+f.δ*(1+t/2)
noncomputable def pitchTotal (M:ℝ) (j:ℕ):=M+1/6+25*(j:ℝ)
noncomputable def slopeAt (M:ℝ) (j:ℕ) (x:ℝ):=129/100+(8/100)*(2*x-1)/pitchTotal M j
noncomputable def anchorLevel (M k:ℝ):= -(94/100)-(M+1/6)*(k-129/100)
lemma tilt_scale {M:ℝ} (j:ℕ) (mp:100≤M) (long:100*M≤(j:ℝ)) {x:ℝ} (xc:x∈Icc (0:ℝ) 1):
    let k:=slopeAt M j x;let S:=pitchTotal M j
    k∈Icc (5/4:ℝ) (13/10) ∧ M*|k-129/100|≤1/1000 ∧ S*|k-129/100|≤8/100 ∧
    anchorLevel M k∈Icc (-(95/100):ℝ) (-(93/100)) ∧
    S*(k-129/100)=(8/100)*(2*x-1):=by
  intro k S;have sp:0<S:=by dsimp only [S,pitchTotal];linarith only [mp,Nat.cast_nonneg j (α:=ℝ)]
  have id:S*(k-129/100)=(8/100)*(2*x-1):=by dsimp only [k,slopeAt];change S*(129/100+(8/100)*(2*x-1)/S-129/100)=_;field_simp;ring
  have ms:1000*(M+1/6)≤S:=by dsimp only [S,pitchTotal];nlinarith only [long,mp]
  have rr:|2*x-1|≤1:=by rw [abs_le];constructor <;> linarith only [xc.1,xc.2]
  have fee:=congrArg abs id;rw [abs_mul,abs_of_pos sp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8/100)] at fee
  have total:S*|k-129/100|≤8/100:=by linarith only [fee,rr]
  have short:(M+1/6)*|k-129/100|≤1/1000:=by nlinarith only [total,mul_le_mul_of_nonneg_right ms (abs_nonneg (k-129/100)),abs_nonneg (k-129/100)]
  have k0:M*|k-129/100|≤1/1000:=by nlinarith only [short,abs_nonneg (k-129/100)]
  have dist:|k-129/100|≤1/100000:=by nlinarith only [k0,mul_le_mul_of_nonneg_right mp (abs_nonneg (k-129/100))]
  refine ⟨⟨by linarith only [(abs_le.mp dist).1],by linarith only [(abs_le.mp dist).2]⟩,k0,total,?_,id⟩
  have adj:|(M+1/6)*(k-129/100)|≤1/1000:=by rw [abs_mul,abs_of_nonneg (by linarith only [mp] :0≤M+1/6)];exact short
  dsimp only [anchorLevel];constructor <;> linarith only [(abs_le.mp adj).1,(abs_le.mp adj).2]
lemma match_pitch {J m:ℕ} (fixed:(m:ℝ)+1+(1-129/100)*total J-(129/100)/6= -(94/100)) (k:ℝ):
    (m:ℝ)+1+(1-k)*total J-k/6=anchorLevel (total J) k:=by dsimp only [anchorLevel];linear_combination fixed
lemma final_degree {B ν M X Y:ℝ} {f:Frame} {start:State} {v:ℕ→ℝ} (j:ℕ) (env:Env B ν f)
    (sup:Supply B ν M f start (26*j)) (knobs:∀t≤26*j,v t∈Icc (0:ℝ) 1)
    (M0:100≤M) (long:100*M≤(j:ℝ)) (free:X∈Icc (0:ℝ) 1) (eq:f.k=slopeAt M j X)
    (rail:Y∈Icc (f.δ/50) (3*f.δ/25)):
    let p:=driftPath B f start v (26*j);let out:=evolve true B f (tilt f p) p.h (v (26*j))
    (X=0 → Y≤tilt f out) ∧ (X=1 → tilt f out≤Y):=by
  intro p out;have q:=(terminal j env sup knobs).1
  have exact':=(tilt_scale j M0 long free).2.2.2.2
  change (M+1/6+25*(j:ℝ))*(slopeAt M j X-129/100)=(8/100)*(2*X-1) at exact'
  rw [←eq] at exact';rw [exact'] at q
  constructor
  · intro face;rw [face] at q
    nlinarith only [(abs_le.mp q).1,rail.2,env.delta.1]
  · intro face;rw [face] at q
    nlinarith only [(abs_le.mp q).2,rail.1,env.delta.1]
end LogisticUniformCollision.HighBox
