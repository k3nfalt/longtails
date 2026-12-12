import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxSeed
import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmClimb
import LongTails.Proofs.SeparableLogisticRelay.AdjustableLanding
import LongTails.Proofs.SeparableLogisticRelay.AdjustableReplay
import LongTails.Proofs.SeparableLogisticRelay.AdjustableSplice
import LongTails.Proofs.SeparableLogisticRelay.AdjustableBurn
import LongTails.Proofs.SeparableLogisticRelay.AdjustableCosts
import LongTails.Proofs.SeparableLogisticRelay.AdjustableWord
import LongTails.Proofs.SeparableLogisticRelay.AdjustableTune
import LongTails.Proofs.SeparableLogisticRelay.CollisionSaturated
import LongTails.Proofs.SeparableLogisticPlanarShooting
import LongTails.Proofs.SeparableLogisticRelay.AdjustableStart
import LongTails.Proofs.SeparableLogisticRelay.AdjustableGuard
namespace LogisticUniformCollision.HighBox
open Param Adjustable Replay Real Set LongTails.Proofs.SeparableLogisticMixedRows
lemma seed_prior {f:Frame} {J m:ℕ} {t B e H:ℝ} (hp:100≤H) (bp:1000≤B) (Bmax:B≤H^3)
    (entrance:((11*J+6:ℕ):ℝ)≤H^2) (dur:(m:ℝ)≤H^2)
    (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10)) (dp:0<f.δ) (du:f.δ≤1/1000) (sp:0≤f.s)
    (β:1000*log H≤B*f.δ) (heat:1000≤B*f.δ) (sel:t∈Icc (1/8:ℝ) (1/4))
    (tgt:|t-1/6|≤3*f.δ/2) (mod:e≤ -(9/10)) (calib:(m:ℝ)+1+(1-f.k)*total J-f.k/6=e)
    (pulse:|total J*drift f-f.b/8|≤f.δ) (hit:t=weights B f (burnEnd f B J) 2)
    (G:∀i j,|gram (Param.lift f) i j|≤1):
    ∀z<1+(11*J+6)+2+m, ∃i,margin (orbit B f Physical.zero z) f i≤0:=by
  let n:=11*J+6;let M:=total J;let E:=3*(n:ℝ)*exp (-(B*(f.δ/4)))
  have en:0≤E:=by dsimp only [E];positivity
  have mp:0≤M:=by dsimp only [M,total];positivity
  have b0:0<B:=by linarith only [bp]
  obtain ⟨epay,pfit,cap,all⟩:=costs hp bp β Bmax entrance dur
  let p:=orbit B f (State.start f) n
  have track:=burn b0.le J θ kr dp du sp pulse G epay
  have eq (i:ℕ):orbit B f Physical.zero (1+i)=orbit B f (State.start f) i:=by
    rw [orbit_add];change orbit B f (realStep B f Physical.zero) i=_;rw [Physical.first]
  have near:same f E p (mix M f.k f.s f.δ):=by
    intro i;have r:=track n le_rfl i
    change |margin p f i-margin (tape f (11*J+6)) f i|≤E at r;rw [anchor] at r
    have same':location f M (1/8)=mix M f.k f.s f.δ:=by dsimp only [location,mix];congr 1; ring
    rw [←same'];exact r
  have wt:t=weights B f p 2:=hit
  have actual:tapped B t f p=realStep B f p:=wt ▸ rfl
  let cost:=exp (-(B*(f.δ/8)))
  have fee:exp (-(B/1000))≤cost:=exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left du b0.le,bp])
  have tap':=tap_guard p θ kr dp du sp mp b0.le sel pulse en near (by linarith only [epay,du]) G fee
  have a1:=tap'.2.1
  have a2:(realStep B f p).first≤0:=by
    rw [←actual];apply tap'.2.2
    have ge:E+2*cost≤penalty B f.δ E:=by
      dsimp only [penalty,cost];nlinarith only [mul_nonneg b0.le en,mul_nonneg (sq_nonneg B) en,exp_pos (-(B*(f.δ/8))),mul_nonneg b0.le (exp_pos (-(B*(f.δ/8)))).le]
    linarith only [ge,pfit,du]
  let p':=realStep B f (realStep B f p)
  have later j : orbit B f Physical.zero (1+n+2+j)=orbit B f p' j:=by rw [orbit_add,orbit_add,eq];rfl
  intro z less
  by_cases start:z=0
  · exact ⟨0,by subst z;change (0:ℝ)+0≤0;norm_num⟩
  by_cases old:z<1+n
  · let k:=z-1
    have re:z=1+k:=by dsimp only [k];omega
    have lt:k<n:=by omega
    have pay:3*(k:ℝ)*exp (-(B*(f.δ/4)))≤f.δ/4:=by
      apply le_trans _ epay;apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      have kn:(k:ℝ)≤n:=by exact_mod_cast lt.le
      linarith only [kn]
    rw [re,eq]
    rcases guard lt θ kr dp.le du sp pulse with ⟨_,hot,_,_⟩|⟨_,_,hot,_⟩
    · refine ⟨0,?_⟩;have r:=track k lt.le 0;change |(orbit B f (State.start f) k).first-(tape f k).first|≤_ at r
      change (orbit B f (State.start f) k).first≤0;linarith only [(abs_le.mp (r.trans pay)).2,hot,du]
    · refine ⟨1,?_⟩;have r:=track k lt.le 1;change |(orbit B f (State.start f) k).second f-(tape f k).second f|≤_ at r
      change (orbit B f (State.start f) k).second f≤0;linarith only [(abs_le.mp (r.trans pay)).2,hot,du]
  by_cases at1:z=1+n
  · rw [at1,eq];exact ⟨1,a1⟩
  by_cases at2:z=1+n+1
  · rw [at2,orbit_add,eq];exact ⟨0,a2⟩
  let j:=z-(1+n+2)
  have re:z=1+n+2+j:=by dsimp only [j];omega
  have less':z<1+n+2+m:=less
  have jm:j<m:=by omega
  have follow:=force_landing m p θ kr dp du sp mp bp heat sel tgt mod calib pulse en G near pfit cap j jm.le 0
  rw [actual] at follow
  change |(orbit B f p' j).first-(attained M f.k f.s f.δ t j).first|≤_ at follow
  have J':(j:ℝ)≤m:=by exact_mod_cast jm.le
  have shrink:3*(j:ℝ)*exp (-(B*(f.δ/8)))≤3*(m:ℝ)*exp (-(B*(f.δ/8))):=mul_le_mul_of_nonneg_right (by linarith only [J']) (exp_pos _).le
  have head:=(negative_climb jm θ dp du kr sp mp bp heat tgt mod calib).1
  rw [re,later];refine ⟨0,?_⟩;change (orbit B f p' j).first≤0
  linarith only [head,(abs_le.mp follow).2,shrink,pfit,cap,dp]
end LogisticUniformCollision.HighBox
