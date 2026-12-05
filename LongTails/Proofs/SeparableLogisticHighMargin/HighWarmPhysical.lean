import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmLanding
import LongTails.Proofs.SeparableLogisticRelay.AdjustableBurn
import LongTails.Proofs.SeparableLogisticRelay.AdjustableCosts
import LongTails.Proofs.SeparableLogisticRelay.AdjustableChart
namespace LogisticUniformCollision.Adjustable
open Replay Real Set LongTails.Proofs.SeparableLogisticMixedRows
lemma negative_reach {f:Frame} {J m:ℕ} {t B e H:ℝ} (hp:100≤H) (bp:1000≤B) (Bmax:B≤H^3)
    (entrance:((11*J+6:ℕ):ℝ)≤H^2) (dur:(m:ℝ)≤H^2)
    (θ:f.θ=3/4) (kr:f.k∈Icc (5/4:ℝ) (13/10)) (dp:0<f.δ) (du:f.δ≤1/1000) (sp:0≤f.s)
    (β:1000*log H≤B*f.δ) (heat:1000≤B*f.δ) (sel:t∈Icc (1/8:ℝ) (1/4))
    (tgt:|t-1/6|≤3*f.δ/2) (mod:e≤ -(9/10)) (calib:(m:ℝ)+1+(1-f.k)*total J-f.k/6=e)
    (pulse:|total J*drift f-f.b/8|≤f.δ) (hit:t=sigmoid (-(B*(total J*drift f-f.b/8))))
    (G:∀i j,|gram (Param.lift f) i j|≤1):
    let w:=orbit B f Physical.zero (1+(11*J+6)+2+m)
    same f (1/(1000*B)) w (attained (total J) f.k f.s f.δ t m):=by
  intro w
  let pre:=11*J+6;let M:=total J;let E:=3*(pre:ℝ)*exp (-(B*(f.δ/4)))
  have mp:0≤M:=by dsimp only [M,total];positivity
  have b0:0<B:=by linarith only [bp]
  obtain ⟨epay,pfit,cap,all⟩:=costs hp bp β Bmax entrance dur
  let p:=orbit B f (State.start f) pre
  have near:same f E p (mix M f.k f.s f.δ):=by
    have prior:=burn b0.le J θ kr dp du sp pulse G epay pre le_rfl
    change ∀i,|margin p f i-margin (tape f (11*J+6)) f i|≤E at prior
    rw [anchor] at prior
    exact (fun i => by
      have same':location f M (1/8)=mix M f.k f.s f.δ:=by dsimp only [location,mix];congr 1; ring
      rw [←same'];exact prior i)
  have epos:0≤E:=by dsimp only [E];positivity
  have follow:=negative_landing m p θ kr dp du sp mp bp heat sel tgt mod calib pulse hit epos G near pfit cap
  have limit:=follow m le_rfl
  have run:w=orbit B f (realStep B f (realStep B f p)) m:=by
    dsimp only [w];rw [orbit_add,orbit_add,orbit_add]
    change orbit B f ((realStep B f)^[2] (orbit B f (realStep B f Physical.zero) (11*J+6))) m=_
    rw [Physical.first];rfl
  refine fun i=>?_
  rw [run]
  exact (limit i).trans all
end LogisticUniformCollision.Adjustable
