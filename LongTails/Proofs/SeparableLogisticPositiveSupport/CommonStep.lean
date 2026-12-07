import LongTails.Proofs.SeparableLogisticPositiveSupport.Execution
import LongTails.Proofs.SeparableLogisticSignedInteraction.Execution

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticMarked
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticPositiveSupport
noncomputable section

def commonIndex (n:ℕ)(g m:ℝ):ℕ:=
  max (n+heatHorizon n g m) ⌈SeparableLogisticSignedInteraction.heat n g m⌉₊

def commonStep (p:Params):ℝ:=
  let g:=p.γ/(2*p.R)
  let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
  RankThermal.stepB (commonIndex p.n g m) g m*(p.n:ℝ)/p.R^2

lemma commonStopped {p:Params}(D:Instance p)(yp:0<p.γ)(ep:0<p.ε)
    (O:Oracle (Point p) (Point p×Bool))(ad:spec.admissible p D O):
    let n:ℕ:=p.n
    let g:=p.γ/(2*p.R)
    let m:=min (1/2) ((n:ℝ)*p.ε/2)
    let η:=commonStep p
    let hit (T:ℕ):=∀(seed:(gd p η).Seed)(ξ:(t:ℕ)→O.Seed t),
      loss D.val (execute O (gd p η) (fun _=>T) seed ξ)≤p.ε
    0<η ∧
    (∀μ:ℝ,0≤μ→μ≤1→(∀i j,-μ*p.R^2≤⟪signed D.val i,signed D.val j⟫)→
      hit (SeparableLogisticSignedInteraction.calls n g m μ)) ∧
    (∀F:Finset (Fin p.n),F.card<n→(∀i,i∉F→∀j,j≠i→⟪signed D.val j,signed D.val i⟫≤0)→
      hit (⌊sectorCount n F.card g m⌋₊+1)):=by
  intro n g m η hit
  obtain ⟨rp,x,u,un,rad,sep,_⟩:=rows_scaled D yp
  have gp:0<g:=div_pos yp (by positivity)
  have gu:g≤1:=(sep 0).trans ((real_inner_le_norm ..).trans (by rw [un,one_mul];exact rad 0))
  have nn:0<(n:ℝ):=by dsimp only [n];exact_mod_cast p.n.pos
  have mp : 0 < m :=lt_min (by norm_num) (by positivity)
  have mu:m≤1:=(min_le_left ..).trans (by norm_num)
  let N:=commonIndex n g m
  let B:=RankThermal.stepB N g m
  have bp:0<B:=(RankThermal.tune N gp gu mp mu).1
  have hot:SeparableLogisticSignedInteraction.heat n g m≤B:=
    commonHeat gp gu mp mu _ N (le_max_right ..)
  refine ⟨div_pos (mul_pos bp nn) (sq_pos_of_pos rp),?_,?_⟩
  · intro μ lo hi h
    exact (SeparableLogisticSignedInteraction.stoppedAt D yp ep B hot lo hi h O ad).2
  · intro F card off
    exact (sectorStoppedAt p D yp ep F card off N (le_max_left ..) O ad).2

end
end LongTails.Proofs.SeparableLogisticPositiveSupport
