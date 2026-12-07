import LongTails.Proofs.SeparableLogisticTaggedData.Instances
import LongTails.Proofs.SeparableLogisticPairedClock.StepFloor

section
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticPlane
open LongTails.Proofs.SeparableLogisticTwoTypes
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticActiveData
open LongTails.Proofs.SeparableLogisticModerate
open LongTails.Proofs.SeparableLogisticRareScalar
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticFiring
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticTaggedData

lemma ofTerm {p : Params} {k : ℕ} (hk : 0 < k) (hn : k+1=(p.n : ℕ))
    {g b s B ρ : ℝ} (hg : 0 < g) (hb : 0 < b) (hs : 0 < s) (hs' : s ≤ b)
    (hunit : g^2+b^2=1) (hR : 0 < ρ) (hγ : ρ*g=p.γ)
    (pr:0≤p.R)(matchR:(k:ℝ)*ρ^2=p.R^2)(cross:g^2-b*s≤0) (he : p.ε < Real.log 2) (T : ℕ)
    (hscore : SeparableLogisticTwoTypeHorizon.rareFails p k T g b s B) :
    ∃ I : Instance p, obtuse I.val ∧ ∀ j ≤ T, p.ε < loss I.val ((stoppedStep I.val (B*(p.n : ℝ)/ρ^2))^[j] 0) := by
  classical
  let index : (Fin k ⊕ Unit) ≃ Fin p.n := Fintype.equivOfCardEq (by simp; omega)
  let e : Fin 2 ↪ Fin p.n := Fin.castLEEmb (by omega)
  let D := two index e g b s ρ
  obtain ⟨J,jo,jx⟩:=twoTag index e (by exact_mod_cast hk:(0:ℝ)<k) hg hb hs hs' hunit cross hR hγ matchR pr (by exact_mod_cast hk:(1:ℝ)≤k)
  refine ⟨J,jo,failReplay D J.val jx ?_⟩
  exact SeparableLogisticTwoTypeHorizon.rawFailure (p:=p) index e hunit hR he T hscore
end LongTails.Proofs.SeparableLogisticTaggedData
end

section
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs LongTails.Proofs.SeparableLogisticExecution
namespace LongTails.Proofs.SeparableLogisticTaggedData
lemma anyHorizon {p:Params}{k:ℕ}(hn:k+1=(p.n:ℕ))(hk:2≤k){g B ρ:ℝ}
    (hg:0<g)(gg:g^2≤1/64)(hR:0<ρ)(hγ:ρ*g=p.γ)
    (pr:0≤p.R)(matchR:(k:ℝ)*ρ^2=p.R^2) (hB:0<B)(hε:0<p.ε)(he:p.ε<Real.log 2)(T:ℕ)(tp:0<T)
    (cost:((p.n:ℝ)*p.ε)*(1+B*g^2*T)≤1/4096):
    ∃I:Instance p,obtuse I.val ∧ ∀j≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/ρ^2))^[j] 0):=by
  obtain ⟨b,s,hb,hs,sb,unit,cross,risk⟩:=SeparableLogisticPairedClock.Steps.horizonPair hk hg gg hB hε T tp cost
  exact ofTerm (by omega) hn hg hb hs sb unit hR hγ pr matchR cross he T risk
end LongTails.Proofs.SeparableLogisticTaggedData
end

section
open Real
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
namespace LongTails.Proofs.SeparableLogisticTaggedData
lemma anyOuter {p:Params}{k:ℕ}(hk:2≤k)(hn:k+1=(p.n:ℕ)){g B:ℝ}
    (gp:0<g)(weak:(k:ℝ)*g^2≤1/64)(rp:0<p.R)(mar:p.R*g=p.γ)(bp:0<B)
    (ep:0<p.ε)(eu:p.ε<log 2)(T:ℕ)(tp:0<T)
    (cost:((p.n:ℝ)*p.ε)*(1+B*g^2*T)≤1/4096):
    ∃I:Instance p,obtuse I.val ∧ ∀j≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  have kp:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  let z:=sqrt (k:ℝ)
  have zp:0<z:=sqrt_pos.mpr kp
  have zsq:z^2=k:=sq_sqrt kp.le
  have ksq:(z*g)^2=(k:ℝ)*g^2:=by rw [mul_pow,zsq]
  have pp:p.R/z*(z*g)=p.γ:=by field_simp [zp.ne'];exact mar
  have ratio:(k:ℝ)*(p.R/z)^2=p.R^2:=by rw [div_pow,zsq];field_simp
  have exp':(B/(k:ℝ))*(z*g)^2=B*g^2:=by rw [ksq];field_simp
  have step':(B/(k:ℝ))*(p.n:ℝ)/(p.R/z)^2=B*(p.n:ℝ)/p.R^2:=by rw [div_pow,zsq];field_simp
  obtain ⟨I,obt,hit⟩:=anyHorizon hn hk (mul_pos zp gp) (ksq.le.trans weak) (div_pos rp zp) pp
    rp.le ratio (div_pos bp kp) ep eu T tp (by rwa [exp'])
  exact ⟨I,obt,by simpa only [step'] using hit⟩
end LongTails.Proofs.SeparableLogisticTaggedData
end
